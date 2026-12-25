// @mutant FileSystem.ts :: return bytesToRead !== undefined && (bytesToRead - totalBytesRead) < chunkSize => return bytesToRead !== undefined && (bytesToRead - totalBytesRead) < 0
// @mutant FileSystem.ts :: yield* file.seek(offset, "start") => yield* file.seek(offset, "current")
// @mutant process/ChildProcessSpawner.ts :: Stream.drainFork(handle.stdout, handle.stderr) => handle.stdout
// @mutant process/ChildProcessSpawner.ts :: Effect.raceFirst(handle.exitCode, Effect.andThen(Stream.runDrain(handle.all), Effect.never)) => handle.exitCode
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import type * as Exit from "effect/Exit"
import * as FileSystem from "effect/FileSystem"
import * as Option from "effect/Option"
import * as ChildProcess from "effect/process/ChildProcess"
import * as Spawner from "effect/process/ChildProcessSpawner"
import * as Queue from "effect/Queue"
import * as Sink from "effect/Sink"
import * as Stdio from "effect/Stdio"
import * as Stream from "effect/Stream"
import { check, World } from "../../src/World.ts"

// The hash of an error starts as a random number, and any number will do.
Math.random = () => 0.5

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const settle = <A, E>(effect: Effect.Effect<A, E>): Exit.Exit<A, E> | undefined => {
  const world = new World()
  const fiber = world.fork(effect)
  while (world.runTask(0) || world.runTimer()) {
    // Runs until nothing is left.
  }
  return fiber.pollUnsafe()
}

const succeeded = <A, E>(effect: Effect.Effect<A, E>): A => {
  const exit = settle(effect)
  if (exit === undefined || exit._tag === "Failure") throw new Error(exit === undefined ? "it hangs" : "it fails")
  return exit.value
}

const bytes = [10, 11, 12, 13, 14]

/** `stream` gives the bytes from `offset` on, `limit` of them at most, in pieces of `chunkSize` at most. */
export const streamsFiles = (
  offset: 0 | 1 | 4 | 5,
  // -1 is no limit.
  limit: -1 | 0 | 1 | 2 | 3 | 9,
  chunkSize: 1 | 2 | 3 | 8,
  most: 1 | 2 | 8
) => {
  let position = 0
  // It was opened at its second byte before, which `start` has to ignore.
  const file = {
    seek: (by: bigint, from: "start" | "current") =>
      Effect.sync(() => {
        position = (from === "start" ? 0 : position + 1) + Number(by)
        return BigInt(position)
      }),
    // A file gives at most `most` bytes at a time, however many were asked for.
    readAlloc: (size: number) =>
      Effect.sync(() => {
        const piece = bytes.slice(position, position + Math.min(size, most))
        position += piece.length
        return piece.length === 0 ? Option.none() : Option.some(new Uint8Array(piece))
      })
  } as unknown as FileSystem.File
  const fileSystem = FileSystem.make({ open: () => Effect.succeed(file) } as never)
  const pieces = succeeded(
    Stream.runCollect(fileSystem.stream("f", { offset, chunkSize, ...(limit === -1 ? {} : { bytesToRead: limit }) }))
  )
  const end = limit === -1 ? bytes.length : offset + limit
  const read = pieces.flatMap((piece) => Array.from(piece))
  check(read.join() === bytes.slice(offset, end).join(), read.join())
  check(pieces.every((piece) => piece.length > 0 && piece.length <= chunkSize), "the size of a piece")
}

type Line = "out" | "err" | "out\n" | "err\n"

/**
 * A child whose pipes hold one piece each: it can't go on, or exit, until somebody reads the last one. The helpers
 * read both pipes, so it always ends.
 */
const spawner = (writes: ReadonlyArray<Line>, isEndless: boolean) =>
  Spawner.make(() =>
    Effect.gen(function*() {
      const [stdout, stderr, all, exit] = [
        yield* Queue.bounded<Uint8Array, never>(1),
        yield* Queue.bounded<Uint8Array, never>(1),
        yield* Queue.bounded<Uint8Array, never>(1),
        yield* Queue.bounded<Spawner.ExitCode, never>(1)
      ]
      let isAll = false
      const until = (queue: Queue.Queue<Uint8Array>) =>
        Stream.fromQueue(queue).pipe(Stream.takeWhile((piece) => piece.length > 0))
      yield* Effect.forkScoped(Effect.gen(function*() {
        // The first reader says which pipes are read.
        yield* Effect.yieldNow
        for (const line of [...writes, ...writes]) {
          const piece = new TextEncoder().encode(line)
          yield* Queue.offer(isAll ? all : line.startsWith("out") ? stdout : stderr, piece)
        }
        yield* Queue.offer(exit, Spawner.ExitCode(3))
        // A descendant may keep the pipes open.
        if (isEndless) return
        for (const queue of isAll ? [all] : [stdout, stderr]) yield* Queue.offer(queue, new Uint8Array())
      }))
      return Spawner.makeHandle({
        exitCode: Queue.take(exit),
        stdout: until(stdout),
        stderr: until(stderr),
        all: Stream.suspend(() => {
          isAll = true
          return until(all)
        }),
        stdin: Sink.drain
      } as never)
    })
  )

/** Output is all there and in order, and neither the pipe that isn't asked for nor an open one blocks the child. */
export const readsOutput = (first: Line, second: Line, third: Line, includeStderr: boolean) => {
  const writes = [first, second, third]
  const command = ChildProcess.make("c")
  const expected = [...writes, ...writes].filter((line) => includeStderr || line.startsWith("out")).join("")
  const text = succeeded(spawner(writes, false).string(command, { includeStderr }))
  check(text === expected, `${JSON.stringify(text)} instead of ${JSON.stringify(expected)}`)
  const lines = succeeded(spawner(writes, false).lines(command, { includeStderr }))
  const expectedLines = expected.split("\n")
  if (expectedLines[expectedLines.length - 1] === "") expectedLines.pop()
  check(lines.join("|") === expectedLines.join("|"), lines.join("|"))
  for (const isEndless of [false, true]) {
    check(succeeded(spawner(writes, isEndless).exitCode(command)) === 3, "the code comes when the child is over")
  }
}

/** A test `Stdio` is empty where nothing is given, and never says that it is a terminal. */
export const fillsStdio = (hasArgs: boolean, hasInput: boolean) => {
  const [args, input, isTerminal] = succeeded(
    Effect.gen(function*() {
      const stdio = yield* Stdio.Stdio
      return [
        yield* stdio.args,
        yield* Stream.runCollect(stdio.stdin),
        (yield* stdio.stdinIsTerminal) || (yield* stdio.stdoutIsTerminal) || (yield* stdio.stderrIsTerminal)
      ] as const
    }).pipe(Effect.provide(Stdio.layerTest({
      ...(hasArgs ? { args: Effect.succeed(["a"]) } : {}),
      ...(hasInput ? { stdin: Stream.make(new Uint8Array([1])) } : {})
    })))
  )
  check(args.length === (hasArgs ? 1 : 0) && input.length === (hasInput ? 1 : 0) && !isTerminal, "stdio")
}
