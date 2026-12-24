// @mutant Schedule.ts :: min = min === undefined ? duration : Duration.min(min, duration) => min = duration
// @mutant Schedule.ts :: max = results[i] && max && Duration.max(max, results[i]!) => max = max && Duration.max(max, results[i] ?? max)
// @mutant Schedule.ts :: const duration = Duration.millis(baseMillis * Math.pow(factor, meta.attempt - 1)) => const duration = Duration.millis(baseMillis * Math.pow(factor, meta.attempt))
// @mutant Schedule.ts :: b = next => b = next + 1
// @mutant Schedule.ts :: return meta.elapsed > durationMillis => return meta.elapsed >= durationMillis
// Each schedule against its documented delays, and the algebra of `max`, `min` and `concat`. A schedule
// is stepped at given times, so what one step returns depends on nothing else.
import * as Duration from "effect/Duration"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Random from "effect/Random"
import * as Schedule from "effect/Schedule"
import { check, World } from "../../src/World.ts"
import { once, same } from "./laws.ts"

type Gap = 0 | 1 | 3
type Pick = 0 | 1 | 2 | 3 | 4 | 5 | 6
/** One schedule of each kind: by count, by the clock, growing, and stopping by time. */
type Few = 1 | 3 | 4 | 6

const world = new World()

/** Schedules that never stop, stop by count and stop by time, with delays that stay, grow and shrink. */
const pick = (index: Pick): Schedule.Schedule<unknown, number> =>
  [
    Schedule.recurs(1),
    Schedule.recurs(3),
    Schedule.spaced(2),
    Schedule.fixed(3),
    Schedule.exponential(1),
    Schedule.upTo(Schedule.spaced(4), { times: 2 }),
    Schedule.during(3)
  ][index]

interface Run {
  readonly delays: ReadonlyArray<number>
  readonly outputs: ReadonlyArray<unknown>
  readonly isDone: boolean
}

/** Steps a schedule at each of `times`, with the step's index as its input, until it stops. */
const drive = (
  schedule: Schedule.Schedule<unknown, number>,
  times: ReadonlyArray<number>,
  random: Random.Random = { nextIntUnsafe: () => 0, nextDoubleUnsafe: () => 0 }
): Run => {
  const step = world.sync(Schedule.toStep(schedule))
  const delays: Array<number> = []
  const outputs: Array<unknown> = []
  for (let index = 0; index < times.length; index++) {
    const exit = world.syncExit(Effect.provideService(step(times[index], index), Random.Random, random))
    if (Exit.isFailure(exit)) {
      const reason: any = exit.cause.reasons[0]
      return { delays, outputs: [...outputs, reason.error.value], isDone: true }
    }
    outputs.push(exit.value[0])
    delays.push(Duration.toMillis(exit.value[1]))
  }
  return { delays, outputs, isDone: false }
}

/** The times of four steps that lie apart by the gaps. */
const at = (first: number, second: number, third: number): Array<number> => {
  const times = [100]
  for (const gap of [first, second, third]) times.push(times[times.length - 1] + gap)
  return times
}

const visible = ({ delays, isDone }: Run) => ({ delays, isDone })

/** A schedule as its steps: a delay, or -1 once it has stopped. */
const steps = (run: Run, length: number): Array<number> => Array.from({ length }, (_, index) => run.delays[index] ?? -1)

const documented = (
  name: string,
  schedule: Schedule.Schedule<unknown, number>,
  times: ReadonlyArray<number>,
  delay: (index: number, now: number) => number | undefined
) => {
  const delays: Array<number> = []
  let isDone = false
  for (let index = 0; index < times.length && !isDone; index++) {
    const value = delay(index, times[index])
    if (value === undefined) isDone = true
    else delays.push(value)
  }
  same(name, visible(drive(schedule, times)), { delays, isDone })
}

export const delaysAreDocumented = (first: Gap, second: Gap, third: Gap) =>
  once(() => {
    const times = at(first, second, third)
    const start = times[0]
    for (const count of [0, 1, 2, 5, 2.5, -1]) {
      documented(`recurs(${count})`, Schedule.recurs(count), times, (index) => index + 1 <= count ? 0 : undefined)
    }
    documented("forever", Schedule.forever, times, () => 0)
    documented("spaced", Schedule.spaced(7), times, () => 7)
    documented("exponential", Schedule.exponential(5), times, (index) => 5 * 2 ** index)
    documented("exponential by 3", Schedule.exponential(5, 3), times, (index) => 5 * 3 ** index)
    documented("fibonacci", Schedule.fibonacci(5), times, (index) => [5, 5, 10, 15][index])
    documented("windowed", Schedule.windowed(2), times, (_, now) => 2 - (now - start) % 2)
    documented("during", Schedule.during(3), times, (_, now) => now - start <= 3 ? 0 : undefined)
    documented("duration", Schedule.duration(4), times, (index) => index === 0 ? 4 : undefined)
    documented("upTo duration", Schedule.upTo(Schedule.spaced(7), { duration: 3 }), times, (_, now) =>
      now - start <= 3 ? 7 : undefined)
    documented("upTo both", Schedule.upTo(Schedule.spaced(7), { duration: 3, times: 2 }), times, (index, now) =>
      now - start <= 3 && index < 2 ? 7 : undefined)
  })

export const countsItsSteps = (first: Gap, second: Gap, third: Gap) =>
  once(() => {
    const times = at(first, second, third)
    for (
      const schedule of [
        Schedule.forever,
        Schedule.spaced(1),
        Schedule.fixed(2),
        Schedule.windowed(2)
      ]
    ) same("the outputs", drive(schedule, times).outputs, [0, 1, 2, 3])
    same("the outputs of recurs", drive(Schedule.recurs(2), times).outputs, [0, 1, 2])
  })

/** Schedules form a distributive lattice: `max` is the join and `min` the meet, and a stop is above all. */
export const isALattice = (a: Few, b: Few, c: Few) =>
  once(() => {
    for (const times of [[100, 102, 103, 107]]) {
      const run = (schedule: Schedule.Schedule<unknown, number>) => visible(drive(schedule, times))
      const [x, y, z] = [pick(a), pick(b), pick(c)]
      same("max of one", run(Schedule.max([x])), run(x))
      same("min of one", run(Schedule.min([x])), run(x))
      same("max x x", run(Schedule.max([x, x])), run(x))
      same("min x x", run(Schedule.min([x, x])), run(x))
      same("max commutes", run(Schedule.max([x, y])), run(Schedule.max([y, x])))
      same("min commutes", run(Schedule.min([x, y])), run(Schedule.min([y, x])))
      same("max associates", run(Schedule.max([x, Schedule.max([y, z])])), run(Schedule.max([x, y, z])))
      same("min associates", run(Schedule.min([x, Schedule.min([y, z])])), run(Schedule.min([x, y, z])))
      same("max absorbs", run(Schedule.max([x, Schedule.min([x, y])])), run(x))
      same("min absorbs", run(Schedule.min([x, Schedule.max([x, y])])), run(x))
      same(
        "max distributes",
        run(Schedule.max([x, Schedule.min([y, z])])),
        run(Schedule.min([Schedule.max([x, y]), Schedule.max([x, z])]))
      )
    }
  })

const vectors = [[100, 100, 100, 100], [100, 101, 103, 104], [100, 103, 106, 107], [100, 104, 104, 105]]

export const combinesDelays = (a: Pick, b: Pick) =>
  once(() => {
    for (const times of vectors) {
      const [x, y] = [steps(drive(pick(a), times), 4), steps(drive(pick(b), times), 4)]
      const max = x.map((delay, index) => delay === -1 || y[index] === -1 ? -1 : Math.max(delay, y[index]))
      const min = x.map((delay, index) => delay === -1 ? y[index] : y[index] === -1 ? delay : Math.min(delay, y[index]))
      same("max", steps(drive(Schedule.max([pick(a), pick(b)]), times), 4), max)
      same("min", steps(drive(Schedule.min([pick(a), pick(b)]), times), 4), min)
    }
  })

/** `concat` steps the second schedule for the first time when the first one stops. */
export const concatenates = (a: Pick, b: Pick) =>
  once(() => {
    for (const times of vectors) {
      const left = drive(pick(a), times)
      const right = drive(pick(b), times.slice(left.delays.length))
      same("concat", drive(Schedule.concat(pick(a), pick(b)), times), {
        delays: [...left.delays, ...right.delays],
        outputs: left.isDone ? [...left.outputs.slice(0, -1), ...right.outputs] : left.outputs,
        isDone: left.isDone && right.isDone
      })
    }
  })

export const keepsDelaysAndStops = (a: Pick, first: Gap) =>
  once(() => {
    const times = at(first, 1, 2)
    const run = drive(pick(a), times)
    const passed = drive(Schedule.passthrough(pick(a)), times)
    same("passthrough", visible(passed), visible(run))
    same("the outputs of passthrough", passed.outputs, run.outputs.map((_, index) => index))
    same("map", visible(drive(Schedule.map(pick(a), () => "x"), times)), visible(run))
    same("tap", drive(Schedule.tap(pick(a), () => Effect.void), times), run)
    same("upTo nothing", drive(Schedule.upTo(pick(a), {}), times), run)
    same("while true", drive(Schedule.while(pick(a), () => true), times), run)
    same(
      "addDelay",
      drive(Schedule.addDelay(pick(a), () => Effect.succeed(3)), times).delays,
      run.delays.map((delay) => delay + 3)
    )
  })

/** `jittered` with the lowest, the middle and the highest number that `Random` may draw. */
export const jitters = (a: Pick, draw: 0 | 1 | 2) =>
  once(() => {
    const times = at(1, 1, 1)
    const run = drive(pick(a), times)
    const random = { nextIntUnsafe: () => 0, nextDoubleUnsafe: () => draw / 2 }
    const jittered = drive(Schedule.jittered(pick(a)), times, random)
    check(jittered.isDone === run.isDone && jittered.delays.length === run.delays.length, "jittered stops as before")
    for (let index = 0; index < run.delays.length; index++) {
      const expected = run.delays[index] * (8 + 2 * draw)
      check(Math.abs(jittered.delays[index] * 10 - expected) < 0.001, "jittered goes from 80 % to 120 %")
    }
  })
