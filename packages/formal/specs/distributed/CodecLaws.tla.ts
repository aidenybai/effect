// @heap 10000
// @mutant eventlog/EventLogMessage.ts :: if (entry.parts[index] !== undefined) { => if (entry.parts[index] !== undefined && map.delete(part.id)) {
// @mutant eventlog/EventLogSessionAuth.ts :: if (state.offset !== payload.byteLength) { => if (false) {
// @mutant persistence/UserDirectories.ts :: if (env.xdg !== undefined && isAbsolute(platform, env.xdg)) { => if (env.xdg !== undefined) {
// It comes first, because Effect makes its decoders when its modules load.
import { asciiDecoder } from "./ascii.ts"

import * as ConfigProvider from "effect/ConfigProvider"
import * as Effect from "effect/Effect"
import { ChunkedMessage } from "effect/eventlog/EventLogMessage"
import * as EventLogSessionAuth from "effect/eventlog/EventLogSessionAuth"
import * as Exit from "effect/Exit"
import * as UserDirectories from "effect/persistence/UserDirectories"
import { check, World } from "../../src/World.ts"

if (TextDecoder as unknown !== asciiDecoder) throw new Error("the decoder of the host is still there")
const world = new World()
ChunkedMessage.chunkSize = 2

// One call per run: every call moves the counter of the fiber ids on, so calls in a row would never end.
let isDone = false
const once = () => {
  const isFirst = !isDone
  isDone = true
  return isFirst
}

const bytes = (length: number, first = 1) => {
  const result = new Uint8Array(length)
  for (let i = 0; i < length; i++) result[i] = first + i
  return result
}
const isEqual = (left: Uint8Array, right: Uint8Array) =>
  left.length === right.length && left.every((byte, index) => byte === right[index])

/** The parts of a message give it back in any order, and a part that comes twice changes nothing. */
export const chunksJoin = (length: 0 | 1 | 2 | 3 | 5 | 6, order: "012" | "021" | "102" | "120" | "201" | "210") => {
  if (!once()) return
  const data = bytes(length)
  const parts = ChunkedMessage.split(7, data)
  const state = ChunkedMessage.initialJoinState()
  const arrivals = order.split("").map(Number).filter((index) => index < parts.length)
  arrivals.forEach((index, at) => {
    const joined = ChunkedMessage.join(state, parts[index])
    if (at < arrivals.length - 1) {
      check(joined === undefined, "incomplete")
      check(ChunkedMessage.join(state, parts[index]) === undefined, "a part twice")
    } else {
      check(joined !== undefined && isEqual(joined, data) && state.size === 0, "joined")
    }
  })
}

const remoteIds = { empty: "", text: "a", bytes: new Uint8Array([0, 171]) }

/** What was signed is what the server reads, and nothing can be added to it or cut off. */
export const authRoundTrip = (remoteId: "empty" | "text" | "bytes", publicKey: "" | "a" | "ab", challenge: 0 | 2) => {
  if (!once()) return
  const payload = {
    remoteId: remoteIds[remoteId],
    publicKey,
    challenge: bytes(challenge, 0),
    signingPublicKey: bytes(32)
  }
  const encoded = world.sync(EventLogSessionAuth.encodeSessionAuthPayload(payload))
  const decoded = world.sync(EventLogSessionAuth.decodeSessionAuthPayload(encoded))
  check(decoded.remoteId === (remoteId === "bytes" ? "00ab" : payload.remoteId), "remote id")
  check(decoded.publicKey === publicKey, "public key")
  check(isEqual(decoded.challenge, payload.challenge), "challenge")
  check(isEqual(decoded.signingPublicKey, payload.signingPublicKey), "signing key")
  const longer = new Uint8Array(encoded.length + 1)
  longer.set(encoded)
  for (const other of [longer, encoded.slice(0, encoded.length - 1)]) {
    check(Exit.isFailure(world.syncExit(EventLogSessionAuth.decodeSessionAuthPayload(other))), "another length")
  }
}

/** The directory of an app is absolute, whatever the XDG variable says, and `undefined` only without a home. */
export const directories = (
  platform: "linux" | "darwin" | "win32",
  kind: "config" | "data" | "cache" | "state",
  xdg: "" | "relative" | "/xdg/",
  hasHome: boolean
) => {
  if (!once()) return
  const env: Record<string, string> = { [`XDG_${kind.toUpperCase()}_HOME`]: xdg }
  if (hasHome) env[platform === "win32" ? "USERPROFILE" : "HOME"] = platform === "win32" ? "C:\\me" : "/me"
  const exit = world.syncExit(Effect.provideService(
    UserDirectories.make({ platform })[kind]("app"),
    ConfigProvider.ConfigProvider,
    ConfigProvider.fromUnknown(env)
  ))
  if (!hasHome && xdg !== "/xdg/") return check(Exit.isFailure(exit), "no home")
  check(Exit.isSuccess(exit), "found")
  const path = Exit.isSuccess(exit) ? exit.value : ""
  check(path.startsWith("/") || path.startsWith("C:\\"), "absolute")
  check(path.split(/[\\/]/).includes("app") && !/[\\/]{2}/.test(path), "of the app")
}
