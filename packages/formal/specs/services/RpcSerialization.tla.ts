// @heap 10000
// @mutant rpc/RpcSerialization.ts :: buffer = buffer.slice(position) => buffer = ""
// @mutant rpc/RpcSerialization.ts :: buffer[nlIndex - 1] === "\r" ? nlIndex - 1 : nlIndex => nlIndex - 1
// @mutant rpc/RpcSerialization.ts :: if (batch.size === batch.responses.size) { => if (true) {
// @mutant rpc/RpcSerialization.ts :: ...(response.isNotification ? {} : { id: response.id }), => id: response.id,
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import type { FromClientEncoded, FromServerEncoded } from "effect/rpc/RpcMessage"
import * as RpcSerialization from "effect/rpc/RpcSerialization"
import { check } from "../../src/World.ts"

type Item = "" | "\n" | "\r\n" | "é"

/** Reads a text in chunks that end at the cuts. It is split between characters. */
const read = (parser: RpcSerialization.Parser, text: string, cuts: ReadonlyArray<number>) => {
  const items: Array<unknown> = []
  let start = 0
  for (const cut of [...cuts, text.length]) {
    items.push(...parser.decode(text.slice(start, Math.max(start, cut))))
    start = Math.max(start, cut)
  }
  return JSON.stringify(items)
}

/** `SplitInvariance` of LineFramingProofs.tla on the source. */
export const anySplit = (
  a: Item,
  b: Item,
  end: "\n" | "\r\n" | "\n\n",
  cut: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9,
  second: 0 | 1 | 2 | 3
) => {
  const parser = RpcSerialization.ndjson.makeUnsafe()
  const text = `${JSON.stringify(a)}${end}${JSON.stringify([b])}${end}`
  const expected = JSON.stringify([a, [b]])
  check(read(parser, text, []) === expected, "one chunk")
  check(read(parser, text, [cut, cut + second]) === expected, `${JSON.stringify(text)} at ${cut} and ${cut + second}`)
  check(read(parser, parser.encode([a, [b]]) as string, [cut]) === expected, "encode")
}

export const reportsABrokenLine = (cut: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8) => {
  let errors = 0
  const parser = RpcSerialization.ndjson.makeUnsafe({
    onDecodeError: () => {
      errors++
    }
  })
  check(read(parser, "1\n{\n \n2\n", [cut]) === "[1,2]" && errors === 1, "a broken line took others with it")
}

const requestId = "7"
const messages = {
  request: { _tag: "Request", id: requestId, tag: "Add", payload: { a: 1 }, headers: [["a", "b"]] },
  notification: { _tag: "Request", id: "", tag: "Add", payload: null, headers: [], isNotification: true },
  ping: { _tag: "Ping" },
  ack: { _tag: "Ack", requestId },
  interrupt: { _tag: "Interrupt", requestId },
  eof: { _tag: "Eof" },
  chunk: { _tag: "Chunk", requestId, values: [1, null] },
  success: { _tag: "Exit", requestId, exit: { _tag: "Success", value: null } },
  failure: { _tag: "Exit", requestId, exit: { _tag: "Failure", cause: [{ _tag: "Fail", error: "e" }] } },
  defect: { _tag: "Defect", defect: "d" }
} as const satisfies Record<string, FromClientEncoded | FromServerEncoded>

export const jsonRpcRoundTrip = (
  kind:
    | "request"
    | "notification"
    | "ping"
    | "ack"
    | "interrupt"
    | "eof"
    | "chunk"
    | "success"
    | "failure"
    | "defect",
  isLines: boolean
) => {
  const parser = (isLines ? RpcSerialization.ndJsonRpc() : RpcSerialization.jsonRpc()).makeUnsafe()
  const message = messages[kind]
  const decoded = parser.decode(parser.encode(message)!)
  const sort = (value: object) => JSON.stringify(Object.entries(value).sort(([a], [b]) => a < b ? -1 : 1))
  check(decoded.length === 1 && sort(decoded[0] as object) === sort(message), JSON.stringify(decoded))
}

/** A batch has one answer, after the last exit, whatever the order of the exits is. A notification has none. */
export const answersABatchOnce = (first: 1 | 2 | 3, second: 1 | 2 | 3, hasNotification: boolean) => {
  if (first === second) return
  const parser = RpcSerialization.jsonRpc().makeUnsafe()
  const requests = [1, 2, 3].map((id) => ({ jsonrpc: "2.0", id, method: "m" }))
  parser.decode(JSON.stringify(hasNotification ? [...requests, { jsonrpc: "2.0", method: "n" }] : requests))
  const order = [first, second, 6 - first - second]
  const answers = order.map((id) =>
    parser.encode({ _tag: "Exit", requestId: id, exit: { _tag: "Success", value: id * 10 } })
  )
  check(answers[0] === undefined && answers[1] === undefined, "an answer before the last exit")
  const answer = JSON.parse(answers[2] as string) as ReadonlyArray<{ readonly id: number; readonly result: number }>
  check(answer.map(({ id }) => id).join() === order.join(), "the answer has other ids")
  check(answer.every(({ id, result }) => result === id * 10), "the answer has other results")
}

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0
