// @mutant ChannelSchema.ts :: const decode = Schema.decodeEffect(Schema.NonEmptyArray(schema), options) => const decode = (chunk: any) => Schema.decodeEffect(Schema.NonEmptyArray(schema), options)([chunk[0]])
// ChannelSchema codes each chunk on its own: no chunk is joined or cut, the order and the end stay, and
// the chunks in front of one that doesn't fit the schema get through.
import * as Channel from "effect/Channel"
import * as ChannelSchema from "effect/ChannelSchema"
import * as Effect from "effect/Effect"
import * as Schema from "effect/Schema"
import * as Stream from "effect/Stream"
import { type Bit, chunked, cut, type End, number, once, same } from "./laws.ts"

const Code = Schema.Struct({ value: Schema.Number })

const chunksOf = <A, E>(channel: Channel.Channel<ReadonlyArray<A>, E, unknown>) => {
  const chunks: Array<ReadonlyArray<A>> = []
  const end = Effect.runSync(Effect.match(
    Channel.runForEach(channel, (chunk) =>
      Effect.sync(() => {
        chunks.push(chunk)
      })),
    { onSuccess: () => "done", onFailure: (error: any) => typeof error === "string" ? error : error._tag }
  ))
  return { chunks, end }
}

export const codesEachChunk = (a: Bit, b: Bit, cuts: 0 | 1 | 2 | 3, wrong: 0 | 1 | 2 | 3, end: End) =>
  once(() => {
    const all = number([a, b, 1]).map((value) => ({ value }))
    const chunks = cut(all, cuts)
    const channel = Stream.toChannel(chunked(chunks, end))
    const coded = channel.pipe(
      Channel.pipeTo(ChannelSchema.encode(Code)<string>()),
      Channel.pipeTo(ChannelSchema.decode(Code)())
    )
    same("the round trip", chunksOf(coded), { chunks, end })
    const broken = all.map((element, index) => index === wrong ? { value: "x" } : element)
    const first = cut(broken, cuts).findIndex((chunk) => chunk.some(({ value }) => value === "x"))
    same(
      "decode",
      chunksOf(
        Stream.toChannel(chunked(cut(broken, cuts), end)).pipe(
          Channel.pipeTo(ChannelSchema.decodeUnknown(Code)<string>())
        )
      ),
      first === -1 ? { chunks, end } : { chunks: chunks.slice(0, first), end: "SchemaError" }
    )
  })
