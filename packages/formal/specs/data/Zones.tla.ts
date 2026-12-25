// @mutant internal/dateTime.ts :: adjustedMillis - constDayMillis, => adjustedMillis,
// @mutant internal/dateTime.ts :: return makeZonedProto(lo, zone) => return makeZonedProto(hi, zone)
// @mutant internal/dateTime.ts :: if (disambiguation === "earlier" || disambiguation === "compatible") { => if (disambiguation === "earlier") {
// @mutant internal/dateTime.ts :: if (laterOffset === beforeOffset) { => if (laterOffset !== beforeOffset) {
// @mutant internal/dateTime.ts :: if (diffStart < diffEnd) { => if (diffStart <= diffEnd) {
// @mutant internal/dateTime.ts :: date.setUTCMinutes(59, 59, 999) => date.setUTCMinutes(59, 59, 0)
import * as DateTime from "effect/DateTime"

// `change` is the instant at which the zone goes from the offset `before` to the offset `after`.
const zones = [
  { id: "America/New_York", change: Date.UTC(2025, 2, 9, 7), before: -18000000, after: -14400000 },
  { id: "America/New_York", change: Date.UTC(2025, 10, 2, 6), before: -14400000, after: -18000000 },
  { id: "Australia/Lord_Howe", change: Date.UTC(2025, 9, 4, 15, 30), before: 37800000, after: 39600000 },
  { id: "Australia/Lord_Howe", change: Date.UTC(2025, 3, 5, 15), before: 39600000, after: 37800000 },
  { id: "America/St_Johns", change: Date.UTC(2006, 3, 2, 3, 31), before: -12600000, after: -9000000 },
  { id: "Pacific/Apia", change: Date.UTC(2011, 11, 30, 10), before: -36000000, after: 50400000 }
]
const deltas = [0, 1, -1, 1799999, -1800000, 3599999, 3600000, -3600000, -3600001, 43200000, -86400000]
const units = [
  { name: "second", size: 1000 },
  { name: "minute", size: 60000 },
  { name: "hour", size: 3600000 },
  { name: "day", size: 86400000 }
] as const

interface Zone {
  readonly before: number
  readonly after: number
}
type Call =
  | { readonly op: "none" }
  | { readonly op: "wall"; readonly zone: Zone; readonly at: number }
  | {
    readonly op: "resolve"
    readonly zone: Zone
    readonly end: "before" | "after"
    readonly delta: number
    readonly choice: DateTime.Disambiguation
  }
  | {
    readonly op: "startOf" | "endOf" | "nearest"
    readonly zone: Zone
    readonly at: number
    readonly phase: number
    readonly size: number
  }

const round = (
  op: "startOf" | "endOf" | "nearest",
  time: DateTime.Zoned,
  unit: "second" | "minute" | "hour" | "day"
): DateTime.Zoned => {
  switch (op) {
    case "startOf":
      return DateTime.startOf(time, unit)
    case "endOf":
      return DateTime.endOf(time, unit)
    case "nearest":
      return DateTime.nearest(time, unit)
  }
}

const phaseOf = (change: number) => ((change % 86400000) + 86400000) % 86400000

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...zones.flatMap(({ after, before, change }): ReadonlyArray<Call> => {
    const zone = { before, after }
    return [
      ...deltas.map((at): Call => ({ op: "wall", zone, at })),
      ...(["before", "after"] as const).flatMap((end) =>
        deltas.flatMap((delta) =>
          (["earlier", "later", "compatible", "reject"] as const).map((choice): Call => ({
            op: "resolve",
            zone,
            end,
            delta,
            choice
          }))
        )
      ),
      ...(["startOf", "endOf", "nearest"] as const).flatMap((op) =>
        deltas.flatMap((at) => units.map(({ size }): Call => ({ op, zone, at, phase: phaseOf(change), size })))
      )
    ]
  })
]

type Answer = { readonly none: true } | { readonly wall: number } | { readonly instant: number }

const run = (call: Call): Answer => {
  if (call.op === "none") {
    return { none: true }
  }
  const zone = zones.find(({ after, before }) => before === call.zone.before && after === call.zone.after)
  if (zone === undefined) {
    return { none: true }
  }
  const { change, id } = zone
  switch (call.op) {
    case "wall": {
      const time = DateTime.makeZonedUnsafe(change + call.at, { timeZone: id })
      return { wall: DateTime.toDate(time).getTime() - change }
    }
    case "resolve": {
      const wall = change + call.delta + (call.end === "before" ? zone.before : zone.after)
      try {
        const time = DateTime.makeZonedUnsafe(wall, {
          timeZone: id,
          adjustForTimeZone: true,
          disambiguation: call.choice
        })
        return { instant: time.epochMilliseconds - change }
      } catch {
        return { none: true }
      }
    }
    default: {
      const time = DateTime.makeZonedUnsafe(change + call.at, { timeZone: id })
      const unit = units.find(({ size }) => size === call.size)?.name ?? "second"
      return { instant: round(call.op, time, unit).epochMilliseconds - change }
    }
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Zones.tla */
export const refinesZones = () => ({ call: calls[count], answer: run(calls[count]) })
