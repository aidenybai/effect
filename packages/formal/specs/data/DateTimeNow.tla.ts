// @mutant internal/dateTime.ts :: effect.map(now, isLessThan(self)) => effect.map(now, isGreaterThan(self))
// @mutant internal/dateTime.ts :: effect.map(now, isGreaterThan(self)) => effect.map(now, isLessThan(self))
// @mutant DateTime.ts :: Effect.flatMap(now, setZoneCurrent) => Effect.flatMap(Effect.sync(() => makeUnsafe(0)), setZoneCurrent)
// @mutant internal/dateTime.ts :: timeZone: self._tag === "Utc" ? "UTC" : intlTimeZone(self.zone), => timeZone: "UTC",
import * as DateTime from "effect/DateTime"
import * as Effect from "effect/Effect"
import * as Equal from "effect/Equal"
import * as Exit from "effect/Exit"
import type * as Layer from "effect/Layer"
import { check, World } from "../../src/World.ts"

const hour = 3600000
const times = [0, 1, 1709249415250, -1]
const offset = DateTime.zoneMakeOffset(5.5 * hour)
const named = DateTime.zoneMakeNamedUnsafe("America/New_York")

const at = (millis: number) => {
  const world = new World()
  world.now = millis
  return world
}

/** The clock of the fiber decides what now is. */
const clocks = (time: number) => () => {
  const world = at(time)
  check(DateTime.toEpochMillis(world.sync(DateTime.now)) === time, "now is the time of the clock")
  check(world.sync(DateTime.nowAsDate).getTime() === time, "nowAsDate too")
}

const compares = (time: number, other: number) => () => {
  const world = at(time)
  for (const self of [DateTime.makeUnsafe(other), DateTime.setZone(DateTime.makeUnsafe(other), offset)]) {
    check(world.sync(DateTime.isFuture(self)) === other > time, "isFuture is after now")
    check(world.sync(DateTime.isPast(self)) === other < time, "isPast is before now")
  }
}

type Provide = <A, E>(self: Effect.Effect<A, E, DateTime.CurrentTimeZone>) => Effect.Effect<A, unknown>
const byLayer = <E>(layer: Layer.Layer<DateTime.CurrentTimeZone, E>): Provide => (self) => Effect.provide(self, layer)

const local = DateTime.zoneMakeLocal()
const ways: ReadonlyArray<readonly [DateTime.TimeZone, Provide]> = [
  [offset, DateTime.withCurrentZone(offset)],
  [offset, (self) => DateTime.withCurrentZone(self, offset)],
  [offset, DateTime.withCurrentZoneOffset(5.5 * hour)],
  [offset, byLayer(DateTime.layerCurrentZone(offset))],
  [offset, byLayer(DateTime.layerCurrentZoneOffset(5.5 * hour))],
  [named, DateTime.withCurrentZone(named)],
  [named, DateTime.withCurrentZoneNamed("America/New_York")],
  [named, byLayer(DateTime.layerCurrentZoneNamed("America/New_York"))],
  [local, DateTime.withCurrentZoneLocal],
  [local, byLayer(DateTime.layerCurrentZoneLocal)]
]

/** Every way to provide the time zone gives the same one. */
const provides = ([zone, provide]: typeof ways[number]) => () => {
  const world = at(times[2])
  const now = world.sync(provide(DateTime.nowInCurrentZone) as Effect.Effect<DateTime.Zoned>)
  check(DateTime.toEpochMillis(now) === times[2] && Equal.equals(now.zone, zone), "nowInCurrentZone")
  const set = world.sync(provide(DateTime.setZoneCurrent(DateTime.makeUnsafe(5))) as Effect.Effect<DateTime.Zoned>)
  check(Equal.equals(set, DateTime.setZone(DateTime.makeUnsafe(5), zone)), "setZoneCurrent is setZone")
}

const missingZones = () => {
  const world = at(times[2])
  const isFailure = (effect: Effect.Effect<unknown, unknown>) => Exit.isFailure(world.syncExit(effect))
  check(Equal.equals(world.sync(DateTime.zoneMakeNamedEffect("America/New_York")), named), "zoneMakeNamedEffect")
  check(isFailure(DateTime.zoneMakeNamedEffect("Nowhere")), "fails for a zone that doesn't exist")
  check(isFailure(DateTime.withCurrentZoneNamed(DateTime.now, "Nowhere")), "withCurrentZoneNamed too")
  check(isFailure(Effect.provide(DateTime.now, DateTime.layerCurrentZoneNamed("Nowhere"))), "and the layer")
}

const utc = DateTime.makeUnsafe(times[2])
const texts: ReadonlyArray<readonly [DateTime.DateTime, string]> = [
  [utc, "UTC"],
  [DateTime.setZone(utc, offset), "+05:30"],
  [DateTime.setZone(utc, named), "America/New_York"]
]

/** The texts are those of `Intl.DateTimeFormat` for the zone of the value. */
const formats = ([self, timeZone]: typeof texts[number], locale: string) => () => {
  const options = { dateStyle: "short", timeStyle: "long" } as const
  const inZone = new Intl.DateTimeFormat(locale, { ...options, timeZone })
  const inUtc = new Intl.DateTimeFormat(locale, { ...options, timeZone: "UTC" })
  // The zone of the host isn't a part of the model
  const inTokyo = { ...options, timeZone: "Asia/Tokyo" }
  const text = inZone.format(times[2])
  check(DateTime.format(self, { ...options, locale }) === text, "format")
  check(DateTime.format({ ...options, locale })(self) === text, "format, piped")
  check(DateTime.formatIntl(self, inZone) === text, "formatIntl")
  check(DateTime.formatUtc(self, { ...options, locale }) === inUtc.format(times[2]), "formatUtc")
  check(
    DateTime.formatLocal(self, { ...inTokyo, locale }) === new Intl.DateTimeFormat(locale, inTokyo).format(times[2]),
    "formatLocal"
  )
}

const cases: ReadonlyArray<() => void> = [
  ...times.map(clocks),
  ...times.flatMap((time) => [time - 1, time, time + 1].map((other) => compares(time, other))),
  missingZones,
  ...ways.map(provides),
  ...texts.flatMap((text) => ["en-US", "de-DE"].map((locale) => formats(text, locale)))
]
let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
