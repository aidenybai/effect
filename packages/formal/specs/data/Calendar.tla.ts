// @mutant internal/dateTime.ts :: date.setUTCMonth(date.getUTCMonth() + parts.months + 1, 0) => date.setUTCMonth(date.getUTCMonth() + parts.months)
// @mutant internal/dateTime.ts :: date.getUTCFullYear() + parts.years, => date.getUTCFullYear() + parts.years + (parts.years < 0 ? 1 : 0),
// @mutant internal/dateTime.ts :: parts.weeks * 7) => parts.weeks * 6)
// @mutant internal/dateTime.ts :: date.setUTCMonth(date.getUTCMonth() + 1, 0) => date.setUTCMonth(date.getUTCMonth(), 30)
// @mutant internal/dateTime.ts :: date.setUTCDate(date.getUTCDate() - diff) => date.setUTCDate(date.getUTCDate() - diff - 1)
// @mutant internal/dateTime.ts :: date.setUTCMonth(0, 1) => date.setUTCMonth(0)
// @mutant internal/dateTime.ts :: weekDay: date.getUTCDay() => weekDay: date.getUTCDay() || 7
import * as DateTime from "effect/DateTime"

interface CalendarDate {
  readonly month: number
  readonly day: number
}
type Unit = "month" | "year"
type WeekDay = 0 | 1 | 2 | 3 | 4 | 5 | 6
type Call =
  | { readonly op: "none" }
  | { readonly op: "number" | "weekday"; readonly date: CalendarDate }
  | {
    readonly op: "addDays" | "addWeeks" | "addMonths" | "addYears"
    readonly date: CalendarDate
    readonly amount: number
  }
  | { readonly op: "startOf" | "endOf" | "nearest"; readonly date: CalendarDate; readonly unit: Unit }
  | { readonly op: "startOfWeek" | "endOfWeek" | "nearestWeek"; readonly date: CalendarDate; readonly first: WeekDay }

type Answer =
  | { readonly none: true }
  | { readonly number: number }
  | { readonly weekday: number }
  | { readonly date: CalendarDate }

const day = 86400000

const dates: ReadonlyArray<CalendarDate> = ([
  [1970, 1, 1],
  [2024, 2, 29],
  [2024, 1, 31],
  [2024, 7, 2],
  [2023, 7, 2],
  [2023, 2, 14],
  [2023, 2, 15],
  [2000, 2, 29],
  [1900, 2, 28],
  [2100, 3, 31],
  [1999, 12, 31],
  [2025, 4, 16],
  [1969, 11, 30],
  [400, 2, 29],
  [0, 2, 29],
  [-1, 12, 31],
  [-4, 2, 29],
  [-400, 1, 1]
] as const).map(([year, month, day]) => ({ month: year * 12 + month - 1, day }))

const calls: ReadonlyArray<Call> = [
  { op: "none" },
  ...dates.flatMap((date): ReadonlyArray<Call> => [
    { op: "number", date },
    { op: "weekday", date },
    ...(["addDays", "addWeeks", "addMonths", "addYears"] as const).flatMap((op) =>
      [0, 1, -1, 2, -11, 12, 13, -48, 100, -1200].map((amount): Call => ({ op, date, amount }))
    ),
    ...(["startOf", "endOf", "nearest"] as const).flatMap((op) =>
      (["month", "year"] as const).map((unit): Call => ({ op, date, unit }))
    ),
    ...(["startOfWeek", "endOfWeek", "nearestWeek"] as const).flatMap((op) =>
      ([0, 1, 2, 3, 4, 5, 6] as const).map((first): Call => ({ op, date, first }))
    )
  ])
]

const make = ({ day, month }: CalendarDate): DateTime.Utc =>
  DateTime.makeUnsafe({ year: Math.floor(month / 12), month: month - Math.floor(month / 12) * 12 + 1, day })

const dateOf = (self: DateTime.Utc): { readonly date: CalendarDate } => {
  const { day, month, year } = DateTime.toPartsUtc(self)
  return { date: { month: year * 12 + month - 1, day } }
}
const numberOf = (self: DateTime.Utc) => ({ number: Math.floor(self.epochMilliseconds / day) })

const run = (call: Call): Answer => {
  switch (call.op) {
    case "none":
      return { none: true }
    case "number":
      return { number: make(call.date).epochMilliseconds / day }
    case "weekday":
      return { weekday: DateTime.toPartsUtc(make(call.date)).weekDay }
    case "addDays":
      return numberOf(DateTime.add(make(call.date), { days: call.amount }))
    case "addWeeks":
      return numberOf(DateTime.add(make(call.date), { weeks: call.amount }))
    case "addMonths":
      return dateOf(DateTime.add(make(call.date), { months: call.amount }))
    case "addYears":
      return dateOf(DateTime.add(make(call.date), { years: call.amount }))
    case "startOf":
      return dateOf(DateTime.startOf(make(call.date), call.unit))
    case "endOf":
      return dateOf(DateTime.endOf(make(call.date), call.unit))
    case "nearest":
      return dateOf(DateTime.nearest(make(call.date), call.unit))
    case "startOfWeek":
      return numberOf(DateTime.startOf(make(call.date), "week", { weekStartsOn: call.first }))
    case "endOfWeek":
      return numberOf(DateTime.endOf(make(call.date), "week", { weekStartsOn: call.first }))
    case "nearestWeek":
      return numberOf(DateTime.nearest(make(call.date), "week", { weekStartsOn: call.first }))
  }
}

let count = 0

/** Makes the next call. */
export const next = () => {
  if (count < calls.length - 1) count++
}

/** @refines ./Calendar.tla */
export const refinesCalendar = () => ({ call: calls[count], answer: run(calls[count]) })
