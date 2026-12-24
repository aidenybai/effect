// @mutant Cron.ts :: } else if (!reverse && nextDay > daysInMonth(current)) { => } else if (!reverse && nextDay > 31) {
// @mutant Cron.ts :: return reverse ? maxDayInMonth : 1 => return reverse ? 28 : 1
// @mutant Cron.ts :: const addDays = reverse ? Math.max(a, b) : Math.min(a, b) => const addDays = reverse ? Math.min(a, b) : Math.max(a, b)
// @mutant Cron.ts :: const disambiguation = onDstOverlap === "later" ? "later" : "compatible" => const disambiguation = "compatible"
// next, prev and match against a calendar of their own, around the ends of months and years, leap days
// and the end of daylight saving time in Berlin. The times that the start of it skips aren't covered:
// the docs promise nothing about them.
import * as Cron from "effect/Cron"
import * as DateTime from "effect/DateTime"
import * as Result from "effect/Result"
import { check } from "../../src/World.ts"
import { once, same } from "./laws.ts"

type Rule = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7

interface Fields {
  readonly days: ReadonlyArray<number>
  readonly months: ReadonlyArray<number>
  readonly weekdays: ReadonlyArray<number>
  readonly and?: boolean
}

const rules: ReadonlyArray<Fields> = [
  { days: [], months: [], weekdays: [] },
  { days: [31], months: [], weekdays: [] },
  { days: [29], months: [2], weekdays: [] },
  { days: [1, 30], months: [], weekdays: [3] },
  { days: [13, 29], months: [], weekdays: [4, 5], and: true },
  { days: [], months: [2, 12], weekdays: [0, 6] },
  { days: [30, 31], months: [1, 2, 4], weekdays: [] },
  { days: [], months: [3], weekdays: [] }
]

const minute = 60_000
const day = 1440 * minute
const hours = [6, 18]

const isLeap = (year: number) => year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0)

const monthLength = (year: number, month: number) =>
  month === 2 ? isLeap(year) ? 29 : 28 : month === 4 || month === 6 || month === 9 || month === 11 ? 30 : 31

/** 2023-01-01 was a Sunday, and 19358 days behind the epoch. */
const firstDay = 19358

interface CalendarDay {
  readonly index: number
  readonly month: number
  readonly date: number
  readonly weekday: number
}

/** The day at an index, counted by hand. */
const dayAt = (index: number): CalendarDay => {
  let left = index - firstDay
  let year = 2023
  for (; left >= (isLeap(year) ? 366 : 365); year++) left -= isLeap(year) ? 366 : 365
  let month = 1
  for (; left >= monthLength(year, month); month++) left -= monthLength(year, month)
  return { index, month, date: left + 1, weekday: (index - firstDay) % 7 }
}

const allows = (fields: Fields, { date, month, weekday }: CalendarDay) => {
  if (fields.months.length > 0 && !fields.months.includes(month)) return false
  const isDate = fields.days.includes(date)
  const isWeekday = fields.weekdays.includes(weekday)
  if (fields.days.length === 0) return fields.weekdays.length === 0 || isWeekday
  if (fields.weekdays.length === 0) return isDate
  return fields.and === true ? isDate && isWeekday : isDate || isWeekday
}

const crons = rules.map((fields) => Cron.make({ ...fields, hours, minutes: [30], tz: DateTime.zoneMakeOffset(0) }))

/** The first days of these months: 2024-01, -02, -03 and -05, 2025-01 and -03. */
const months = [365, 396, 425, 486, 731, 790]

/** The first occurrence in the direction, looking at one day after the other. */
const search = (fields: Fields, from: number, step: 1 | -1): number => {
  for (let index = Math.floor(from / day);; index += step) {
    if (!allows(fields, dayAt(index))) continue
    for (const hour of step === 1 ? hours : [18, 6]) {
      const at = index * day + (hour * 60 + 30) * minute
      if (step === 1 ? at > from : at < from) return at
    }
  }
}

/** The starts lie around the first day of a month, on an occurrence or just next to one. */
export const findsTheNearest = (rule: Rule, month: 0 | 1 | 2 | 3 | 4 | 5) =>
  once(() => {
    for (const offset of [-1, 0]) {
      for (const time of [390 * minute, 390 * minute + 500, day - 1000]) {
        const from = (firstDay + months[month] + offset) * day + time
        same(`next of ${from}`, Cron.next(crons[rule], from).getTime(), search(rules[rule], from, 1))
        if (rule === 2 && month < 3) continue
        same(`prev of ${from}`, Cron.prev(crons[rule], from).getTime(), search(rules[rule], from, -1))
      }
    }
  })

export const matchesTheCalendar = (rule: Rule, month: 0 | 1 | 2 | 3 | 4 | 5) =>
  once(() => {
    for (let offset = -2; offset < 2; offset++) {
      const current = dayAt(firstDay + months[month] + offset)
      const at = current.index * day + 390 * minute
      same(`match of ${at}`, Cron.match(crons[rule], at), allows(rules[rule], current))
      check(!Cron.match(crons[rule], at + 1000), "a second later")
      check(!Cron.match(crons[rule], at + minute), "a minute later")
      check(!Cron.match(crons[rule], at + 60 * minute), "an hour later")
    }
  })

export const enumerates = (rule: Rule) =>
  once(() => {
    let from = (firstDay + (rule === 2 ? 365 : 424)) * day
    const seen: Array<number> = []
    for (const date of Cron.sequence(crons[rule], from)) {
      seen.push(date.getTime())
      if (seen.length === (rule === 2 ? 2 : 4)) break
    }
    for (const at of seen) {
      from = search(rules[rule], from, 1)
      same("sequence", at, from)
    }
  })

/** In Berlin the clock went from 03:00 back to 02:00 at this time, on 2024-10-27. */
const fold = 1_729_990_800_000

/** The wall clock's minutes since 2024-10-27 00:00. */
const wall = (at: number) => (at - fold) / minute + (at < fold ? 180 : 120)

/**
 * The hour from 02:00 comes twice. "earlier" takes its first times only, "later" its second ones, and
 * "both" all.
 */
export const repeatsAsAsked = (policy: "earlier" | "later" | "both", start: 0 | 1 | 2 | 3) =>
  once(() => {
    const cron = Cron.make({
      minutes: [0, 45],
      hours: [1, 2, 3],
      days: [],
      months: [],
      weekdays: [],
      tz: DateTime.zoneMakeNamedUnsafe("Europe/Berlin"),
      onDstOverlap: policy
    })
    const all: Array<number> = []
    for (let at = fold - 150 * minute; at <= fold + 150 * minute; at += 15 * minute) {
      const hour = Math.floor(wall(at) / 60)
      const isRepeated = hour === 2 && (at < fold ? policy === "later" : policy === "earlier")
      const isMinute = wall(at) % 60 === 0 || wall(at) % 60 === 45
      if (hour >= 1 && hour <= 3 && isMinute && !isRepeated) all.push(at)
    }
    for (let step = 0; step < 4; step++) {
      const from = fold + (start * 4 + step - 8) * 15 * minute + step * 1000 - 1000
      const next = all.find((at) => at > from)
      const before = Math.max(...all.filter((at) => at < from))
      if (next !== undefined) same(`next of ${from}`, Cron.next(cron, from).getTime(), next)
      if (before > -Infinity) same(`prev of ${from}`, Cron.prev(cron, from).getTime(), before)
    }
  })

const range = (from: number, to: number, step = 1) => {
  const all: Array<number> = []
  for (let value = from; value <= to; value += step) all.push(value)
  return all
}

/** Fields of a cron expression with the values that they stand for in the minutes. */
const fields: ReadonlyArray<readonly [string, ReadonlyArray<number>]> = [
  ["*", []],
  ["*/20", [0, 20, 40]],
  ["7", [7]],
  ["50/3", [50, 53, 56, 59]],
  ["5-9", range(5, 9)],
  ["1-10/4", [1, 5, 9]],
  ["3,1,2-4", [1, 2, 3, 4]]
]

export const parses = (index: 0 | 1 | 2 | 3 | 4 | 5 | 6) =>
  once(() => {
    const [text, minutes] = fields[index]
    const cron = Result.getOrThrow(Cron.parse(`${text} 4 * jan-mar Mon,7`))
    same("the seconds", Array.from(cron.seconds), [0])
    same("the minutes", Array.from(cron.minutes), minutes)
    same("the hours", Array.from(cron.hours), [4])
    same("the days", Array.from(cron.days), [])
    same("the months", Array.from(cron.months), [1, 2, 3])
    same("the weekdays", Array.from(cron.weekdays), [0, 1])
    check(Cron.equals(Result.getOrThrow(Cron.parse(Cron.format(cron))), cron), "format is the inverse of parse")
    for (const wrong of ["60", "-1", "9-5", "1/0", "1/60", "a", "1.5", ""]) {
      check(Result.isFailure(Cron.parse(`1,${wrong} 4 * * *`)), `${wrong} is no field`)
    }
  })
