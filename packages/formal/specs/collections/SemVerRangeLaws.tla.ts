// @mutant SemVerRange.ts :: component !== 0) + 1 || n => component !== 0) + 1 || 1
// @mutant SemVerRange.ts :: return [bound(">=", after(self.components, n), z)] => return [bound(">", self.components, z)]
// @mutant SemVerRange.ts :: bound.prerelease.length > 0 && sameCore(bound, version) => bound.prerelease.length > 0
import * as Equal from "effect/Equal"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import * as SemVer from "effect/SemVer"
import * as SemVerRange from "effect/SemVerRange"
import { check } from "../../src/World.ts"
import { byValue, compareLists, compareVersions, coreOf, cores } from "./semVerSupport.ts"

/** A version whose last components may be missing. Only a full one has a prerelease. */
interface Partial {
  readonly components: ReadonlyArray<number>
  readonly prerelease: string
}

type Operator = "=" | "<" | "<=" | ">" | ">=" | "~" | "^"

const partials: Array<Partial> = [{ components: [], prerelease: "" }]
for (const major of [0, 1]) {
  partials.push({ components: [major], prerelease: "" })
  for (const minor of [0, 1]) {
    partials.push({ components: [major, minor], prerelease: "" })
    for (const patch of [0, 1]) {
      for (const prerelease of ["", "-0", "-a"]) partials.push({ components: [major, minor, patch], prerelease })
    }
  }
}

const write = (partial: Partial) =>
  partial.components.length === 0 ? "*" : partial.components.join(".") + partial.prerelease

/** A 2 is above every bound for its component, so the components after it don't matter. */
const versions: Array<SemVer.SemVer> = []
for (const core of cores([0, 1, 2])) {
  if ((core[0] === 2 && core[1] + core[2] > 0) || (core[1] === 2 && core[2] > 0)) continue
  for (const prerelease of ["", "-0", "-a"]) versions.push(SemVer.parseUnsafe(core.join(".") + prerelease))
}

const fewPartials = partials.filter(({ components, prerelease }) => components[2] !== 1 && prerelease !== "-0")
const fewVersions = versions.filter((version) => version.minor < 2 && version.patch < 2 && version.prerelease[0] !== 0)

/** Compares only the components that the partial version has. */
const comparePrefix = (version: SemVer.SemVer, partial: Partial) =>
  compareLists(coreOf(version).slice(0, partial.components.length), partial.components, byValue)

const agrees = (version: SemVer.SemVer, partial: Partial, count: number) =>
  coreOf(version).slice(0, count).every((component, index) => component === partial.components[index])

/**
 * What a comparator means, by the components and not by bounds. The first prerelease of `1.2.0` belongs to `>=1.2` only
 * when prereleases take part.
 */
const satisfies = (
  version: SemVer.SemVer,
  operator: Operator,
  partial: Partial,
  includePrerelease: boolean
): boolean => {
  const { components } = partial
  if (components.length === 3) {
    const order = compareVersions(version, SemVer.parseUnsafe(write(partial)))
    switch (operator) {
      case "=":
        return order === 0
      case "<":
        return order < 0
      case "<=":
        return order <= 0
      case ">":
        return order > 0
      case ">=":
        return order >= 0
      case "~":
        return order >= 0 && agrees(version, partial, 2)
      case "^": {
        const first = components.findIndex((component) => component !== 0)
        return order >= 0 && agrees(version, partial, first === -1 ? 3 : first + 1)
      }
    }
  }
  const order = comparePrefix(version, partial)
  const isFirst = coreOf(version).slice(components.length).every((component) => component === 0)
  const isBelow = components.length > 0 && order === 0 && isFirst && version.prerelease.length > 0 && !includePrerelease
  switch (operator) {
    case "=":
    case "~":
      return order === 0 && !isBelow
    case "^":
      return isBelow
        ? false
        : components[0] === 0 && components.length === 2
        ? order === 0
        : agrees(version, partial, Math.min(1, components.length)) && order >= 0
    case "<":
      return order < 0
    case "<=":
      return order <= 0
    case ">":
      return order > 0
    case ">=":
      return order >= 0 && !isBelow
  }
}

/** Whether a comparator names a prerelease of the same core. */
const names = (version: SemVer.SemVer, partial: Partial) => partial.prerelease !== "" && agrees(version, partial, 3)

const admits = (version: SemVer.SemVer, operator: Operator, partial: Partial, includePrerelease: boolean) =>
  satisfies(version, operator, partial, includePrerelease)
  && (includePrerelease || version.prerelease.length === 0 || names(version, partial))

export const comparators = (operator: Operator) => {
  for (const partial of partials) {
    const text = operator + write(partial)
    const range = SemVerRange.parseUnsafe(text)
    check(SemVerRange.format(range) === (operator === "=" ? write(partial) : text), "format keeps the operator")
    check(Equal.equals(SemVerRange.parseUnsafe(SemVerRange.format(range)), range), "parse reads what format writes")
    check(Equal.equals(SemVerRange.parseUnsafe(`${operator} ${write(partial)}`), range), "a space after the operator")
    for (const version of versions) {
      for (const includePrerelease of [false, true]) {
        check(
          SemVerRange.matches(range, version, { includePrerelease })
            === admits(version, operator, partial, includePrerelease),
          "a range matches the versions it stands for"
        )
      }
    }
  }
}

/** The constructors write the range that they document. */
export const constructs = () => {
  const make = {
    "": SemVerRange.exact,
    ">": SemVerRange.greaterThan,
    ">=": SemVerRange.greaterThanOrEqualTo,
    "<": SemVerRange.lessThan,
    "<=": SemVerRange.lessThanOrEqualTo,
    "^": SemVerRange.caret,
    "~": SemVerRange.tilde
  }
  for (const version of fewVersions) {
    const text = SemVer.format(version)
    for (const operator of ["", ">", ">=", "<", "<=", "^", "~"] as const) {
      const range = make[operator](SemVer.withBuild(version, ["b"]))
      check(SemVerRange.format(range) === operator + text, "a constructor drops build metadata")
      check(Equal.equals(range, SemVerRange.parseUnsafe(operator + text)), "a constructor is the parsed range")
    }
  }
}

const some: ReadonlyArray<readonly [Operator, Partial]> = [
  ["=", { components: [], prerelease: "" }],
  ["=", { components: [1], prerelease: "" }],
  [">=", { components: [0, 1], prerelease: "" }],
  ["<", { components: [1, 1, 0], prerelease: "" }],
  [">", { components: [1, 0, 0], prerelease: "-0" }],
  ["<=", { components: [1, 0, 0], prerelease: "-a" }],
  ["^", { components: [0, 1, 0], prerelease: "-a" }],
  ["~", { components: [1, 0], prerelease: "" }]
]

/** Comparators in a set have to match all, and one of the alternatives has to match. */
export const combines = () => {
  for (const [operator, partial] of some) {
    for (const [other, limit] of some) {
      const left = operator + write(partial)
      const right = other + write(limit)
      const both = SemVerRange.parseUnsafe(`${left}  ${right}`)
      const either = SemVerRange.parseUnsafe(` ${left}||${right} `)
      for (const version of fewVersions) {
        for (const includePrerelease of [false, true]) {
          const isBoth = satisfies(version, operator, partial, includePrerelease)
            && satisfies(version, other, limit, includePrerelease)
            && (includePrerelease || version.prerelease.length === 0 || names(version, partial) ||
              names(version, limit))
          check(SemVerRange.matches(both, version, { includePrerelease }) === isBoth, "a set matches what all match")
          const isEither = admits(version, operator, partial, includePrerelease)
            || admits(version, other, limit, includePrerelease)
          check(SemVerRange.matches(either, version, { includePrerelease }) === isEither, "alternatives are a union")
        }
      }
    }
  }
}

/** A hyphen range is `>=` and `<=`. With prereleases, `1.0.0 - 2` starts at the first prerelease of 1.0.0. */
export const hyphens = () => {
  for (const from of fewPartials) {
    for (const to of fewPartials) {
      const range = SemVerRange.parseUnsafe(`${write(from)} - ${write(to)}`)
      check(Equal.equals(SemVerRange.parseUnsafe(SemVerRange.format(range)), range), "parse reads what format writes")
      for (const version of fewVersions) {
        const isRelease = version.prerelease.length === 0
        const isNamed = names(version, from) || names(version, to)
        const isBelow = satisfies(version, "<=", to, false)
        check(
          SemVerRange.matches(range, version)
            === (satisfies(version, ">=", from, false) && isBelow && (isRelease || isNamed)),
          "a hyphen range includes both ends"
        )
        const isAbove = satisfies(version, ">=", from, true)
          || (from.components.length === 3 && from.prerelease === "" && agrees(version, from, 3))
        check(
          SemVerRange.matches(range, version, { includePrerelease: true }) === (isAbove && isBelow),
          "a hyphen range includes both ends, and the prereleases of its first version"
        )
      }
    }
  }
}

/** The best match is the first of the matches that no other precedes or follows. */
export const selects = () => {
  const candidates = ["1.0.0", "1.0.0+b", "1.1.0", "1.0.0-a", "1.1.0+b"].map(SemVer.parseUnsafe)
  for (const text of ["*", "<1.1", ">1.0.0-0", "2", ">=1.0.1"]) {
    const range = SemVerRange.parseUnsafe(text)
    for (const first of candidates) {
      for (const second of candidates) {
        for (const third of candidates) {
          const matching = [first, second, third].filter((version) => SemVerRange.matches(range, version))
          const greatest = matching.find((version) => matching.every((other) => compareVersions(version, other) >= 0))
          const smallest = matching.find((version) => matching.every((other) => compareVersions(version, other) <= 0))
          const max = SemVerRange.maxSatisfying(range, [first, second, third])
          const min = SemVerRange.minSatisfying(range, [first, second, third])
          check(Option.getOrUndefined(max) === greatest, "the first with the highest precedence")
          check(Option.getOrUndefined(min) === smallest, "the first with the lowest precedence")
        }
      }
    }
  }
}

export const rejects = () => {
  for (
    const text of [
      "v1",
      "01",
      "1.02",
      "1 ||",
      "|| 1",
      "1.x.2",
      "1.x-a",
      "1.2-a",
      "1.2.3+b",
      ">",
      "1.2.3.4",
      "1 -",
      "- 1"
    ]
  ) {
    check(Result.isFailure(SemVerRange.parse(text)), `${text} isn't a range`)
  }
  for (const text of ["", "  ", "x", "X", "*.*", "x.X.*"]) {
    check(Equal.equals(SemVerRange.parseUnsafe(text), SemVerRange.any), "every spelling of any")
  }
}
