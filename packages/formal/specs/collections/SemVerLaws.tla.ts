// @mutant SemVer.ts :: if (typeof b === "number") return 1 => if (typeof b === "number") return -1
// @mutant SemVer.ts :: self.patch === 0 && self.prerelease.length > 0 ? self.minor : increment(self.minor, "minor"), => self.prerelease.length > 0 ? self.minor : increment(self.minor, "minor"),
// @mutant SemVer.ts :: const numericPattern = /^(?:0|[1-9]\d*)$/ => const numericPattern = /^(?:0|\d*)$/
import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as Option from "effect/Option"
import * as Result from "effect/Result"
import * as SemVer from "effect/SemVer"
import { check } from "../../src/World.ts"
import { compareVersions, coreOf, cores } from "./semVerSupport.ts"

const versions = (numbers: ReadonlyArray<number>, suffixes: ReadonlyArray<string>) => {
  const found: Array<SemVer.SemVer> = []
  for (const core of cores(numbers)) {
    for (const suffix of suffixes) found.push(SemVer.parseUnsafe(core.join(".") + suffix))
  }
  return found
}

const suffixes = ["", "-0", "-2", "-10", "-0.a", "-A", "-a", "-a-", "-a.0", "-a.b", "-ab", "-1a"]

/** The order is the one that SemVer.tla proves total, and the comparisons follow it. */
export const orders = () => {
  const all = versions([0, 1], suffixes)
  for (const self of all) {
    for (const that of all) {
      const expected = Math.sign(compareVersions(self, that))
      check(SemVer.Order(self, that) === expected, "the order is precedence")
      check((expected === 0) === (self === that), "only a version itself has its precedence")
    }
  }
}

export const compares = () => {
  const all = versions([0, 1], ["", "-a", "+b"]).slice(0, 12)
  for (const self of all) {
    for (const that of all) {
      const order = compareVersions(self, that)
      check(SemVer.isLessThan(self, that) === order < 0, "less than")
      check(SemVer.isLessThanOrEqualTo(self, that) === order <= 0, "less than or equal")
      check(SemVer.isGreaterThan(self, that) === order > 0, "greater than")
      check(SemVer.isGreaterThanOrEqualTo(self, that) === order >= 0, "greater than or equal")
      check(SemVer.min(self, that) === (order <= 0 ? self : that), "the first on ties")
      check(SemVer.max(self, that) === (order >= 0 ? self : that), "the first on ties")
      check(SemVer.equals(self, that) === (self === that), "build metadata takes part in equality")
      check(Equal.equals(self, that) === (self === that), "versions are structurally equal")
      for (const maximum of all) {
        if (compareVersions(that, maximum) > 0) continue
        const isBetween = order >= 0 && compareVersions(self, maximum) <= 0
        check(SemVer.between(self, { minimum: that, maximum }) === isBetween, "between is inclusive")
        const clamped = SemVer.clamp(self, { minimum: that, maximum })
        check(compareVersions(clamped, order < 0 ? that : isBetween ? self : maximum) === 0, "clamp")
      }
    }
  }
}

/** The grammar of semver.org. */
const grammar =
  /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-((?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*)(?:\.(?:0|[1-9]\d*|\d*[a-zA-Z-][0-9a-zA-Z-]*))*))?(?:\+([0-9a-zA-Z-]+(?:\.[0-9a-zA-Z-]+)*))?$/

const words = (letters: ReadonlyArray<string>, length: number) => {
  const found = [""]
  let first = 0
  for (let size = 0; size < length; size++) {
    const end = found.length
    for (; first < end; first++) for (const letter of letters) found.push(found[first] + letter)
  }
  return found
}

export const parses = () => {
  const inputs = [
    ...words(["0", "1", "."], 6),
    ...words(["-", "+", ".", "0", "1", "a"], 4).map((suffix) => `1.0.2${suffix}`),
    ...words(["-", "+", ".", "0", "_", " "], 3).map((suffix) => `1.0.2${suffix}`),
    "v1.0.2",
    "1.0.2\n",
    `1.0.${Number.MAX_SAFE_INTEGER}`
  ]
  for (const input of inputs) {
    const parsed = SemVer.parse(input)
    check(Result.isSuccess(parsed) === grammar.test(input), `the grammar decides about ${JSON.stringify(input)}`)
    if (Result.isFailure(parsed)) continue
    const version = parsed.success
    check(SemVer.format(version) === input, "format gives the input back")
    const again = SemVer.make({ ...version })
    check(Equal.equals(again, version) && Hash.hash(again) === Hash.hash(version), "make takes the parts of a version")
  }
  check(Result.isFailure(SemVer.parse(`1.0.${Number.MAX_SAFE_INTEGER + 1}`)), "larger numbers are rejected")
}

const least = (candidates: ReadonlyArray<SemVer.SemVer>, self: SemVer.SemVer) => {
  let found: SemVer.SemVer | undefined
  for (const candidate of candidates) {
    if (compareVersions(candidate, self) <= 0) continue
    if (found === undefined || compareVersions(candidate, found) < 0) found = candidate
  }
  return found!
}

/** A bump to a release gives the least release of its kind that comes later. */
export const bumps = () => {
  const releases = versions([0, 1, 2, 3], [""])
  const kinds = {
    major: releases.filter((version) => version.minor === 0 && version.patch === 0),
    minor: releases.filter((version) => version.patch === 0),
    patch: releases
  }
  for (const self of versions([0, 1, 2], ["", "+b", "-0", "-a", "-a.1.b", "-b.0+b"])) {
    for (const kind of ["major", "minor", "patch"] as const) {
      const next = SemVer.bump(self, kind)
      check(Equal.equals(next, least(kinds[kind], self)), `the next ${kind} release`)
      const [major, minor, patch] = coreOf(self)
      const core = {
        major: [major + 1, 0, 0],
        minor: [major, minor + 1, 0],
        patch: [major, minor, patch + 1]
      }[kind]
      check(SemVer.format(SemVer.bump(self, `pre${kind}`)) === `${core.join(".")}-0`, `the next pre${kind}`)
      check(SemVer.format(SemVer.bump(self, `pre${kind}`, "a")) === `${core.join(".")}-a.0`, `pre${kind} with a name`)
      if (self.prerelease.length > 0) continue
      check(Equal.equals(SemVer.difference(self, next), Option.some(kind)), "difference names the bump")
      const difference = SemVer.difference(self, SemVer.bump(self, `pre${kind}`))
      check(Equal.equals(difference, Option.some(`pre${kind}`)), "difference names the bump to a prerelease")
    }
    const next = SemVer.bump(self, "prerelease")
    check(compareVersions(next, self) > 0, "the next prerelease comes later")
    check(next.prerelease.length > 0 && next.build.length === 0, "and it's a prerelease")
    if (self.prerelease.length > 0) {
      check(Equal.equals(SemVer.difference(self, next), Option.some("prerelease")), "difference names the bump")
    }
    const named = SemVer.bump(self, "prerelease", "a")
    check(named.prerelease[0] === "a", "the name comes first")
    check(
      (compareVersions(named, self) > 0) === (self.prerelease[0] !== "b"),
      "a later prerelease, unless a sorts lower"
    )
  }
}

export const differs = () => {
  const all = versions([0, 1], ["", "-0", "-a", "+b"])
  for (const self of all) {
    for (const that of all) {
      const difference = SemVer.difference(self, that)
      check(Equal.equals(difference, SemVer.difference(that, self)), "in either order")
      const order = compareVersions(self, that)
      check(Option.isNone(difference) === (order === 0), "none for the same precedence")
      if (Option.isNone(difference)) continue
      const high = order < 0 ? that : self
      check(difference.value.startsWith("pre") === high.prerelease.length > 0, "pre for a move to a prerelease")
    }
  }
}
