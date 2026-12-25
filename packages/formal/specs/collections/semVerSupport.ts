// @effect-diagnostics apiStabilityLeak:off
import type * as SemVer from "effect/SemVer"

export type Core = readonly [major: number, minor: number, patch: number]

export const cores = (numbers: ReadonlyArray<number>): Array<Core> => {
  const found: Array<Core> = []
  for (const major of numbers) {
    for (const minor of numbers) for (const patch of numbers) found.push([major, minor, patch])
  }
  return found
}

export const coreOf = (version: SemVer.SemVer): Core => [version.major, version.minor, version.patch]

/** The order of lists by their first difference, where a list comes after its prefixes. */
export const compareLists = <A>(
  self: ReadonlyArray<A>,
  that: ReadonlyArray<A>,
  compare: (self: A, that: A) => number
): number => {
  for (let index = 0; index < self.length && index < that.length; index++) {
    const order = compare(self[index], that[index])
    if (order !== 0) return order
  }
  return self.length - that.length
}

export const byValue = (self: number, that: number) => self - that

/** An identifier as in SemVer.tla: 0 and the number, or 1 and the character codes. */
const letters = (identifier: string | number) =>
  typeof identifier === "number"
    ? [0, identifier]
    : [1, ...Array.from(identifier, (letter) => letter.charCodeAt(0))]

/** Precedence as SemVer.tla defines it. */
export const compareVersions = (self: SemVer.SemVer, that: SemVer.SemVer): number => {
  const core = compareLists(coreOf(self), coreOf(that), byValue)
  if (core !== 0) return core
  if (self.prerelease.length === 0) return that.prerelease.length === 0 ? 0 : 1
  if (that.prerelease.length === 0) return -1
  return compareLists(
    self.prerelease.map(letters),
    that.prerelease.map(letters),
    (left, right) => compareLists(left, right, byValue)
  )
}
