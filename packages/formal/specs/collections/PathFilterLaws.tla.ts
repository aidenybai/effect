// @mutant internal/pathFilter.ts :: rule.inherit && i > inherited && rule.include === excluded(decision) => rule.inherit && i > inherited
// @mutant internal/pathFilter.ts :: if (isExcluded && rule?.barrier) { => if (rule?.barrier && !defaultExcluded) {
// @mutant PathFilter.ts :: for (let i = self.restrictions.length - 1; i >= 0; i--) { => for (let i = 0; i < self.restrictions.length; i++) {
import * as PathFilter from "effect/PathFilter"
import { check } from "../../src/World.ts"
import { decide } from "./filterSupport.ts"
import type { Rule } from "./filterSupport.ts"

type Predicate = (path: string, isDirectory: boolean) => boolean

/** What each pattern means, written out, so that these laws depend on nothing from Glob. */
const patterns: ReadonlyArray<readonly [pattern: string, matches: Predicate]> = [
  ["a", (path) => path === "a"],
  ["*", (path) => !path.includes("/")],
  ["**/b", (path) => path === "b" || path.endsWith("/b")],
  ["a/**", (path) => path === "a" || path.startsWith("a/")],
  ["a/b", (path) => path === "a/b"]
]

const paths: ReadonlyArray<string> = ["a", "b", "a/b", "b/a", "a/b/a", "a/b/b"]

interface Made {
  readonly rule: PathFilter.Rule
  readonly model: Rule
}

const make = (
  isExclude: boolean,
  subtree: Rule["subtree"],
  [pattern, matches]: readonly [string, Predicate],
  scope = "",
  directoryOnly = false
): Made => ({
  rule: isExclude || subtree === "barrier"
    ? PathFilter.exclude(pattern, { subtree, scope, directoryOnly })
    : PathFilter.include(pattern, { subtree, scope, directoryOnly }),
  model: {
    isExclude,
    subtree,
    matches: (path, isDirectory) => {
      const text = path.join("/")
      return (isDirectory || !directoryOnly) && text.startsWith(scope === "" ? "" : `${scope}/`)
        && matches(scope === "" ? text : text.slice(scope.length + 1), isDirectory)
    }
  }
})

const modes = [[true, "barrier"], [true, "inherit"], [true, "self"], [false, "inherit"], [false, "self"]] as const

const agree = (made: ReadonlyArray<Made>, isSelection: boolean, isDirectory: boolean) => {
  const rules = made.map(({ rule }) => rule)
  const models = made.map(({ model }) => model)
  const filter = isSelection ? PathFilter.select(rules) : PathFilter.make(rules)
  for (const path of paths) {
    const winner = decide(models, isSelection, path.split("/"), isDirectory)
    const matched = PathFilter.match(filter, path, { directory: isDirectory })
    const expected = winner === -1 ? "None" : models[winner].isExclude ? "Exclude" : "Include"
    check(matched._tag === expected, "the kind of match")
    check(matched._tag === "None" || matched.rule === rules[winner], "the rule that decides")
    const isExcluded = winner === -1 ? isSelection : models[winner].isExclude
    check(PathFilter.excludes(filter, path, { directory: isDirectory }) === isExcluded, "excludes")
  }
}

/** All pairs of patterns with all pairs of modes. */
export const pairs = () => {
  for (const [isExclude, subtree] of modes) {
    for (const [isLastExclude, lastSubtree] of modes) {
      for (const first of patterns.slice(0, 4)) {
        for (const last of patterns.slice(0, 4)) {
          agree([make(isExclude, subtree, first), make(isLastExclude, lastSubtree, last)], !isExclude, false)
        }
      }
    }
  }
}

/** Out, in again and out again, on one path to `a/b/b`. */
export const triples = () => {
  const [a, , anyB, , ab] = patterns
  for (const [isExclude, subtree] of modes) {
    for (const [isNextExclude, nextSubtree] of modes) {
      for (const [isLastExclude, lastSubtree] of modes) {
        for (const [first, next, last] of [[a, ab, a], [anyB, a, ab]]) {
          const rules = [make(isExclude, subtree, first), make(isNextExclude, nextSubtree, next)]
          agree([...rules, make(isLastExclude, lastSubtree, last)], !isExclude, false)
        }
      }
    }
  }
}

/** A scope holds below a directory, and a rule for directories holds for all that is above a path. */
export const scopes = () => {
  for (const [isExclude, subtree] of modes) {
    for (const [isLastExclude, lastSubtree] of modes) {
      for (const pattern of patterns) {
        for (const isDirectory of [false, true]) {
          const last = make(isLastExclude, lastSubtree, pattern, "a", isDirectory)
          agree([make(isExclude, subtree, patterns[1], "", true), last], isLastExclude, isDirectory)
        }
      }
    }
  }
}

/** A path has to pass a filter and all of its restrictions; the last one that excludes it decides. */
export const restrictions = () => {
  const filters = [
    PathFilter.make([PathFilter.exclude("a"), PathFilter.include("a/b")]),
    PathFilter.make([PathFilter.exclude("**/b", { subtree: "self" })]),
    PathFilter.select(["**/a", "b/**", "!b/b"]),
    PathFilter.fromInput("*/*")
  ]
  for (const self of filters) {
    for (const that of filters) {
      for (const other of filters) {
        const filter = PathFilter.restrict(PathFilter.restrict(self, that), other)
        const nested = PathFilter.restrict(self, PathFilter.restrict(that, other))
        for (const path of paths) {
          const decider = PathFilter.excludes(other, path) ? other : PathFilter.excludes(that, path) ? that : self
          check(PathFilter.excludes(filter, path) === PathFilter.excludes(decider, path), "restrict")
          check(PathFilter.excludes(nested, path) === PathFilter.excludes(filter, path), "restrictions nest")
          const [actual, expected] = [PathFilter.match(filter, path), PathFilter.match(decider, path)]
          check(actual._tag === expected._tag, "the deciding filter")
          check(
            actual._tag === "None" || expected._tag === "None" || actual.rule === expected.rule,
            "the deciding rule"
          )
        }
      }
      if (self.default !== that.default) continue
      const both = PathFilter.concat(self, that)
      const flat = self.default === "include"
        ? PathFilter.make([...self.rules, ...that.rules])
        : PathFilter.select([...self.rules, ...that.rules])
      for (const path of paths) check(PathFilter.excludes(both, path) === PathFilter.excludes(flat, path), "concat")
    }
  }
}
