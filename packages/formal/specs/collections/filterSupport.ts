export interface Rule {
  readonly isExclude: boolean
  readonly subtree: "barrier" | "inherit" | "self"
  readonly matches: (path: ReadonlyArray<string>, isDirectory: boolean) => boolean
}

/**
 * The index of the rule that decides a path, or -1, as the docs of PathFilter say it: the last rule that matches
 * wins. A barrier ends the search at its directory. A rule that inherits stays in force below a directory, for all
 * paths that no later rule decides, but only if it changed what the rules before it say about the directory.
 */
export const decide = (
  rules: ReadonlyArray<Rule>,
  isExcludedByDefault: boolean,
  path: ReadonlyArray<string>,
  isDirectory: boolean
): number => {
  let inherited = -1
  const isExcluded = (index: number) => index === -1 ? isExcludedByDefault : rules[index].isExclude
  for (let length = 1; length < path.length; length++) {
    const matching = rules.map((rule) => rule.matches(path.slice(0, length), true))
    const winner = Math.max(inherited, matching.lastIndexOf(true))
    if (winner !== -1 && rules[winner].isExclude && rules[winner].subtree === "barrier") return winner
    let current = inherited
    let next = inherited
    for (let index = inherited + 1; index < rules.length; index++) {
      if (!matching[index]) continue
      if (rules[index].subtree === "inherit" && isExcluded(index) !== isExcluded(current)) next = index
      current = index
    }
    inherited = next
  }
  return Math.max(inherited, rules.map((rule) => rule.matches(path, isDirectory)).lastIndexOf(true))
}
