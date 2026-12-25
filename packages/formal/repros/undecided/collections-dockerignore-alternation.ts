// The docs of `IgnoreFile.dockerignore` say that a pattern "Docker reads as Go regular expression syntax rather than
// glob syntax" fails with a `ParseError`. `|` and `{2}` are such syntax in a pattern with a wildcard: Docker builds the
// expression without escaping them (moby/patternmatcher v0.6.1, the version that the tests of IgnoreFile pin). There,
// `*.txt|*.log` ignores `a.txt` and `b.log`, and `a{2}?` ignores `aab`. Effect reads both literally and reports nothing,
// so files that Docker ignores are kept.
// Undecided: `shouldEscape` of patternmatcher means to escape both, but `1 << (b / 8)` overflows a byte for them. Effect
// does what Docker intended, and the docs don't list these characters among those that fail.
import * as IgnoreFile from "effect/IgnoreFile"
import * as PathFilter from "effect/PathFilter"
import * as Result from "effect/Result"

const ignoredByDocker = [["*.txt|*.log", "a.txt"], ["*.txt|*.log", "b.log"], ["a{2}?", "aab"]]
for (const [pattern, path] of ignoredByDocker) {
  const parsed = IgnoreFile.dockerignore(pattern)
  const outcome = Result.isFailure(parsed)
    ? "ParseError"
    : PathFilter.excludes(parsed.success, path)
    ? "ignored"
    : "kept"
  console.log(`${pattern}  ${path}: Docker ignores it, Effect: ${outcome}`)
  if (outcome === "kept") process.exitCode = 1
}
if (process.exitCode === 1) {
  console.log("UNDECIDED: a pattern that Docker reads as a regular expression is read literally")
}
