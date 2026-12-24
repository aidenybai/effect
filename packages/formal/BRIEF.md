# Brief for area agents (temporary, removed before merge)

Goal: formalize every module in your area of Effect as deeply as you can, with BOTH deductive proofs (`tla tlapm`) and exhaustive checks of the real source. Read `packages/formal/README.md` first, with the `Semaphore` files in `specs/concurrency` as the exemplar. Then read `https://tla-ts.com/docs/separate-models.md`, `temporal-properties.md`, `invariants.md`, `limits.md` and `proving.md` when needed.

## Setup

- `pnpm install`, `eval "$(packages/formal/scripts/setup.sh)"`, and Node 26 first on the PATH (`nvm install 26`; keep the directory of `pnpm` on the PATH too). Check with `cd packages/formal && node src/run.ts prove model code mutants reference Semaphore`.
- If your VM has less memory than a check needs, lower `FORMAL_JOBS`.

## Order of work

1. Read the source, docs and tests of each module. Write down what it promises.
2. Start with the modules with the most state and the most concurrency. Those get all of: `X.tla` + `X.cfg`, `XProofs.tla` (an inductive invariant and the safety theorems that follow; liveness with WF where it works), `X.tla.ts` on the real source with `@refines ./X.tla`, interruption, an `@eventually` or `@leadsTo` progress property, and mutants.
3. Pure modules get laws on the real source (`X.tla.ts`, exported functions with parameters that call `check`) and a TLA+ module that defines the operations and proves the algebraic laws without bounds.
4. Then widen: small modules can share one spec file per family. Every module in your list ends up in `modules` or `blocked` of `specs/<area>/notes.json`. Be honest in `notShown`. Schemas, type-only and re-export modules can be blocked with the reason "no behaviour of its own".

Depth beats count: one real property on the real source is worth more than ten restatements of the code. But do cover the list.

## Bugs

A property that fails is the interesting case. Minimise it, then write `repros/bugs/<area>-<name>.ts`: plain `node`, default scheduler, public API, exit code 1 while the bug is there, a first comment that says what the docs promise and what happens. Check that the docs, the types or a test really promise it, and look in `git log`, tests and docs for a sign that it's intended. No false positives: if you can't settle it, put it in `notShown` as an edge case, not in `bugs`. Don't change `packages/effect/src`. When a verified bug breaks a property, state the property in the main spec with the narrowest precondition that excludes the bug, and name the bug in a comment next to it.

## Gaps in tla-ts

When tla-ts rejects valid code, gives a wrong answer, differs from Java TLC or OCaml tlapm, is far too slow, or crashes, write a minimal `repros/gaps/<area>-<name>.tla.ts` or `.tla` and list it in `notes.json` with the workaround. Confirm wrong answers against plain `node`, Java TLC or `tlapm`. The source of tla-ts is at https://github.com/aidenybai/tla-ts (public) if you need it. Don't fix tla-ts.

## Limits on what you touch

- Only `packages/formal/specs/<area>/**` and `packages/formal/repros/{bugs,gaps}/<area>-*`. If you need a change in `src/World.ts` or `src/run.ts`, make a local helper in your area and say so in your report. A fix to a real defect in the runner is fine, in its own commit.
- Don't commit `COVERAGE.md` or `.results`.
- Keep one check under about 3 minutes and your whole area under about 25 minutes of CPU, so the full suite stays runnable. Split large ones.
- Before each push: `pnpm exec dprint fmt`, `pnpm lint`, `pnpm check`, and your area green in `prove model code mutants reference`.
- Commit often, one commit per module or family, and push to the branch named in your prompt. Do NOT open a pull request, and never touch the `Effect-TS/effect` repository. Don't write to the user.

## Report

End with a message of at most 40 lines: modules covered and blocked, obligations proved, states, the bugs (title, repro path, how sure you are and why it isn't intended), the gaps, and what you would do next.
