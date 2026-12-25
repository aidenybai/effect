# Formal checks of Effect

This private package proves properties of Effect in TLA+ and checks the real source of `effect` against them, with [tla-ts](https://github.com/aidenybai/tla-ts). [COVERAGE.md](COVERAGE.md) lists what each module has, the bugs found, and the gaps in tla-ts.

```sh
eval "$(packages/formal/scripts/setup.sh)"
pnpm --filter @effect/formal formal
```

`setup.sh` downloads the TLA+ Proof System for x86-64 Linux, and the Java TLC. The runner needs Node 26.15.1: with another version, tla-ts can't run some checks that use `Buffer`, and prepares its JavaScript semantics on every run.

## The three kinds of check

A module `Queue` can have these files in the folder of its area under [specs](specs):

| File              | What it is                                                               | Covers                       |
| ----------------- | ------------------------------------------------------------------------ | ---------------------------- |
| `Queue.tla`       | What the module does, as a TLA+ spec                                     |                              |
| `QueueProofs.tla` | Proofs that the spec keeps its invariants                                | Every value of the constants |
| `Queue.cfg`       | A finite instance of the spec. `Queue.big.cfg` is a second one           | Every state of that instance |
| `Queue.tla.ts`    | The real source of `effect/Queue`, run on every schedule of a few fibers | Every state of that program  |

`@refines ./Queue.tla` in `Queue.tla.ts` joins them. It checks that each step of the real source is a step of the spec, so the invariants that are proved for the spec hold for the source, within the bounds of `Queue.tla.ts`.

A module without state, such as `Option`, has laws in place of actions. They run the real source on every argument up to the bounds of [tla-ts](https://tla-ts.com/docs/types-and-bounds), and a TLA+ module proves them without bounds.

## Fibers

[`World`](src/World.ts) gives fibers a scheduler and a clock that do nothing on their own. The model decides what runs next:

- `world.fork(effect)` starts a fiber.
- `world.runTask(index)` runs any task that is waiting. An action with `index: 0 | 1 | 2` explores every order.
- `world.runBatch()` runs all of them in the order of the default scheduler.
- `world.runTimer()` moves the clock to the next timer.

An order that only `runTask` reaches needs a custom scheduler, which the type `Scheduler` allows. A bug found that way isn't one of the default scheduler until a repro with plain `node` shows it.

## Commands

```sh
node src/run.ts                     # prove, model and code
node src/run.ts code Queue          # one mode, and files whose path has "Queue"
node src/run.ts prove --cold        # ignore the proofs of earlier runs
node src/run.ts code --part=2/3     # the second third of the checks, for CI
node src/run.ts mutants             # break the source and expect a failure
node src/run.ts reference           # compare with the OCaml tlapm and the Java TLC
node src/coverage.ts                # write COVERAGE.md
```

`FORMAL_JOBS` sets how many run at once. Lines at the top of a `*.tla.ts` set the rest:

| Line                                             | Meaning                                                                         |
| ------------------------------------------------ | ------------------------------------------------------------------------------- |
| `// @mutant Queue.ts :: <text> => <replacement>` | A bug that the check must notice. `<text>` occurs once in `effect/src/Queue.ts` |
| `// @heap 10000`                                 | Megabytes of heap. A module that imports `Schema` needs about this much         |
| `// @timeout 1800`                               | Seconds. The default is 900                                                     |
| `// @flags -checkDeadlock`                       | More options of `tla`                                                           |

## Rules

- State what the module promises, from its docs, types and tests. Don't state what the code happens to do.
- Never weaken a property, narrow a type or add a constraint to make a run pass. A property that fails is a bug in Effect, in the spec or in tla-ts. Find out which.
- Every `*.tla.ts` has a mutant, so a check that can't fail doesn't count.
- A proof has no `OMITTED`, no `PROOF OMITTED` and no `ASSUME` or `AXIOM` beyond the types of the constants.
- A proof counts when `reference` passes too. `tla tlapm` accepts a false temporal theorem, see [concurrency-ptl-unsound](repros/gaps/concurrency-ptl-unsound/PtlUnsound.tla).
- Add `@fair` only to what the runtime guarantees: that a scheduled task runs and that a timer fires.
- A bug counts when a file in `repros/bugs` shows it with plain `node` and the default scheduler. It exits with 1 while the bug is there.
- Surprising behaviour that no doc, type or test rules out isn't a bug. Its repro goes to `repros/undecided`.
- A gap counts when a file in `repros/gaps` shows it. The first line says the command, what it prints and what it should print.
- `notes.json` in each area says in one line what is shown for a module, and what isn't.

## What to know about tla-ts

- Import modules by path, such as `effect/Queue`. The barrel `effect` is too large to check.
- Export only actions, invariants and laws. A file fails when tla-ts can't call one of its exports.
- A law with parameters throws, through `check` of `World.ts`. tla-ts ignores the boolean that it returns. Seven numbers for each of four parameters take seconds.
- An uninitialised `let` starts at every value of its type, and costs about 0.4 s for each. Choose the value in an action instead.
- An invariant can't change state, and some reads do, such as one that forces a cache or allocates a fiber. Read fields directly, or keep a copy in the action.
- A real program checks about 100 states a second. Two or three fibers and one interrupt reach most interleavings.
- `TLAPS` isn't on TLC's path, so proofs are in a module of their own.
