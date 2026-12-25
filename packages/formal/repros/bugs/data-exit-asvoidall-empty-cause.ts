// The docs of `Exit.asVoidAll` say: "If any exit is a failure, this returns a single failure".
// A failure with an empty cause counts as a success.
// So closing a scope with one failing finalizer fails, but with a second one that succeeds it doesn't.
import * as Cause from "effect/Cause"
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Scope from "effect/Scope"

const failure = Exit.failCause(Cause.empty)
const closeScope = (...finalizers: ReadonlyArray<Effect.Effect<unknown>>) =>
  Effect.runSyncExit(Effect.gen(function*() {
    const scope = yield* Scope.make()
    for (const finalizer of finalizers) yield* Scope.addFinalizer(scope, finalizer)
    yield* Scope.close(scope, Exit.void)
  }))

const asVoidAll = Exit.asVoidAll([Exit.succeed(1), failure])
console.log({
  "the exit": failure._tag,
  asVoid: Exit.asVoid(failure)._tag,
  asVoidAll: asVoidAll._tag,
  "scope with this finalizer": closeScope(failure)._tag,
  "scope with this one and another": closeScope(failure, Effect.void)._tag
}, "all of them must be a Failure")
if (asVoidAll._tag !== "Failure") process.exitCode = 1
