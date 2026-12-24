// `RcRef.invalidate` "invalidates the currently cached resource, if one has been acquired", and "after invalidation,
// the next `get` acquires a fresh resource". While the resource is still being acquired, `invalidate` does nothing, so
// the next `get` shares the acquisition that started before it. The first sentence allows that, the second doesn't.
// `LayerRef.invalidate` is built on it and does the same.
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import * as RcRef from "effect/RcRef"

const program = Effect.gen(function*() {
  let acquired = 0
  const ref = yield* RcRef.make({
    acquire: Effect.suspend(() => {
      const id = ++acquired
      return Effect.as(Effect.sleep(10), id)
    })
  })
  const first = yield* Effect.forkChild(RcRef.get(ref), { startImmediately: true })
  yield* RcRef.invalidate(ref)
  const next = yield* RcRef.get(ref)
  return { first: yield* Fiber.join(first), next }
})

const result = await Effect.runPromise(Effect.scoped(program))
console.log(result)
if (result.next === result.first) {
  console.log("UNDECIDED: the first `get` after `invalidate` returns a resource whose acquisition started before it")
  process.exitCode = 1
}
