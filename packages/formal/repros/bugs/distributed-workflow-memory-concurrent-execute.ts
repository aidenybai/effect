// `WorkflowEngine.execute` of an execution id that is already executing must join that execution: the idempotency
// key of a workflow promises one run for all callers. In `WorkflowEngine.layerMemory` the second caller dies with
// "Cannot read properties of undefined (reading '_exit')" when the first one yields while it starts the run. The
// engine puts the execution in its map before it installs `state.fiber` (its own comment says "Run setup can yield
// before `state.fiber` is installed"), and `execute` then awaits `state.fiber!`.
//
// The first caller yields there when its operation budget (2048) runs out, so this tries each number of steps
// before the call. Default scheduler.
// Run: node repros/bugs/distributed-workflow-memory-concurrent-execute.ts
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import * as Fiber from "effect/Fiber"
import * as Layer from "effect/Layer"
import * as Schema from "effect/Schema"
import * as Workflow from "effect/workflow/Workflow"
import * as WorkflowEngine from "effect/workflow/WorkflowEngine"

const Answer = Workflow.make("Answer", {
  payload: { id: Schema.String },
  idempotencyKey: (payload) => payload.id,
  success: Schema.Number
})
const layer = Answer.toLayer(() => Effect.succeed(42)).pipe(Layer.provideMerge(WorkflowEngine.layerMemory))

const attempt = (steps: number) =>
  Effect.gen(function*() {
    const engine = yield* WorkflowEngine.WorkflowEngine
    const execute = engine.execute(Answer, { executionId: "one", payload: { id: "one" } })
    const first = yield* Effect.forkChild(Effect.gen(function*() {
      for (let i = 0; i < steps; i++) yield* Effect.sync(() => i)
      return yield* execute
    }))
    const second = yield* Effect.forkChild(execute)
    return [yield* Fiber.await(first), yield* Fiber.await(second)] as const
  }).pipe(Effect.provide(layer))

for (let steps = 0; steps < 2100; steps++) {
  const [first, second] = await Effect.runPromise(attempt(steps))
  if (Exit.isSuccess(first) && Exit.isSuccess(second)) continue
  console.log(`BUG after ${steps} steps`)
  console.log(`  first caller:  ${first}`)
  console.log(`  second caller: ${second}`)
  process.exit(1)
}
console.log("ok: both callers got the result for every number of steps")
