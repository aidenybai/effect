// @mutant Effectable.ts :: Object.defineProperties(Mixed.prototype, Object.getOwnPropertyDescriptors(proto)) => void 0
import * as Effect from "effect/Effect"
import * as Effectable from "effect/Effectable"
import * as Exit from "effect/Exit"
import { check } from "../../src/World.ts"

/** Each law runs once: every run takes new fiber ids, so repeated runs would never close the state space. */
let isDone = false

class Lookup extends Effectable.Class<number, string> {
  readonly value: number
  constructor(value: number) {
    super()
    this.value = value
  }
  asEffect() {
    return this.value === 0 ? Effect.fail("zero") : Effect.succeed(this.value)
  }
}

class Box {
  readonly value: number
  constructor(value: number) {
    this.value = value
  }
  double() {
    return this.value * 2
  }
}

class MixedBox extends Effectable.Mixin(Box) {
  asEffect(): Effect.Effect<number, string> {
    return this.value === 0 ? Effect.fail("zero") : Effect.succeed(this.value)
  }
}

const prototype = Effectable.Prototype<Effect.Effect<number, string> & { readonly value: number }>({
  label: "Lookup",
  evaluate() {
    return this.value === 0 ? Effect.fail("zero") : Effect.succeed(this.value)
  }
})

const make = (kind: "class" | "mixin" | "prototype", value: number): Effect.Effect<number, string> =>
  kind === "class"
    ? new Lookup(value)
    : kind === "mixin"
    ? new MixedBox(value)
    : Object.assign(Object.create(prototype), { value })

const show = (exit: Exit.Exit<unknown, unknown>) =>
  Exit.isSuccess(exit)
    ? `success ${exit.value}`
    : `failure ${exit.cause.reasons.map((r) => r._tag === "Fail" && r.error)}`

/** An effectable value runs as the effect that it stands for, on its own and inside other effects. */
export const runsAsEffect = (kind: "class" | "mixin" | "prototype", value: 0 | 1 | 2) => {
  if (isDone) return
  isDone = true
  const self = make(kind, value)
  const effect = value === 0 ? Effect.fail("zero") : Effect.succeed(value)
  check(Effect.isEffect(self), "it is an effect")
  check(show(Effect.runSyncExit(self)) === show(Effect.runSyncExit(effect)), "it has the exit of the effect")
  const add = Effect.map((n: number) => n + 1)
  check(show(Effect.runSyncExit(add(self))) === show(Effect.runSyncExit(add(effect))), "it maps like the effect")
  const generated = Effect.gen(function*() {
    return (yield* self) + (yield* self)
  })
  check(show(Effect.runSyncExit(generated)) === (value === 0 ? "failure zero" : `success ${2 * value}`), "it yields")
}

/** A mixin keeps the class that it extends. */
export const mixinKeepsClass = (value: 0 | 1 | 2) => {
  if (isDone) return
  isDone = true
  const box = new MixedBox(value)
  check(box instanceof Box && box.double() === value * 2, "the methods of the class remain")
}
