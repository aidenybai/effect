/** Generations of a resource whose acquisition and release each take one step. */
import * as Effect from "effect/Effect"
import * as Exit from "effect/Exit"
import type * as Fiber from "effect/Fiber"
import * as Scope from "effect/Scope"
import { World } from "../../src/World.ts"

export class Generations {
  readonly world = new World()
  readonly owner = Scope.makeUnsafe()
  /** The first generation is acquired at once. */
  next = 1
  isOpen = true
  closing: Fiber.Fiber<void> | undefined = undefined
  live: Array<number> = []
  released: Array<number> = []
  failed: Array<number> = []
  /** What a failing acquisition had acquired before it failed. */
  leftovers = 0

  readonly acquire = Effect.acquireRelease(
    Effect.suspend(() => {
      const id = this.next++
      if (id === 1) {
        this.live = [id]
        return Effect.succeed(id)
      }
      return Effect.andThen(
        Effect.yieldNow,
        Effect.sync(() => {
          this.live = [...this.live, id]
          return id
        })
      )
    }),
    (id) =>
      Effect.andThen(
        Effect.yieldNow,
        Effect.sync(() => {
          this.live = this.live.filter((other) => other !== id)
          this.released = [...this.released, id]
        })
      )
  )

  readonly failingAcquire = Effect.suspend(() => {
    const id = this.next++
    return Effect.andThen(
      Effect.acquireRelease(
        Effect.sync(() => {
          this.leftovers++
        }),
        () =>
          Effect.sync(() => {
            this.leftovers--
          })
      ),
      Effect.andThen(
        Effect.yieldNow,
        Effect.suspend(() => {
          this.failed = [...this.failed, id]
          return Effect.fail("failed")
        })
      )
    )
  })

  /** The newest generation until it takes the place of `current`, fails or is released. */
  incoming(current: number): number {
    const id = this.next - 1
    return id === current || this.failed.includes(id) || this.released.includes(id) ? 0 : id
  }

  /** Makes the ref, which takes no time. */
  make<A>(effect: Effect.Effect<A, never, Scope.Scope>): A {
    const exit = this.world.fork(Scope.provide(effect, this.owner)).pollUnsafe()
    if (exit === undefined || Exit.isFailure(exit)) throw new Error("no ref")
    return exit.value
  }

  close(): void {
    this.isOpen = false
    this.closing = this.world.fork(Scope.close(this.owner, Exit.void))
  }

  get isClosed(): boolean {
    return this.closing !== undefined && this.closing.pollUnsafe() !== undefined
  }

  get releasesOnce(): boolean {
    return new Set(this.released).size === this.released.length
  }
}
