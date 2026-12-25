import * as Effect from "effect/Effect"
import type * as Scope from "effect/Scope"

type Phase = "new" | "open" | "released"

/**
 * Numbers the resources that a model acquires, and records which of them are
 * open and who uses them. A resource that is released twice, or used while it
 * isn't open, breaks the refinement of the specs that `phase` and `users` feed.
 */
export class Tracker {
  phase: Array<Phase>
  users: Array<Array<number>>
  releases = 0
  acquired = 0
  openedAt: Array<number> = []
  private readonly now: () => number

  constructor(size: number, now: () => number = () => 0) {
    this.now = now
    this.phase = Array.from({ length: size }, () => "new")
    this.users = Array.from({ length: size }, () => [])
  }

  private set(id: number, phase: Phase): void {
    this.phase = this.phase.map((other, index) => index === id ? phase : other)
  }

  /** Acquires the next resource. `delay` runs before the acquisition ends. */
  acquire(delay: Effect.Effect<void> = Effect.void): Effect.Effect<number, never, Scope.Scope> {
    return Effect.acquireRelease(
      Effect.andThen(
        delay,
        Effect.sync(() => {
          const id = this.acquired++
          this.openedAt = [...this.openedAt, this.now()]
          this.set(id, "open")
          return id
        })
      ),
      (id) =>
        Effect.sync(() => {
          this.releases++
          this.set(id, "released")
        })
    )
  }

  /** Acquires the next resource and then fails with its number. */
  acquireAndFail(delay?: Effect.Effect<void>): Effect.Effect<never, number, Scope.Scope> {
    return Effect.flatMap(this.acquire(delay), Effect.fail)
  }

  enter(id: number, user: number): void {
    this.users = this.users.map((users, index) => index === id ? [...users, user] : users)
  }

  leave(id: number, user: number): void {
    this.users = this.users.map((users, index) => index === id ? users.filter((other) => other !== user) : users)
  }

  /** Uses a resource for as long as `body` runs. */
  use(id: number, user: number, body: Effect.Effect<void>): Effect.Effect<void> {
    return Effect.acquireUseRelease(
      Effect.sync(() => this.enter(id, user)),
      () => body,
      () => Effect.sync(() => this.leave(id, user))
    )
  }

  get open(): number {
    return this.phase.filter((phase) => phase === "open").length
  }

  get releasedOnce(): boolean {
    return this.releases === this.phase.filter((phase) => phase === "released").length
  }
}
