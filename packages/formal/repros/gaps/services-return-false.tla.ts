// tla services-return-false.tla.ts finds 2 states and no error. It should find 3 and say that `isIdle` is violated:
// `run` changes the state through the method of an object, and also has a `return false`, so tla-ts takes it for a
// check, whose changes don't count. With a task in the queue from the start it says so, and here it doesn't.
class World {
  tasks: Array<() => void> = []
  runTask(): boolean {
    const task = this.tasks.pop()
    if (task === undefined) return false
    task()
    return true
  }
}

const world = new World()
let isStarted = false
let isDone = false

export const start = () => {
  if (isStarted) return false
  isStarted = true
  world.tasks.push(() => {
    isDone = true
  })
}

export const run = (_index: 0 | 1) => {
  if (!world.runTask()) return false
}

export const isIdle = () => !isDone
