// The function that `AtomRef.subscribe` returns takes the listener out of a linked list. Calling it again, or
// calling it while listeners are told about a change, uses links that are out of date: a listener that had
// unsubscribed is called again.
// No doc, type or test says what a second call does.

import * as AtomRef from "effect/reactivity/AtomRef"

let heard: Array<string> = []

{
  const ref = AtomRef.make(0)
  const cancelFirst = ref.subscribe((value) => heard.push(`first ${value}`))
  const cancelSecond = ref.subscribe((value) => heard.push(`second ${value}`))
  ref.subscribe((value) => heard.push(`other ${value}`))
  cancelSecond()
  cancelFirst()
  cancelSecond()
  ref.set(1)
  ref.set(2)
}
const isTwiceFine = !heard.some((entry) => entry.startsWith("first"))
console.log("the second cancelled twice, the first once:", heard)

heard = []
{
  const ref = AtomRef.make(0)
  const cancelChild = ref.subscribe((value) => heard.push(`child ${value}`))
  const cancelParent = ref.subscribe((value) => {
    heard.push(`parent ${value}`)
    cancelParent()
    cancelChild()
  })
  ref.set(1)
}
const isNestedFine = !heard.includes("child 1")
console.log("the parent cancels itself and its child:", heard)

process.exit(isTwiceFine && isNestedFine ? 0 : 1)
