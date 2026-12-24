// The docs of `Formatter.formatJson` say that circular references are left out "rather than throwing". A circle through
// an object with `toJSON` isn't found, because `toJSON` gives a new object each time: the call runs out of stack.
// A `MutableRef` that contains itself is such a circle, and gives a text of many megabytes or the same error.
import * as Formatter from "effect/Formatter"

const parent: { children: Array<unknown> } = { children: [] }
class Child {
  toJSON() {
    return { parent: { child: this } }
  }
}
parent.children.push(new Child())

try {
  console.log(Formatter.formatJson(parent))
} catch (error) {
  console.log(`formatJson throws: ${error}`)
  process.exitCode = 1
}
