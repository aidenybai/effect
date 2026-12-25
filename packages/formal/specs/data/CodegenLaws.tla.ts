// @mutant Codegen.ts :: for (const dependency of declaration.dependencies) visit(dependency) => for (const dependency of declaration.dependencies) if (!visiting.has(dependency)) visit(dependency)
// @mutant Codegen.ts :: const taken = new Set([...this.#reserved, ...root.taken, ...root.nested]) => const taken = new Set([...this.#reserved, ...root.taken])
// @mutant Codegen.ts :: used.runtime ||= !input.typeOnly => used.runtime = !input.typeOnly
// @mutant Codegen.ts :: line.trimEnd().replaceAll("*/", "*\\/") => line.trimEnd()
// @mutant internal/codegen.ts :: if (Object.is(value, -0)) return "-0" => if (Object.is(value, -0)) return "0"
import * as Codegen from "effect/Codegen"
import { check } from "../../src/World.ts"

const throws = (f: () => unknown): string => {
  try {
    f()
  } catch (error) {
    return (error as Error).message
  }
  return ""
}
const { code } = Codegen

/** `needs` has the declarations that each one needs. */
const declares = (needs: ReadonlyArray<ReadonlyArray<number>>) => () => {
  const module = new Codegen.Module()
  const bindings = ["a", "b", "c"].map((name) => module.declare(name))
  bindings.forEach((binding, i) => module.define(binding, [code`const ${binding}`], needs[i].map((j) => bindings[j])))
  // What can be declared by going on with those whose needs are declared
  let ready: ReadonlyArray<number> = []
  for (let i = 0; i < 3; i++) ready = [0, 1, 2].filter((j) => needs[j].every((need) => ready.includes(need)))
  let order: ReadonlyArray<number> = []
  const message = throws(() => {
    order = module.finalize().declarations.map(({ binding }) => bindings.indexOf(binding as Codegen.DeclarationBinding))
  })
  check(message.startsWith("Cyclic initialization dependency") === (ready.length < 3), "a circle is an error")
  if (ready.length < 3) return
  check(order.length === 3 && new Set(order).size === 3, "each one is declared once")
  for (const i of [0, 1, 2]) {
    check(needs[i].every((need) => order.indexOf(need) < order.indexOf(i)), "after what it needs")
  }
}

const tools = { module: "tools", imported: "*", kind: "Namespace", local: "x", attributes: "" } as const

const imports = () => {
  for (const place of ["root", "scope", "nowhere"]) {
    const module = new Codegen.Module()
    const binding = module.addImport({ ...tools, typeOnly: false })
    if (place === "root") module.declare("x", { exact: true })
    if (place === "scope") module.declare("x", { exact: true, scope: module.scope() })
    const name = place === "nowhere" ? "x" : "x1"
    check(module.finalize([binding]).roots[0] === name, "an import doesn't hide a name of a scope")
    check(
      module.finalize([binding]).imports[0] === `import * as ${name} from "tools"`,
      "and is imported under its name"
    )
    check(module.finalize().imports.length === 0, "an import that isn't used isn't printed")
  }
  for (const [first, second] of [[true, true], [true, false], [false, true], [false, false]]) {
    const module = new Codegen.Module()
    const one = Codegen.importNamed("m", "x", { typeOnly: first })
    const two = Codegen.importNamed("m", "x", { typeOnly: second })
    const output = module.finalize([one, two])
    check(output.roots.join() === "x,x", "one name for the same import")
    check(
      output.imports.join() === `import ${first && second ? "type " : ""}{ x } from "m"`,
      "a type import only if every use is of a type"
    )
  }
  const module = new Codegen.Module()
  const provided = module.provideImport({ ...tools, typeOnly: false })
  check(module.finalize([provided]).imports.length === 0, "a provided import isn't printed")
  check(module.finalize([Codegen.importNamespace("tools", "y")]).roots[0] === "x", "and is used by others")
  check(throws(() => module.declare("x", { exact: true })) !== "", "its name is in use")
  check(throws(() => module.provideImport({ ...tools, module: "b", typeOnly: false })) !== "", "for another import too")
  const body = new Codegen.Module().addSideEffect("b").addSideEffect("a").addSideEffect("b").add("body")
  check(body.print() === `import "b"\nimport "a"\n\nbody\n`, "side effects keep their order, once each")
  check(
    new Codegen.Module().add(Codegen.importDefault("d", "e")).print() === `import e from "d"\n\ne\n`,
    "a default import"
  )
}

const errors = () => {
  const module = new Codegen.Module(["Client"])
  const a = module.declare("a")
  check(throws(() => module.finalize([a])) === "", "a name can be used without a definition")
  module.define(module.declare("b"), ["b"], [a])
  check(throws(() => module.finalize()) === "Missing definition: a", "but not needed without one")
  module.define(a, ["a"])
  check(throws(() => module.define(a, ["a"])) === "Duplicate definition: a", "one definition for a name")
  const other = new Codegen.Module()
  check(throws(() => other.define(a, ["a"])) !== "", "a module defines its own names")
  check(throws(() => other.finalize([a])) !== "", "and prints its own")
  check(throws(() => other.declare("a", { scope: module.scope() })) !== "", "and has its own scopes")
  for (const name of ["Client", "class", "globalThis", "a-b", "", "1"]) {
    check(throws(() => module.declare(name, { exact: true })) !== "", "a name has to be a free identifier")
  }
  const names = ["Client", "class", "a-b", "", "1", "a"].map((name) => module.declare(name).name)
  check(names.join() === "Client1,class1,a_b,_,_1,a1", "or becomes one")
}

const values = [0, -0, 1.5, NaN, Infinity, -Infinity, BigInt(-3), true, false, null, undefined, "", `a"\n\\`]
const literals = (value: typeof values[number]) => () => {
  const read = new Function(`return ${Codegen.literal(value)}`)()
  check(Object.is(read, value), `literal is read back as ${String(value)}`)
}

const keys = ["a", "a b", "1", "", "__proto__", "constructor", "class", `"`]
const propertyKeys = (key: string) => () => {
  const read = new Function(`return { ${Codegen.propertyKey(key)}: 1 }`)()
  check(Object.keys(read).join() === key && read[key] === 1, "propertyKey is an own key")
}

const comments: ReadonlyArray<string | ReadonlyArray<string>> = [
  "*/",
  "a",
  "a */ b\nc",
  ["a", "", "*/"],
  "**/",
  "\r\n*/\r"
]
const docComments = (text: typeof comments[number]) => () => {
  const comment = Codegen.docComment(text)
  check(comment.indexOf("*/") === comment.lastIndexOf("*/"), "a doc comment ends once")
  check(new Function(`${comment}return 1`)() === 1, "a doc comment ends where it should")
}

const texts = () => {
  check(["", " \n ", []].every((text) => Codegen.docComment(text) === ""), "no comment without a text")
  const render = (fragment: Codegen.Fragment) => new Codegen.Module().finalize([fragment]).roots[0]
  check(render(code`${[1, null, undefined, false, ["a"], 0]}|`) === "1a0|", "holes leave out what is nothing")
  check(render(Codegen.join(["a", null, code`b`], ", ")) === "a, , b", "join")
  check(render(Codegen.indent("a\n\nb\nc")) === "a\n\n  b\n  c", "indent leaves empty lines alone")
  let calls = 0
  const counted = Codegen.deferred(() => `${++calls}`)
  check(render(code`${counted}${counted}`) === "11" && calls === 1, "a fragment is rendered once")
  check(throws(() => `${code`a`}`) !== "", "a fragment isn't a text")
}

/** The sets of the other two declarations */
const others = (self: number) => {
  const [first, second] = [0, 1, 2].filter((other) => other !== self)
  return [[], [first], [second], [first, second]]
}
const cases: ReadonlyArray<() => void> = [
  imports,
  errors,
  texts,
  ...values.map(literals),
  ...keys.map(propertyKeys),
  ...comments.map(docComments),
  declares([[0], [], []]),
  ...others(0).flatMap((a) => others(1).flatMap((b) => others(2).map((c) => declares([a, b, c]))))
]
let step = 0

/** Checks the next case. */
export const next = () => {
  if (step >= cases.length) return
  cases[step]()
  step++
}
