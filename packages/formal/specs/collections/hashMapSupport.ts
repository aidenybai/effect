import * as Equal from "effect/Equal"
import * as Hash from "effect/Hash"
import * as HashMap from "effect/HashMap"
import * as Option from "effect/Option"

/** A key with a hash of our choice, so that keys collide on every level of the trie or on the first ones. */
export class Key {
  readonly id: number
  readonly hash: number
  constructor(id: number, hash: number) {
    this.id = id
    this.hash = hash
  }
  [Hash.symbol](): number {
    return this.hash
  }
  [Equal.symbol](that: unknown): boolean {
    return that instanceof Key && that.id === this.id
  }
}

export type Keyed = HashMap.HashMap<Key, number>

/** Two copies of each key: one to write with, and one to read with. */
export const makeKeys = (hashes: ReadonlyArray<number>) => {
  const written = hashes.map((hash, id) => new Key(id, hash))
  const read = hashes.map((hash, id) => new Key(id, hash))
  // Equal and Hash cache what they compute, so fill their caches before the first state.
  for (const self of [...written, ...read]) {
    for (const that of [...written, ...read]) Equal.equals(self, that)
  }
  return { written, read }
}

/** The value of a key, or 0. */
export const lookup = (map: Keyed, key: Key): number => Option.getOrElse(HashMap.get(map, key), () => 0)

/** Iteration, `size`, `has` and `get` describe the same map. */
export const readsAgree = (map: Keyed, read: ReadonlyArray<Key>): boolean => {
  const entries = Array.from(map)
  return entries.length === HashMap.size(map) &&
    new Set(entries.map(([key]) => key.id)).size === entries.length &&
    entries.every(([key, value]) => lookup(map, read[key.id]) === value) &&
    read.every((key) => HashMap.has(map, key) === (lookup(map, key) !== 0))
}

const nodes = (map: any): Array<any> => {
  const found: Array<any> = []
  const visit = (node: any) => {
    if (node === undefined || node._tag === "EmptyNode") return
    found.push(node)
    if (node.children !== undefined) node.children.forEach(visit)
  }
  visit(map._root)
  return found
}

/**
 * A transient writes into every node that carries its edit number, so no other version may reach one. The next
 * transient of a version takes the edit number after its own, so no node may carry a later one.
 */
export const ownNodes = (versions: ReadonlyArray<Keyed>): boolean => {
  const reached = versions.map(nodes)
  return versions.every((map: any, index) =>
    reached[index].every((node) =>
      !(node.edit > map._edit) &&
      (!map._editable || node.edit !== map._edit ||
        reached.every((others, other) => other === index || !others.includes(node)))
    )
  )
}

const shape = (node: any, map: any): string => {
  if (node === undefined || node._tag === "EmptyNode") return "-"
  const owned = map._editable && node.edit === map._edit ? "!" : ""
  switch (node._tag) {
    case "LeafNode":
      return `${node.key.id}=${node.value}${owned}`
    case "CollisionNode":
      return `{${node.entries.map(([key, value]: any) => `${key.id}=${value}`).join()}}${owned}`
    default:
      return `[${node.bitmap}:${node.children.map((child: any) => shape(child, map)).join()}]${owned}`
  }
}

/**
 * Edit numbers only grow. What a later step does depends on the nodes that a transient owns, and `ownNodes` says
 * that these are its alone.
 */
export const describe = (versions: ReadonlyArray<Keyed>): string =>
  versions.map((map: any) => `${map._editable}${shape(map._root, map)}`).join(" ")
