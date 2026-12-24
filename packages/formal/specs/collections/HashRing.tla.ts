// @mutant HashRing.ts :: a[0] - b[0] || (a[1] < b[1] ? -1 : a[1] > b[1] ? 1 : 0) => a[0] - b[0]
// @mutant HashRing.ts :: return distA <= distB ? [a, distA] : [b, distB] => return [a, distA]
// @mutant HashRing.ts :: toRemove.add(key) => toRemove.size
import * as Hash from "effect/Hash"
import * as HashRing from "effect/HashRing"
import * as PrimaryKey from "effect/PrimaryKey"

/**
 * The names of the first two nodes were found by search: all their points have the same hashes. The first node has two
 * copies, and the ring keeps the last one it was given.
 */
type Ref = 0 | 1 | 2 | 3
type Weight = 1 | 2

const names = ["aacc", "aaBb", "zz"]
const classes = [0, 0, 1, 2]
const copies = [0, 1, 0, 0].map((copy, ref) => ({ copy, [PrimaryKey.symbol]: () => names[classes[ref]] }))
/** Below, on, between and above the points, and closer to the lower or to the higher one. */
const inputs = ["user-10", "aacc:1", "user-1", "user-2", "a", "abcdef", "shard-1", "orders"]

/**
 * With this base weight, a node has as many points as its weight here. A product of weight and base weight that rounds
 * to 0 has no place here: `repros/bugs/collections-hashring-weight.ts` shows that such a node owns nothing.
 */
const baseWeight = 2
const ring = HashRing.make<PrimaryKey.PrimaryKey>({ baseWeight })
/** The module caches the hash of each shard, and an invariant can't fill a cache. */
HashRing.getShards(HashRing.add(HashRing.make(), copies[0]), 8)
let weights = [0, 0, 0]
let copy = 0

export const add = (ref: Ref, weight: Weight) => {
  HashRing.add(ring, copies[ref], { weight: weight / baseWeight })
  weights = weights.with(classes[ref], weight)
  if (ref < 2) copy = ref
}

export const remove = (ref: Ref) => {
  HashRing.remove(ring, copies[ref])
  weights = weights.with(classes[ref], 0)
  if (ref < 2) copy = 0
}

const nodeOf = (name: string) => name === names[0] ? copies[copy] : copies[names.indexOf(name) + 1]

/** The owner as HashRing.tla defines it: the closest point, then the higher hash, then the order of the names. */
const ownerOf = (counts: ReadonlyArray<number>, input: string) => {
  const target = Hash.string(input)
  let owner: string | undefined
  let hash = 0
  for (let index = 0; index < names.length; index++) {
    for (let point = 1; point <= counts[index]; point++) {
      const found = Hash.string(`${names[index]}:${point}`)
      const order = Math.abs(found - target) - Math.abs(hash - target) || hash - found
      const isFirst = found >= target ? names[index] < owner! : names[index] > owner!
      if (owner === undefined || order < 0 || (order === 0 && isFirst)) {
        owner = names[index]
        hash = found
      }
    }
  }
  return owner
}

export const givesEachInputItsOwner = () =>
  inputs.every((input) => {
    const owner = ownerOf(weights, input)
    return HashRing.get(ring, input) === (owner === undefined ? undefined : nodeOf(owner))
  })

export const keepsItsNodes = () => {
  const nodes = Array.from(ring)
  return nodes.length === weights.filter((weight) => weight > 0).length &&
    names.every((name, index) => {
      const isMember = weights[index] > 0
      return HashRing.has(ring, nodeOf(name)) === isMember && nodes.includes(nodeOf(name)) === isMember
    })
}

/** Equal members and weights give the same ring, in whatever order they came. */
export const forgetsItsHistory = () => {
  const again = HashRing.make<PrimaryKey.PrimaryKey>({ baseWeight })
  for (let index = names.length - 1; index >= 0; index--) {
    if (weights[index] > 0) HashRing.add(again, nodeOf(names[index]), { weight: weights[index] / baseWeight })
  }
  return JSON.stringify(again.ring) === JSON.stringify(ring.ring) &&
    JSON.stringify(HashRing.getShards(again, 5)) === JSON.stringify(HashRing.getShards(ring, 5))
}

/** A node gets more than its share of the shards only when all nodes have theirs. */
export const balancesShards = () =>
  [0, 1, 2, 3, 5, 8].every((count) => {
    const shards = HashRing.getShards(ring, count)
    const total = weights[0] + weights[1] + weights[2]
    if (total === 0) return shards === undefined
    const members = names.filter((_, index) => weights[index] > 0)
    const found = members.map((name) => shards!.filter((node) => node === nodeOf(name)).length)
    const shares = members.map((name) => Math.max(1, Math.floor(count * weights[names.indexOf(name)] / total)))
    return shards!.length === count &&
      found.reduce((sum, size) => sum + size, 0) === count &&
      (found.every((size, index) => size <= shares[index]) || found.every((size, index) => size >= shares[index]))
  })

/** An input moves only to a node that gains points or away from one that loses points. */
/** @always */
export const movesOnlyWhatItMust = (before: { readonly weights: ReadonlyArray<number> }) =>
  inputs.every((input) => {
    const from = ownerOf(before.weights, input)
    const to = ownerOf(weights, input)
    if (from === to || from === undefined || to === undefined) return true
    const [old, next] = [names.indexOf(from), names.indexOf(to)]
    return weights[old] < before.weights[old] || weights[next] > before.weights[next]
  })
