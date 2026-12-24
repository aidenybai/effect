// The docs of HashRing clamp `baseWeight` to at least 1 and the weight of a node to at least 0.1, and say that `get`
// returns undefined "if the hashring has no elements with weight". But a node gets `Math.round(weight * baseWeight)`
// points, which is 0 for a small product. Such a node is in the ring, and no input or shard ever goes to it.
import * as HashRing from "effect/HashRing"
import * as PrimaryKey from "effect/PrimaryKey"

const node = { [PrimaryKey.symbol]: () => "a" }
const ring = HashRing.make<typeof node>({ baseWeight: 1 })
HashRing.add(ring, node, { weight: 0.4 })

const isMember = HashRing.has(ring, node)
const owner = HashRing.get(ring, "input")
const shards = HashRing.getShards(ring, 2)
console.log({ isMember, owner, shards })
if (isMember && (owner === undefined || shards === undefined)) {
  console.log("BUG: the only node of the ring owns no input and no shard")
  process.exitCode = 1
}
