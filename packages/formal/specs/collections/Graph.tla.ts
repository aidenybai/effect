// @mutant Graph.ts :: if (Option.isSome(mutable.acyclic) && mutable.acyclic.value === true) { => if (Option.isSome(mutable.acyclic) && mutable.acyclic.value === false) {
// @mutant internal/graph.ts :: cloned.set(nodeIndex, [...edges]) => cloned.set(nodeIndex, edges)
// @mutant internal/graphCsr.ts :: cache.delete(graph) => cache.has(graph)
import * as Equal from "effect/Equal"
import * as Graph from "effect/Graph"
import * as Hash from "effect/Hash"
import { check } from "../../src/World.ts"
import { type AnyGraph, build, checkStructure, type Edge, type Kind, type Model } from "./graphSupport.ts"

/**
 * A graph under mutation. `read` asks every query and so fills the cycle flag and the compressed rows, which the next
 * mutation has to throw away.
 */
type NodeIndex = 0 | 1 | 2
type EdgeIndex = 0 | 1

let graph = Graph.beginMutation(Graph.directed<number, number>()) as Graph.MutableGraph<number, number, any>
let kind: Kind = "directed"
let nodes: Array<number> = []
let edges: Array<Edge> = []
let nextNode = 0
let nextEdge = 0
let isRead = false

const model = (): Model => ({ kind, nodes, edges })

export const start = () => {
  if (nextNode > 0) return
  kind = "undirected"
  graph = Graph.beginMutation(Graph.undirected<number, number>())
}

export const addNode = () => {
  if (nextNode === 3) return
  check(Graph.addNode(graph, nextNode * 10) === nextNode, "addNode returns the next index")
  nodes = [...nodes, nextNode++]
  isRead = false
}

/** Edges run to a greater index. `reverse` makes the others of a directed graph. */
export const addEdge = (source: NodeIndex, target: NodeIndex) => {
  if (nextEdge === 2 || source > target || !nodes.includes(source) || !nodes.includes(target)) return
  check(Graph.addEdge(graph, source, target, 1) === nextEdge, "addEdge returns the next index")
  edges = [...edges, { id: nextEdge++, source, target, cost: 1 }]
  isRead = false
}

const without = (node: NodeIndex): Model => ({
  kind,
  nodes: nodes.filter((other) => other !== node),
  edges: edges.filter((edge) => edge.source !== node && edge.target !== node)
})

export const removeNode = (node: NodeIndex) => {
  Graph.removeNode(graph, node)
  ;({ edges, nodes } = without(node) as { nodes: Array<number>; edges: Array<Edge> })
  isRead = false
}

export const removeEdge = (edge: EdgeIndex) => {
  Graph.removeEdge(graph, edge)
  edges = edges.filter((other) => other.id !== edge)
  isRead = false
}

export const reverse = () => {
  Graph.reverse(graph)
  if (kind === "directed") edges = edges.map((edge) => ({ ...edge, source: edge.target, target: edge.source }))
  isRead = false
}

export const read = () => {
  checkStructure(graph, model())
  isRead = true
}

/** Ends the mutation and starts another, which may not change what the first one made. */
export const finish = (node: NodeIndex) => {
  const finished = Graph.endMutation(graph)
  graph = Graph.beginMutation(finished)
  const removed = Graph.mutate(finished, (mutable) => {
    Graph.removeNode(mutable, node)
  })
  checkStructure(removed, without(node))
  checkStructure(finished, model())
  const again = build(model())
  check(Equal.equals(finished, again), "graphs with the same content are equal")
  check(Hash.hash(finished) === Hash.hash(again), "equal graphs have equal hashes")
  isRead = false
}

const describe = (self: AnyGraph): string => {
  const impl = self as any
  const lists = (adjacency: Map<number, Array<number>>) => JSON.stringify([...adjacency])
  return `${JSON.stringify(impl.acyclic)}${lists(impl.adjacency)}${lists(impl.reverseAdjacency)}`
}

/** @view */
export const view = () => `${JSON.stringify([model(), nextNode, nextEdge, isRead])} ${describe(graph)}`

/** @refines ./Graph.tla */
export const refinesGraph = () => {
  const snapshot = Graph.toSnapshot(graph)
  return {
    nodes: new Set(snapshot.nodes.map((node) => node.index)),
    edges: new Map(snapshot.edges.map((edge) => [edge.index, [edge.source, edge.target]])),
    nextNode,
    nextEdge
  }
}
