import * as Graph from "effect/Graph"
import { check } from "../../src/World.ts"

export type Kind = "directed" | "undirected"
export type AnyGraph = Graph.Graph<number, number, any> | Graph.MutableGraph<number, number, any>

/** An edge as the reference algorithms see it. */
export interface Edge {
  readonly id: number
  readonly source: number
  readonly target: number
  readonly cost: number
}

/** A graph as lists, with an algorithm by definition for each question that `effect/Graph` answers. */
export interface Model {
  readonly kind: Kind
  readonly nodes: ReadonlyArray<number>
  readonly edges: ReadonlyArray<Edge>
}

export const same = (actual: unknown, expected: unknown): boolean => JSON.stringify(actual) === JSON.stringify(expected)

export const sorted = (numbers: Iterable<number>) => Array.from(numbers).sort((x, y) => x - y)

const flip = (edge: Edge): Edge => ({ ...edge, source: edge.target, target: edge.source })

/** The steps that a walk may take. A step over an undirected edge goes either way. */
export const steps = (model: Model, direction: "outgoing" | "incoming" | "undirected" = "outgoing"): Array<Edge> => {
  const back = model.edges.map(flip)
  if (model.kind === "undirected" || direction === "undirected") {
    return [...model.edges, ...back.filter((edge) => edge.source !== edge.target)]
  }
  return direction === "incoming" ? back : [...model.edges]
}

/** The number of steps from `start` to each node that it reaches. */
export const distancesFrom = (walk: ReadonlyArray<Edge>, start: number): Map<number, number> => {
  const found = new Map([[start, 0]])
  for (const [node, distance] of found) {
    for (const step of walk) {
      if (step.source === node && !found.has(step.target)) found.set(step.target, distance + 1)
    }
  }
  return found
}

export const reaches = (walk: ReadonlyArray<Edge>, from: number, to: number) => distancesFrom(walk, from).has(to)

/** The classes of nodes that reach one another, each sorted, in the order of their least nodes. */
export const components = (nodes: ReadonlyArray<number>, walk: ReadonlyArray<Edge>): Array<Array<number>> => {
  const reach = new Map(nodes.map((node) => [node, distancesFrom(walk, node)]))
  const classes = nodes.map((node) =>
    sorted(nodes.filter((other) => reach.get(node)!.has(other) && reach.get(other)!.has(node)))
  )
  return nodes.flatMap((node, index) => classes[index][0] === node ? [classes[index]] : [])
}

/** A directed cycle comes back over other edges. An undirected graph without one has as few edges as a forest. */
export const isAcyclic = (model: Model): boolean =>
  model.kind === "directed"
    ? model.edges.every((edge) => !reaches(steps(model), edge.target, edge.source))
    : model.edges.length === model.nodes.length - components(model.nodes, steps(model)).length

export const build = (model: Model): Graph.Graph<number, number, any> =>
  Graph.fromSnapshot({
    type: model.kind,
    nodes: model.nodes.map((index) => ({ index, data: index * 10 })),
    edges: model.edges.map((edge) => ({ index: edge.id, source: edge.source, target: edge.target, data: edge.cost }))
  })

/** What each query about nodes and edges answers, by its definition. */
export const checkStructure = (graph: AnyGraph, model: Model) => {
  const { edges, nodes } = model
  const snapshot = Graph.toSnapshot(graph)
  check(same(snapshot.nodes.map((node) => node.index), nodes), "nodes")
  check(
    same(
      snapshot.edges.map((edge) => [edge.index, edge.source, edge.target, edge.data]),
      edges.map((edge) => [edge.id, edge.source, edge.target, edge.cost])
    ),
    "edges"
  )
  check(Graph.nodeCount(graph) === nodes.length && Graph.edgeCount(graph) === edges.length, "counts")
  const ids = (some: ReadonlyArray<Edge>) => sorted(new Set(some.map((edge) => edge.id)))
  for (const node of nodes) {
    const leaving = steps(model).filter((edge) => edge.source === node)
    const touching = edges.filter((edge) => edge.source === node || edge.target === node)
    const next = sorted(new Set(leaving.map((edge) => edge.target)))
    check(same(sorted(Graph.neighbors(graph, node)), next), "neighbors")
    check(same(sorted(Graph.incidentEdges(graph, node)), ids(touching)), "incidentEdges")
    if (model.kind === "directed") {
      const entering = edges.filter((edge) => edge.target === node)
      const before = sorted(new Set(entering.map((edge) => edge.source)))
      check(same(sorted(Graph.outgoingEdges(graph as any, node)), ids(leaving)), "outgoingEdges")
      check(same(sorted(Graph.incomingEdges(graph as any, node)), ids(entering)), "incomingEdges")
      check(same(sorted(Graph.successors(graph as any, node)), next), "successors")
      check(same(sorted(Graph.predecessors(graph as any, node)), before), "predecessors")
      check(Graph.outDegree(graph as any, node) === leaving.length, "outDegree")
      check(Graph.inDegree(graph as any, node) === entering.length, "inDegree")
    } else {
      const loops = touching.filter((edge) => edge.source === edge.target)
      check(Graph.degree(graph as any, node) === touching.length + loops.length, "degree counts a loop twice")
    }
    for (const other of nodes) {
      const between = leaving.filter((edge) => edge.target === other)
      check(same(sorted(Graph.edgesBetween(graph, node, other)), ids(between)), "edgesBetween")
      check(Graph.hasEdge(graph, node, other) === between.length > 0, "hasEdge")
      check(Graph.hasPath(graph, node, other) === reaches(steps(model), node, other), "hasPath")
    }
  }
  check(Graph.isAcyclic(graph) === isAcyclic(model), "isAcyclic")
}
