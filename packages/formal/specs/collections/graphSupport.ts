// @effect-diagnostics apiStabilityLeak:off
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

const permutations = (count: number): Array<Array<number>> =>
  count === 0 ?
    [[]] :
    permutations(count - 1).flatMap((order) =>
      Array.from({ length: count }, (_, at) => [...order.slice(0, at), count - 1, ...order.slice(at)])
    )

/**
 * Every graph on `nodes` whose edge between two nodes is absent (`null`) or has one of the costs, but one only of the
 * graphs that are the same up to the names of the nodes. Indexes may have holes, as they do after a removal.
 */
export const graphs = (
  kind: Kind,
  nodes: ReadonlyArray<number>,
  costs: ReadonlyArray<number | null>,
  hasLoops = true
): Array<Model> => {
  const isDirected = kind === "directed"
  const pairs: Array<readonly [number, number]> = []
  const places: Array<number> = []
  for (let source = 0; source < nodes.length; source++) {
    for (let target = isDirected ? 0 : source; target < nodes.length; target++) {
      if (source === target && !hasLoops) continue
      places[source * nodes.length + target] = pairs.length
      if (!isDirected) places[target * nodes.length + source] = pairs.length
      pairs.push([source, target])
    }
  }
  // Where the cost of each pair goes when the nodes change their names.
  const moves = permutations(nodes.length).map((names) =>
    pairs.map(([source, target]) => places[names[source] * nodes.length + names[target]])
  )
  const weights = pairs.map((_, place) => costs.length ** place)
  const models: Array<Model> = []
  for (let choice = 0; choice < costs.length ** pairs.length; choice++) {
    let isLeast = true
    for (let move = 0; move < moves.length && isLeast; move++) {
      let renamed = 0
      for (let place = 0; place < weights.length; place++) {
        renamed += Math.floor(choice / weights[place]) % costs.length * weights[moves[move][place]]
      }
      isLeast = choice <= renamed
    }
    if (!isLeast) continue
    const edges: Array<Edge> = []
    for (let id = 0; id < pairs.length; id++) {
      const cost = costs[Math.floor(choice / weights[id]) % costs.length]
      if (cost !== null) edges.push({ id, source: nodes[pairs[id][0]], target: nodes[pairs[id][1]], cost })
    }
    models.push({ kind, nodes, edges })
  }
  return models
}

/** Three edges, which may be parallel, between three nodes. */
export const parallelEdges = (kind: Kind): Array<Model> => {
  const pairs = [[0, 1], [1, 0], [1, 1], [1, 2]]
  return Array.from({ length: pairs.length ** 3 }, (_, choice) => ({
    kind,
    nodes: [0, 1, 2],
    edges: [0, 1, 2].map((id) => {
      const [source, target] = pairs[Math.floor(choice / pairs.length ** id) % pairs.length]
      return { id, source, target, cost: id % 2 }
    })
  }))
}

/** Whether `evaluate` fails with a GraphError. Any other error is a defect. */
export const fails = (evaluate: () => unknown): boolean => {
  try {
    evaluate()
    return false
  } catch (error) {
    if (error instanceof Graph.GraphError) return true
    throw error
  }
}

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
