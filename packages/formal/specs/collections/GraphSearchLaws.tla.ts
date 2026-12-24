// @mutant Graph.ts :: const degree = --inDegree[neighbor] => const degree = inDegree[neighbor] = 0
// @mutant Graph.ts :: for (let j = incoming.rowOffsets[node]; j < incoming.rowOffsets[node + 1]; j++) { => for (let j = incoming.rowOffsets[node] + 1; j < incoming.rowOffsets[node + 1]; j++) {
// @mutant internal/graphCsr.ts :: columnIndices[offset++] = csr.indexByNodeId === undefined ? neighbor : csr.indexByNodeId.get(neighbor)! => columnIndices[offset++] = csr.indexByNodeId === undefined ? neighbor : neighbor - 1
import * as Graph from "effect/Graph"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import {
  type AnyGraph,
  build,
  components,
  distancesFrom,
  type Edge,
  fails,
  graphs,
  isAcyclic,
  type Model,
  parallelEdges,
  same,
  sorted,
  steps
} from "./graphSupport.ts"

type Direction = "outgoing" | "incoming" | "undirected"

/** Each node of a depth first search is a new neighbor of the last node that still has one, or the next start. */
const isDepthFirst = (order: ReadonlyArray<number>, walk: ReadonlyArray<Edge>, starts: ReadonlyArray<number>) => {
  const seen = new Set<number>()
  const path: Array<number> = []
  return order.every((node) => {
    const next = (from: number) => walk.filter((step) => step.source === from && !seen.has(step.target))
    while (path.length > 0 && next(path[path.length - 1]).length === 0) path.pop()
    const isNext = path.length > 0
      ? next(path[path.length - 1]).some((step) => step.target === node)
      : starts.find((start) => !seen.has(start)) === node
    seen.add(node)
    path.push(node)
    return isNext
  })
}

const checkPart = (
  graph: Graph.Graph<number, number, any>,
  model: Model,
  center: number,
  near: ReadonlyArray<number>,
  direction: Direction
) => {
  const part = {
    kind: model.kind,
    nodes: near,
    edges: model.edges.filter((edge) => near.includes(edge.source) && near.includes(edge.target))
  }
  check(
    same(Graph.toSnapshot(Graph.inducedSubgraph(graph, near)), Graph.toSnapshot(build(part))),
    "inducedSubgraph keeps the nodes and the edges between them"
  )
  const around = Graph.toSnapshot(Graph.neighborhood(graph, center, { radius: 1, direction }))
  const names = new Map(around.nodes.map((node) => [node.index, node.data / 10]))
  check(same(sorted(names.values()), near), "neighborhood holds the nodes within the radius")
  check(
    same(
      around.edges.map((edge) => [names.get(edge.source), names.get(edge.target), edge.data]),
      part.edges.map((edge) => [edge.source, edge.target, edge.cost])
    ),
    "neighborhood keeps the edges between them"
  )
}

const checkSearch = (
  graph: AnyGraph,
  model: Model,
  starts: ReadonlyArray<number>,
  some: ReadonlyArray<Direction>
) => {
  for (const direction of some) {
    const walk = steps(model, direction)
    const reach = new Map(model.nodes.map((node) => [node, distancesFrom(walk, node)]))
    const distance = (node: number) => Math.min(...starts.map((start) => reach.get(start)!.get(node) ?? Infinity))
    if (starts.length === 1) {
      const distances = Graph.unweightedDistances(graph, starts[0], { direction })
      check(distances.size === reach.get(starts[0])!.size, "unweightedDistances holds what it reaches")
      for (const [node, steps] of distances) check(steps === distance(node), "unweightedDistances")
      for (const node of model.nodes) {
        check(Graph.hasPath(graph, starts[0], node, { direction }) === distances.has(node), "hasPath")
      }
      const near = model.nodes.filter((node) => distance(node) <= 1)
      checkPart(graph as Graph.Graph<number, number, any>, model, starts[0], near, direction)
    }
    for (const radius of [1, Infinity]) {
      const config = { start: [...starts], direction, ...(radius === Infinity ? {} : { radius }) }
      const inside = model.nodes.filter((node) => distance(node) <= radius && distance(node) < Infinity)
      const breadth = Array.from(Graph.indices(Graph.bfs(graph, config)))
      const depth = Array.from(Graph.indices(Graph.dfs(graph, config)))
      const post = Array.from(Graph.indices(Graph.dfsPostOrder(graph, config)))
      check(same(sorted(breadth), inside), "bfs visits each node within the radius once")
      check(same(sorted(depth), inside), "dfs visits each node within the radius once")
      check(same(sorted(post), inside), "dfsPostOrder visits each node within the radius once")
      check(
        breadth.every((node, index) => index === 0 || distance(breadth[index - 1]) <= distance(node)),
        "bfs goes by distance"
      )
      if (radius < Infinity) continue
      check(isDepthFirst(depth, walk, starts), "dfs goes deeper before it goes back")
      check(
        walk.every((step) =>
          !inside.includes(step.source) || reach.get(step.target)!.has(step.source) ||
          post.indexOf(step.target) < post.indexOf(step.source)
        ),
        "dfsPostOrder yields a node after what only it reaches"
      )
    }
  }
}

const checkCycle = (graph: AnyGraph, model: Model) => {
  const found = Option.getOrUndefined(Graph.findCycle(graph))
  check((found === undefined) === isAcyclic(model), "findCycle finds a cycle if there is one")
  check(Graph.isAcyclic(graph) === isAcyclic(model), "isAcyclic")
  if (found === undefined) return
  const { edges, path } = found
  check(edges.length > 0 && path.length === edges.length + 1 && path[0] === path[edges.length], "a cycle is closed")
  check(new Set(edges).size === edges.length && new Set(path).size === edges.length, "a cycle repeats nothing")
  const walk = steps(model)
  edges.forEach((id, index) => {
    check(
      walk.some((step) => step.id === id && step.source === path[index] && step.target === path[index + 1]),
      "a cycle follows its edges"
    )
  })
}

const checkOrder = (graph: Graph.Graph<number, number>, model: Model) => {
  const isOrdered = isAcyclic(model)
  const sources = model.nodes.filter((node) => model.edges.every((edge) => edge.target !== node))
  for (const initials of [[], sources, sources.toReversed().slice(0, 1)]) {
    const sort = () => Array.from(Graph.indices(Graph.topo(graph, { initials })))
    check(fails(sort) === !isOrdered, "topo fails for a cycle")
    if (!isOrdered) continue
    const order = sort()
    check(same(sorted(order), model.nodes), "topo visits each node once")
    check(same(order.slice(0, initials.length), initials), "topo begins with the initials")
    check(
      model.edges.every((edge) => order.indexOf(edge.source) < order.indexOf(edge.target)),
      "topo puts the source of an edge before its target"
    )
  }
}

const checkComponents = (graph: Graph.Graph<number, number, any>, model: Model) => {
  const normal = (found: ReadonlyArray<ReadonlyArray<number>>) => found.map(sorted).sort((x, y) => x[0] - y[0])
  const weak = components(model.nodes, steps(model, "undirected"))
  if (model.kind === "undirected") {
    check(same(normal(Graph.connectedComponents(graph)), weak), "connectedComponents")
    check(Graph.isConnected(graph) === weak.length <= 1, "isConnected")
    check(Graph.isTree(graph) === (weak.length === 1 && isAcyclic(model)), "isTree")
    return
  }
  const strong = components(model.nodes, steps(model))
  check(same(normal(Graph.stronglyConnectedComponents(graph)), strong), "stronglyConnectedComponents")
  check(same(normal(Graph.weaklyConnectedComponents(graph)), weak), "weaklyConnectedComponents")
  check(Graph.isStronglyConnected(graph) === strong.length <= 1, "isStronglyConnected")
  check(Graph.isWeaklyConnected(graph) === weak.length <= 1, "isWeaklyConnected")
}

const checkAll = (models: ReadonlyArray<Model>, directions: ReadonlyArray<Direction>) => {
  for (const model of models) {
    const graph = build(model)
    for (const start of model.nodes) checkSearch(graph, model, [start], directions)
    checkSearch(graph, model, [model.nodes[1], model.nodes[0]], directions)
  }
}

/** Indexes with a hole, as after a removal, take another way through the compressed rows than indexes without. */
export const searchesThreeNodes = (direction: Direction) =>
  checkAll(graphs("directed", [1, 2, 5], [null, 1]), [direction])

export const searchesFourNodes = () => checkAll(graphs("undirected", [0, 1, 2, 3], [null, 1]), ["outgoing"])

export const decomposes = () => {
  const models = [
    ...graphs("directed", [0, 1, 2, 3], [null, 1], false),
    ...graphs("directed", [1, 2, 5], [null, 1]),
    ...graphs("undirected", [0, 1, 2, 3], [null, 1]),
    ...graphs("undirected", [1, 2, 5], [null, 1]),
    ...parallelEdges("directed"),
    ...parallelEdges("undirected")
  ]
  for (const model of models) {
    const graph = build(model)
    checkCycle(graph, model)
    checkComponents(graph, model)
    if (model.kind === "directed") checkOrder(graph, model)
  }
}

/** A search reads the edges when it starts, so a later mutation doesn't change it. */
export const searchesKeepTheirGraph = () => {
  for (const kind of ["directed", "undirected"] as const) {
    for (const model of graphs(kind, [0, 1, 2], [null, 1], false)) {
      const walkers: Array<(graph: AnyGraph) => Graph.NodeWalker<number>> = [
        (graph: AnyGraph) => Graph.dfs(graph, { start: [0] }),
        (graph: AnyGraph) => Graph.bfs(graph, { start: [0] }),
        (graph: AnyGraph) => Graph.dfsPostOrder(graph, { start: [0] }),
        ...(kind === "directed" && isAcyclic(model)
          ? [(graph: AnyGraph) => Graph.topo(graph as Graph.DirectedGraph<number, number>)]
          : [])
      ]
      for (const walker of walkers) {
        const expected = Array.from(Graph.indices(walker(build(model))))
        const mutable = Graph.beginMutation(build(model))
        const iterator = Graph.indices(walker(mutable))[Symbol.iterator]()
        const found = [iterator.next().value]
        Graph.removeEdges(mutable, model.edges.map((edge) => edge.id))
        for (let next = iterator.next(); !next.done; next = iterator.next()) found.push(next.value)
        check(same(found, expected), "a running search doesn't see a mutation")
      }
    }
  }
}
