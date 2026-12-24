// @mutant Graph.ts :: if (edge === parentEdge[frame.node]) { => if (neighbor === parentNode[frame.node]) {
// @mutant Graph.ts :: if (low[frame.node] >= discovered[parent]) { => if (low[frame.node] > discovered[parent]) {
// @mutant Graph.ts :: weightedEdges.push({ index, weight }) => weightedEdges.push({ index, weight: 0 })
import * as Graph from "effect/Graph"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import {
  build,
  checkStructure,
  components,
  distancesFrom,
  type Edge,
  fails,
  graphs,
  isAcyclic,
  type Kind,
  type Model,
  parallelEdges,
  same,
  sorted,
  steps
} from "./graphSupport.ts"

const subsets = <A>(items: ReadonlyArray<A>): Array<Array<A>> =>
  Array.from(
    { length: 2 ** items.length },
    (_, choice) => items.filter((_, index) => Math.floor(choice / 2 ** index) % 2 === 1)
  )

const without = (model: Model, node: number): Model => ({
  kind: model.kind,
  nodes: model.nodes.filter((other) => other !== node),
  edges: model.edges.filter((edge) => edge.source !== node && edge.target !== node)
})

const countComponents = (model: Model) => components(model.nodes, steps(model)).length

const induced = (model: Model, nodes: ReadonlyArray<number>): Model => ({
  kind: model.kind,
  nodes,
  edges: model.edges.filter((edge) => nodes.includes(edge.source) && nodes.includes(edge.target))
})

const checkConnectivity = (model: Model) => {
  const graph = build(model) as Graph.Graph<number, number, "undirected">
  const count = countComponents(model)
  const bridges = model.edges.filter((edge) =>
    countComponents({ ...model, edges: model.edges.filter((other) => other !== edge) }) > count
  )
  check(same(Graph.bridges(graph), bridges.map((edge) => edge.id)), "bridges")
  const points = model.nodes.filter((node) => countComponents(without(model, node)) > count)
  check(same(Graph.articulationPoints(graph), points), "articulationPoints")

  const isBiconnected = (nodes: ReadonlyArray<number>) => {
    const part = induced(model, nodes)
    return countComponents(part) === 1 && nodes.every((node) => countComponents(without(part, node)) <= 1)
  }
  const regions = subsets(model.nodes).filter((nodes) => nodes.length > 1 && isBiconnected(nodes))
  const maximal = regions.filter((nodes) =>
    !regions.some((other) => other.length > nodes.length && nodes.every((node) => other.includes(node)))
  )
  const loops = model.nodes.filter((node) => model.edges.some((edge) => edge.source === node && edge.target === node))
  const expected = [...maximal, ...loops.map((node) => [node])]
  const found = Graph.biconnectedComponents(graph)
  const asText = (nodes: ReadonlyArray<ReadonlyArray<number>>) => nodes.map((part) => JSON.stringify(part)).sort()
  check(same(asText(found), asText(expected)), "biconnectedComponents")
}

const checkMatching = (model: Model) => {
  const graph = build(model) as Graph.Graph<number, number, "undirected">
  const isSplit = subsets(model.nodes).some((left) =>
    model.edges.every((edge) => left.includes(edge.source) !== left.includes(edge.target))
  )
  check(Graph.isBipartite(graph) === isSplit, "isBipartite")
  let matches: Array<Graph.BipartiteMatch> = []
  check(fails(() => matches = Graph.maximumBipartiteMatching(graph)) === !isSplit, "a matching needs two sides")
  if (!isSplit) return
  const isMatching = (edges: ReadonlyArray<Edge>) =>
    new Set(edges.flatMap((edge) => [edge.source, edge.target])).size === 2 * edges.length
  const size = Math.max(...subsets(model.edges).filter(isMatching).map((edges) => edges.length))
  check(matches.length === size, "maximumBipartiteMatching is as large as any")
  check(new Set(matches.flatMap((match) => [match.left, match.right])).size === 2 * size, "a match shares no node")
  for (const { edge, left, right } of matches) {
    const first = model.edges.find((other) =>
      (other.source === left && other.target === right) || (other.source === right && other.target === left)
    )
    check(first?.id === edge, "a match reports the first edge between its nodes")
  }
}

const checkForest = (model: Model) => {
  const forest = Graph.minimumSpanningForest(build(model) as Graph.Graph<number, number, "undirected">, (cost) => cost)
  const usable = model.edges.filter((edge) => edge.cost < Infinity)
  const spans = (edges: ReadonlyArray<Edge>) => countComponents({ ...model, edges })
  const count = spans(usable)
  const total = (edges: ReadonlyArray<Edge>) => edges.reduce((sum, edge) => sum + edge.cost, 0)
  const forests = subsets(usable).filter((edges) =>
    edges.length === model.nodes.length - count && spans(edges) === count
  )
  const kept = Array.from(Graph.indices(Graph.edges(forest)))
  const found = forests.find((edges) => same(edges.map((edge) => edge.id), kept))
  check(found !== undefined, "minimumSpanningForest is a forest that connects what the graph connects")
  check(total(found!) === Math.min(...forests.map(total)), "minimumSpanningForest costs the least")
  checkStructure(forest, { ...model, edges: found! })
}

const checkReduction = (model: Model) => {
  const graph = build(model) as Graph.Graph<number, number>
  let reduced = graph
  check(fails(() => reduced = Graph.transitiveReduction(graph)) === !isAcyclic(model), "a cycle has no reduction")
  if (!isAcyclic(model)) return
  // In a graph without a cycle, exactly the edges without a longer way around are needed.
  const isNeeded = (edge: Edge) =>
    !model.edges.some((step) =>
      step.source === edge.source && step.target !== edge.target &&
      distancesFrom(steps(model), step.target).has(edge.target)
    )
  const isFirst = (edge: Edge) =>
    model.edges.find((other) => other.source === edge.source && other.target === edge.target) === edge
  checkStructure(reduced, { ...model, edges: model.edges.filter((edge) => isNeeded(edge) && isFirst(edge)) })
}

export const connects = () => {
  for (const model of graphs("undirected", [0, 1, 2, 3], [null, 1])) checkConnectivity(model)
  for (const model of graphs("undirected", [1, 2, 5], [null, 1])) checkConnectivity(model)
  for (const model of parallelEdges("undirected")) checkConnectivity(model)
}

export const matches = () => {
  for (const model of graphs("undirected", [0, 1, 2, 3], [null, 1])) checkMatching(model)
  for (const model of parallelEdges("undirected")) checkMatching(model)
}

export const spans = () => {
  for (const model of graphs("undirected", [0, 1, 2, 3], [null, 1, 2], false)) checkForest(model)
  for (const model of graphs("undirected", [1, 2, 5], [null, -1, 1, Infinity], false)) checkForest(model)
  for (const model of parallelEdges("undirected")) checkForest(model)
}

export const reduces = () => {
  for (const model of graphs("directed", [0, 1, 2, 3], [null, 1], false)) checkReduction(model)
  for (const model of parallelEdges("directed")) checkReduction(model)
}

/** A graph by its data: `nodes[i]` is the data of node `i`. */
interface Named {
  readonly nodes: ReadonlyArray<string>
  readonly edges: ReadonlyArray<readonly [number, number, string]>
}

const makeNamed = (kind: Kind, named: Named): Graph.Graph<string, string, any> =>
  Graph.fromSnapshot({
    type: kind,
    nodes: named.nodes.map((data, index) => ({ index, data })),
    edges: named.edges.map(([source, target, data], index) => ({ index, source, target, data }))
  })

const ends = (kind: Kind, source: string, target: string) =>
  kind === "directed" ? [source, target] : [source, target].sort()

const describe = (graph: Graph.Graph<string, string, any>) => {
  const snapshot = Graph.toSnapshot(graph)
  const names = new Map(snapshot.nodes.map((node) => [node.index, node.data]))
  return [
    snapshot.nodes.map((node) => node.data).sort(),
    snapshot.edges.map((edge) =>
      [...ends(snapshot.type, names.get(edge.source)!, names.get(edge.target)!), edge.data].join()
    ).sort()
  ]
}

/** Nodes and edges with the same data are the same, so each operation is the one on two sets. */
const checkOperations = (kind: Kind, self: Named, that: Named) => {
  const edgesOf = (named: Named) =>
    new Set(
      named.edges.map(([source, target, data]) =>
        [...ends(kind, named.nodes[source], named.nodes[target]), data].join()
      )
    )
  const [nodes, others] = [new Set(self.nodes), new Set(that.nodes)]
  const [edges, otherEdges] = [edgesOf(self), edgesOf(that)]
  const left = makeNamed(kind, self)
  const right = makeNamed(kind, that)
  const set = (items: Iterable<string>) => Array.from(items).sort()
  check(
    same(describe(Graph.compose(left, right)), [set(nodes.union(others)), set(edges.union(otherEdges))]),
    "compose is the union"
  )
  check(
    same(describe(Graph.intersection(left, right)), [
      set(nodes.intersection(others)),
      set(edges.intersection(otherEdges))
    ]),
    "intersection"
  )
  check(
    same(describe(Graph.symmetricDifference(left, right)), [
      set(nodes.union(others)),
      set(edges.symmetricDifference(otherEdges))
    ]),
    "symmetricDifference"
  )
  const [kept, rest] = describe(Graph.difference(left, right))
  check(same(kept, set(nodes)) && same(set(new Set(rest)), set(edges.difference(otherEdges))), "difference")
  check(
    same(describe(Graph.sum(left, right)), [
      [...describe(left)[0], ...describe(right)[0]].sort(),
      [...describe(left)[1], ...describe(right)[1]].sort()
    ]),
    "sum keeps everything of both"
  )
}

export const combines = (kind: Kind) => {
  const lists: Array<Named["edges"]> = [
    [],
    [[0, 0, "x"]],
    [[0, 1, "x"]],
    [[1, 0, "x"]],
    [[0, 1, "x"], [0, 1, "x"], [1, 0, "y"]]
  ]
  const make = (nodes: ReadonlyArray<string>) => lists.map((edges) => ({ nodes, edges }))
  const others = [["a", "b"], ["b", "c"]].flatMap(make)
  for (const self of [["a", "b"], ["a", "a"]].flatMap(make)) {
    for (const that of others) checkOperations(kind, self, that)
  }
}

export const complements = () => {
  for (const kind of ["directed", "undirected"] as const) {
    for (const model of graphs(kind, [0, 1, 2], [null, 1])) {
      const graph = build(model)
      const absent = Graph.toSnapshot(Graph.complement(graph, (source, target) => source + target))
      check(absent.nodes.length === model.nodes.length, "complement keeps the nodes")
      for (const source of model.nodes) {
        for (const target of model.nodes) {
          const count = absent.edges.filter((edge) =>
            (edge.source === source && edge.target === target) ||
            (kind === "undirected" && edge.source === target && edge.target === source)
          ).length
          const expected = source !== target && !Graph.hasEdge(graph, source, target) ? 1 : 0
          check(count === expected, "complement joins what the graph doesn't")
        }
      }
    }
  }
}

/** Each change of a graph is the change of its lists. `isAcyclic` first, so that a stale answer shows. */
export const changes = () => {
  for (const kind of ["directed", "undirected"] as const) {
    for (const model of graphs(kind, [0, 1, 2], [null, 1, 2], false)) {
      const graph = build(model)
      Graph.isAcyclic(graph)
      const apply = (change: (mutable: Graph.MutableGraph<number, number, any>) => void, expected: Partial<Model>) =>
        checkStructure(Graph.mutate(graph, change as () => undefined), { ...model, ...expected })
      const isKept = (cost: number) => cost !== 1
      const kept = model.edges.filter((edge) => isKept(edge.cost))
      apply((mutable) => Graph.filterEdges(mutable, isKept), { edges: kept })
      apply(
        (mutable) => Graph.filterMapEdges(mutable, (cost) => isKept(cost) ? Option.some(cost + 1) : Option.none()),
        {
          edges: kept.map((edge) => ({ ...edge, cost: edge.cost + 1 }))
        }
      )
      apply((mutable) => Graph.mapEdges(mutable, (cost) => cost * 3), {
        edges: model.edges.map((edge) => ({ ...edge, cost: edge.cost * 3 }))
      })
      apply((mutable) => Graph.filterNodes(mutable, (data) => data !== 10), induced(model, [0, 2]))
      apply((mutable) => Graph.removeNodes(mutable, [0, 2, 0]), induced(model, [1]))
      apply((mutable) => Graph.removeEdges(mutable, model.edges.map((edge) => edge.id)), { edges: [] })
      for (const direction of ["outgoing", "incoming"] as const) {
        const walk = steps(model, direction)
        const outside = model.nodes.filter((node) => !walk.some((step) => step.source === node))
        check(same(sorted(Graph.indices(Graph.externals(graph, { direction }))), outside), "externals")
      }
    }
  }
}
