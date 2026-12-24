// @mutant Graph.ts :: const priority = tentativeScore + getHeuristic(cache.nodeData[neighbor] as N) => const priority = getHeuristic(cache.nodeData[neighbor] as N)
// @mutant Graph.ts :: if (addWeight(distances[edgeSource], weight) < distances[edgeTarget]) { => if (addWeight(distances[edgeSource], weight) < distances[edgeTarget] && edgeSource !== edgeTarget) {
// @mutant Graph.ts :: stack.push(witness.right, witness.left) => stack.push(witness.left, witness.right)
import * as Graph from "effect/Graph"
import * as Option from "effect/Option"
import { check } from "../../src/World.ts"
import { build, distancesFrom, type Edge, fails, graphs, type Model, same, sorted, steps } from "./graphSupport.ts"

const cost = (value: number) => value
const total = (walk: ReadonlyArray<Edge>) => walk.reduce((sum, step) => sum + step.cost, 0)

/** The paths without a repeated node, in the depth first order of the edges. */
const simplePaths = (walk: ReadonlyArray<Edge>, source: number, target: number): Array<Array<Edge>> => {
  const extend = (node: number, seen: ReadonlyArray<number>): Array<Array<Edge>> =>
    node === target ? [[]] : walk
      .filter((step) => step.source === node && !seen.includes(step.target))
      .flatMap((step) => extend(step.target, [...seen, step.target]).map((rest) => [step, ...rest]))
  return extend(source, [source])
}

/**
 * The least cost of a walk with as many steps as there are nodes at most, and whether a further round still finds a
 * lower cost, which only a negative cycle on the way to `target` can do.
 */
const leastCosts = (model: Model, walk: ReadonlyArray<Edge>, source: number) => {
  const least = new Map<number, number>([[source, 0]])
  const relax = () => {
    const improved: Array<number> = []
    for (const step of walk) {
      const through = (least.get(step.source) ?? Infinity) + step.cost
      if (through < (least.get(step.target) ?? Infinity)) {
        least.set(step.target, through)
        improved.push(step.target)
      }
    }
    return improved
  }
  for (let round = 0; round < model.nodes.length; round++) relax()
  const falling = relax()
  const isUnbounded = (target: number) => falling.some((node) => distancesFrom(walk, node).has(target))
  return { least, isUnbounded }
}

const checkPath = (
  walk: ReadonlyArray<Edge>,
  found: Graph.PathResult<number> | undefined,
  source: number,
  target: number,
  least: number,
  name: string
) => {
  check((found === undefined) === (least === Infinity), `${name} finds a path if there is one`)
  if (found === undefined) return
  const { costs, distance, edges, path } = found
  check(distance === least, `${name} finds the least cost`)
  check(path[0] === source && path.at(-1) === target && path.length === edges.length + 1, `${name} joins the ends`)
  check(new Set(path).size === path.length, `${name} repeats no node`)
  const used = edges.map((id, index) =>
    walk.find((step) => step.id === id && step.source === path[index] && step.target === path[index + 1])
  )
  check(used.every((step) => step !== undefined), `${name} follows its edges`)
  check(
    total(used as Array<Edge>) === distance && same(costs, used.map((step) => step!.cost)),
    `${name} adds its costs`
  )
}

const checkShortest = (models: ReadonlyArray<Model>) => {
  for (const model of models) {
    const graph = build(model)
    const isNegative = model.edges.some((edge) => edge.cost < 0)
    // An infinite cost makes an edge impassable.
    const walk = steps(model).filter((step) => step.cost < Infinity)
    const costs = new Map(model.nodes.map((node) => [node, leastCosts(model, walk, node)]))
    const hasNegativeCycle = model.nodes.some((node) => costs.get(node)!.isUnbounded(node))
    let all: Graph.AllPairsResult<number> | undefined
    check(fails(() => all = Graph.floydWarshall(graph, cost)) === hasNegativeCycle, "floydWarshall fails for a cycle")
    for (const source of model.nodes) {
      const { isUnbounded, least } = costs.get(source)!
      for (const target of model.nodes) {
        const expected = least.get(target) ?? Infinity
        const verify = (found: Graph.PathResult<number> | undefined, name: string) =>
          checkPath(walk, found, source, target, expected, name)
        let found: Option.Option<Graph.PathResult<number>> = Option.none()
        check(
          fails(() => found = Graph.bellmanFord(graph, { source, target, cost })) === isUnbounded(target),
          "bellmanFord fails for a negative cycle before the target only"
        )
        if (!isUnbounded(target)) verify(Option.getOrUndefined(found), "bellmanFord")
        if (all !== undefined) {
          const path = all.paths.get(source)!.get(target)!
          const distance = all.distances.get(source)!.get(target)!
          const edges = all.edges.get(source)!.get(target)!
          check(distance === expected, "floydWarshall finds the least cost")
          check(path !== null || edges.length === 0, "floydWarshall has no edges without a path")
          verify(
            path === null ? undefined : { path, distance, edges, costs: all.costs.get(source)!.get(target)! },
            "floydWarshall"
          )
        }
        if (isNegative) continue
        verify(Option.getOrUndefined(Graph.dijkstra(graph, { source, target, cost })), "dijkstra")
        // The exact rest of the way is the strongest consistent heuristic. A dead end may have any value above it.
        const rest = (node: number) => costs.get(node)!.least.get(target) ?? 1000
        const heuristic = (node: number) => rest(node / 10)
        verify(Option.getOrUndefined(Graph.astar(graph, { source, target, cost, heuristic })), "astar")
        const half = Graph.astar(graph, { source, target, cost, heuristic: (node) => heuristic(node) / 2 })
        verify(Option.getOrUndefined(half), "astar with a weaker heuristic")
      }
    }
  }
}

const checkEnumerations = (models: ReadonlyArray<Model>) => {
  for (const model of models) {
    const graph = build(model)
    const walk = steps(model)
    for (const source of model.nodes) {
      for (const target of model.nodes) {
        const names = (paths: Iterable<Graph.PathResult<number>>) => Array.from(paths, (path) => path.edges)
        const every = simplePaths(walk, source, target)
        const simple = names(Graph.simplePaths(graph, { source, target }))
        const asText = (paths: ReadonlyArray<unknown>) => paths.map((path) => JSON.stringify(path)).sort()
        const ids = (paths: ReadonlyArray<ReadonlyArray<Edge>>) => paths.map((path) => path.map((step) => step.id))
        check(same(asText(simple), asText(ids(every))), "simplePaths yields each path without a repeated node once")
        if (model.kind === "directed") check(same(simple, ids(every)), "simplePaths goes by the order of the edges")
        const some = names(Graph.simplePaths(graph, { source, target, limit: 1 }))
        check(same(some, simple.slice(0, 1)), "simplePaths stops at its limit")
        const least = Math.min(...every.map(total))
        const shortest = every.filter((path) => total(path) === least)
        const found = names(Graph.allShortestPaths(graph, { source, target, cost }))
        check(same(asText(found), asText(ids(shortest))), "allShortestPaths yields each of the cheapest paths once")
      }
    }
  }
}

export const walksThreeNodes = () => checkShortest(graphs("directed", [1, 2, 5], [null, 0, 1], false))

/** A loop with a negative cost is the shortest negative cycle. */
export const walksNegativeCosts = () => {
  checkShortest(graphs("directed", [0, 1, 2], [null, -1, 1], false))
  checkShortest(graphs("directed", [0, 1], [null, -1, 1]))
}

export const walksUndirected = () => {
  checkShortest(graphs("undirected", [1, 2, 5], [null, -1, 0, 1, Infinity], false))
  checkShortest(graphs("undirected", [0, 1, 2, 3], [null, 1, 2], false))
}

export const walksFourNodes = () => checkShortest(graphs("directed", [0, 1, 2, 3], [null, 1], false))

export const enumeratesPaths = () => {
  checkEnumerations(graphs("directed", [1, 2, 5], [null, 0, 1], false))
  checkEnumerations(graphs("undirected", [0, 1, 2, 3], [null, 1], false))
}

/** Parallel edges are distinct ways, and the cheapest of them counts. */
export const walksParallelEdges = () => {
  const costs = [0, 1]
  for (const kind of ["directed", "undirected"] as const) {
    for (const first of costs) {
      for (const second of costs) {
        for (const third of costs) {
          for (const back of costs) {
            const model: Model = {
              kind,
              nodes: [0, 1, 2],
              edges: [
                { id: 0, source: 0, target: 1, cost: first },
                { id: 1, source: 0, target: 1, cost: second },
                { id: 2, source: 1, target: 2, cost: third },
                { id: 3, source: 2, target: 1, cost: back }
              ]
            }
            checkShortest([model])
            checkEnumerations([model])
          }
        }
      }
    }
  }
}

const checkFlow = (model: Model, source: number, target: number) => {
  const graph = build(model) as Graph.Graph<number, number>
  const { nodes } = model
  const isOut = (side: ReadonlyArray<number>) => (edge: Edge) =>
    side.includes(edge.source) && !side.includes(edge.target)
  let least = Infinity
  for (let choice = 0; choice < 2 ** nodes.length; choice++) {
    const side = nodes.filter((_, index) => Math.floor(choice / 2 ** index) % 2 === 1)
    if (side.includes(source) && !side.includes(target)) least = Math.min(least, total(model.edges.filter(isOut(side))))
  }
  const { cut, flows, value } = Graph.maximumFlow(graph, { source, target, capacity: cost })
  check(value === least, "the maximum flow is the least cut")
  check(same([...flows.keys()], model.edges.map((edge) => edge.id)), "every edge has a flow")
  check(model.edges.every((edge) => flows.get(edge.id)! >= 0 && flows.get(edge.id)! <= edge.cost), "a flow fits")
  for (const node of nodes) {
    const through = model.edges.reduce(
      (sum, { id, source, target }) =>
        sum + (source === node ? flows.get(id)! : 0) - (target === node ? flows.get(id)! : 0),
      0
    )
    check(through === (node === source ? value : node === target ? -value : 0), "what flows in flows out")
  }
  const found = Graph.minimumCut(graph, { source, target, capacity: cost })
  const crossing = model.edges.filter(isOut(found.source))
  check(found.source.includes(source) && found.target.includes(target), "a cut separates the ends")
  check(same(sorted([...found.source, ...found.target]), nodes), "a cut splits the nodes")
  check(found.value === least && total(crossing) === least, "minimumCut is the least")
  check(same(found.edges, crossing.map((edge) => edge.id)) && same(cut, found.edges), "a cut lists what crosses it")
}

export const flows = () => {
  for (const model of graphs("directed", [1, 2, 5], [null, 1, 2], false)) checkFlow(model, 1, 5)
  for (const model of graphs("directed", [0, 1, 2, 3], [null, 1], false)) checkFlow(model, 0, 3)
}
