--------------------------- MODULE ShortestPaths ---------------------------
(***************************************************************************)
(* Relaxation, which bellmanFord, floydWarshall, dijkstra and astar of     *)
(* effect/Graph are orders of: an edge that shortens the way to its target *)
(* updates it.  Every distance is the cost of a walk, and when no edge     *)
(* shortens a way any more, no walk costs less.  Costs may be negative.    *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Nodes, Start, Costs

ASSUME StartIsNode == Start \in Nodes /\ Costs \subseteq Int

VARIABLES edges, distance

vars == <<edges, distance>>

Reached == DOMAIN distance

(* Closed under one more step.  The least such set holds the costs of walks. *)
IsClosed(set) ==
  /\ <<Start, 0>> \in set
  /\ \A edge \in DOMAIN edges, total \in Int :
       <<edge[1], total>> \in set => <<edge[2], total + edges[edge]>> \in set

IsWalkCost(node, total) == \A set \in SUBSET (Nodes \X Int) : IsClosed(set) => <<node, total>> \in set

Init ==
  /\ \E pairs \in SUBSET (Nodes \X Nodes) : edges \in [pairs -> Costs]
  /\ distance = [node \in {Start} |-> 0]

Improves(edge) ==
  /\ edge[1] \in Reached
  /\ edge[2] \in Reached => distance[edge[1]] + edges[edge] < distance[edge[2]]

Relax(edge) ==
  /\ Improves(edge)
  /\ distance' = [node \in Reached \cup {edge[2]} |->
       IF node = edge[2] THEN distance[edge[1]] + edges[edge] ELSE distance[node]]
  /\ UNCHANGED edges

Next == \E edge \in DOMAIN edges : Relax(edge)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ DOMAIN edges \subseteq Nodes \X Nodes
  /\ edges \in [DOMAIN edges -> Int]
  /\ Reached \subseteq Nodes
  /\ distance \in [Reached -> Int]

Witnessed == \A node \in Reached : IsWalkCost(node, distance[node])

StartIsNear == Start \in Reached /\ distance[Start] <= 0

Inv == TypeOK /\ Witnessed /\ StartIsNear

IsDone == \A edge \in DOMAIN edges : ~Improves(edge)

Shortest ==
  IsDone => \A node \in Nodes, total \in Int :
    IsWalkCost(node, total) => node \in Reached /\ distance[node] <= total
=============================================================================
