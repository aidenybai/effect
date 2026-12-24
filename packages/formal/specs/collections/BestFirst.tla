------------------------------ MODULE BestFirst ------------------------------
(***************************************************************************)
(* The order of dijkstra and astar in effect/Graph.  They settle the node  *)
(* with the least distance plus estimated rest, and never look at it again.*)
(* With costs that aren't negative and a consistent estimate, a node that  *)
(* is settled has its final distance, so astar may stop at its target.     *)
(* dijkstra is the case where every estimate is zero.                      *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Nodes, Start, Costs, Estimates

ASSUME StartIsNode == Start \in Nodes /\ Costs \subseteq Nat /\ Estimates \subseteq Int

VARIABLES edges, rest, distance, settled

vars == <<edges, rest, distance, settled>>

Reached == DOMAIN distance

Open == Reached \ settled

IsClosed(set) ==
  /\ <<Start, 0>> \in set
  /\ \A edge \in DOMAIN edges, total \in Int :
       <<edge[1], total>> \in set => <<edge[2], total + edges[edge]>> \in set

IsWalkCost(node, total) == \A set \in SUBSET (Nodes \X Int) : IsClosed(set) => <<node, total>> \in set

(* An edge never costs less than the estimate falls along it. *)
IsConsistent == \A edge \in DOMAIN edges : rest[edge[1]] <= edges[edge] + rest[edge[2]]

Init ==
  /\ \E pairs \in SUBSET (Nodes \X Nodes) : edges \in [pairs -> Costs]
  /\ rest \in [Nodes -> Estimates]
  /\ IsConsistent
  /\ distance = [node \in {Start} |-> 0]
  /\ settled = {}

Targets(node) == {other \in Nodes \ settled : <<node, other>> \in DOMAIN edges}

IsBest(node) == \A other \in Open : distance[node] + rest[node] <= distance[other] + rest[other]

Through(node, other) == distance[node] + edges[<<node, other>>]

Settle(node) ==
  /\ IsBest(node)
  /\ settled' = settled \cup {node}
  /\ distance' = [other \in Reached \cup Targets(node) |->
       IF other \in Targets(node) /\ (other \in Reached => Through(node, other) < distance[other])
       THEN Through(node, other)
       ELSE distance[other]]
  /\ UNCHANGED <<edges, rest>>

Next == \E node \in Open : Settle(node)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ DOMAIN edges \subseteq Nodes \X Nodes
  /\ edges \in [DOMAIN edges -> Nat]
  /\ rest \in [Nodes -> Int]
  /\ Reached \subseteq Nodes
  /\ distance \in [Reached -> Int]
  /\ settled \subseteq Reached

StartIsNear == Start \in Reached /\ distance[Start] <= 0

Witnessed == \A node \in Reached : IsWalkCost(node, distance[node])

(* No edge out of a settled node shortens a way. *)
Relaxed ==
  \A edge \in DOMAIN edges : edge[1] \in settled =>
    edge[2] \in Reached /\ distance[edge[2]] <= distance[edge[1]] + edges[edge]

Final == \A node \in settled, total \in Int : IsWalkCost(node, total) => distance[node] <= total

Inv == TypeOK /\ IsConsistent /\ StartIsNear /\ Witnessed /\ Relaxed /\ Final

(* What is settled keeps its distance. *)
Settled == \A node \in settled : node \in settled' /\ distance'[node] = distance[node]
=============================================================================
