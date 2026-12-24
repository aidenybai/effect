------------------------------- MODULE Search -------------------------------
(***************************************************************************)
(* The loop behind bfs, dfs, hasPath and the components of effect/Graph.   *)
(* It takes a node off the frontier, in any order, and puts the neighbors  *)
(* on it that it hasn't seen.  What it has seen at the end is exactly what *)
(* the start reaches.                                                      *)
(***************************************************************************)
EXTENDS FiniteSets

CONSTANTS Nodes, Start

ASSUME NodesFinite == IsFiniteSet(Nodes) /\ Start \in Nodes

VARIABLES edges, seen, frontier

vars == <<edges, seen, frontier>>

Neighbors(node) == {other \in Nodes : <<node, other>> \in edges}

IsClosed(set) == Start \in set /\ \A edge \in edges : edge[1] \in set => edge[2] \in set

(* The least set that contains the start and every neighbor of its nodes. *)
Reachable == {node \in Nodes : \A set \in SUBSET Nodes : IsClosed(set) => node \in set}

Init == edges \in SUBSET (Nodes \X Nodes) /\ seen = {Start} /\ frontier = {Start}

Visit(node) ==
  /\ seen' = seen \cup Neighbors(node)
  /\ frontier' = (frontier \ {node}) \cup (Neighbors(node) \ seen)
  /\ UNCHANGED edges

Next == \E node \in frontier : Visit(node)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

TypeOK == edges \subseteq Nodes \X Nodes /\ seen \subseteq Nodes /\ frontier \subseteq seen

(* A node that left the frontier has only neighbors that are seen. *)
Expanded == \A node \in seen \ frontier : Neighbors(node) \subseteq seen

Inv == Start \in seen /\ TypeOK /\ Expanded /\ seen \subseteq Reachable

Correct == frontier = {} => seen = Reachable

Ends == <>(frontier = {})
=============================================================================
