-------------------------------- MODULE Kahn --------------------------------
(***************************************************************************)
(* Kahn's algorithm, as Graph.topo runs it.  Each node counts the edges    *)
(* that still come in, and a node whose count falls to zero is ready.  A   *)
(* node comes after every node with an edge to it, and nodes are left over *)
(* only if each of them has an edge from another one, which is a cycle.    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANT Nodes

ASSUME NodesFinite == IsFiniteSet(Nodes)

VARIABLES edges, place, count, ready

vars == <<edges, place, count, ready>>

Placed == DOMAIN place

Waiting(node) == {other \in Nodes \ Placed : <<other, node>> \in edges}

Init ==
  /\ edges \in SUBSET (Nodes \X Nodes)
  /\ place = [node \in {} |-> 0]
  /\ count = [node \in Nodes |-> Cardinality({other \in Nodes : <<other, node>> \in edges})]
  /\ ready = {node \in Nodes : count[node] = 0}

Falls(node, other) == other \in Nodes /\ <<node, other>> \in edges

Take(node) ==
  /\ place' = [other \in Placed \cup {node} |-> IF other = node THEN Cardinality(Placed) ELSE place[other]]
  /\ count' = [other \in Nodes |-> IF Falls(node, other) THEN count[other] - 1 ELSE count[other]]
  /\ ready' = (ready \ {node}) \cup {other \in Nodes : Falls(node, other) /\ count[other] = 1}
  /\ UNCHANGED edges

Next == \E node \in ready : Take(node)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ edges \subseteq Nodes \X Nodes
  /\ Placed \subseteq Nodes
  /\ place \in [Placed -> Nat]
  /\ \A node \in Placed : place[node] < Cardinality(Placed)
  /\ count \in [Nodes -> Int]

Counted == \A node \in Nodes : count[node] = Cardinality(Waiting(node))

Ready == ready = {node \in Nodes \ Placed : count[node] = 0}

Ordered == \A edge \in edges : edge[2] \in Placed => edge[1] \in Placed /\ place[edge[1]] < place[edge[2]]

Inv == TypeOK /\ Counted /\ Ready /\ Ordered

(* Every nonempty set of nodes has one that no other node of the set points at. *)
IsAcyclic == \A set \in SUBSET Nodes : set # {} => \E node \in set : \A other \in set : <<other, node>> \notin edges

Correct ==
  ready = {} =>
    /\ \A node \in Nodes \ Placed : \E other \in Nodes \ Placed : <<other, node>> \in edges
    /\ IsAcyclic => Placed = Nodes

(* A graph with an order has no cycle, so topo fails for exactly the graphs with one. *)
OnlyAcyclic == Placed = Nodes => IsAcyclic
=============================================================================
