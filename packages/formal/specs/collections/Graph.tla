-------------------------------- MODULE Graph --------------------------------
(***************************************************************************)
(* effect/Graph.  The structure of a graph under mutation.  An edge keeps  *)
(* its endpoints, and both are nodes of the graph.  Indexes only grow, so  *)
(* the index of a node or an edge that is gone never comes back.           *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS MaxNodes, MaxEdges

VARIABLES nodes, edges, nextNode, nextEdge

vars == <<nodes, edges, nextNode, nextEdge>>

Edges == DOMAIN edges

Restrict(kept) == [edge \in kept |-> edges[edge]]

Init ==
  /\ nodes = {}
  /\ edges = [edge \in {} |-> <<0, 0>>]
  /\ nextNode = 0
  /\ nextEdge = 0

AddNode ==
  /\ nextNode < MaxNodes
  /\ nodes' = nodes \cup {nextNode}
  /\ nextNode' = nextNode + 1
  /\ UNCHANGED <<edges, nextEdge>>

AddEdge(source, target) ==
  /\ nextEdge < MaxEdges
  /\ edges' = [edge \in Edges \cup {nextEdge} |-> IF edge = nextEdge THEN <<source, target>> ELSE edges[edge]]
  /\ nextEdge' = nextEdge + 1
  /\ UNCHANGED <<nodes, nextNode>>

Touches(edge, node) == edges[edge][1] = node \/ edges[edge][2] = node

RemoveNode(node) ==
  /\ nodes' = nodes \ {node}
  /\ edges' = Restrict({edge \in Edges : ~Touches(edge, node)})
  /\ UNCHANGED <<nextNode, nextEdge>>

RemoveEdge(edge) ==
  /\ edges' = Restrict(Edges \ {edge})
  /\ UNCHANGED <<nodes, nextNode, nextEdge>>

Reverse ==
  /\ edges' = [edge \in Edges |-> <<edges[edge][2], edges[edge][1]>>]
  /\ UNCHANGED <<nodes, nextNode, nextEdge>>

Next ==
  \/ AddNode
  \/ \E source, target \in nodes : AddEdge(source, target)
  \/ \E node \in nodes : RemoveNode(node)
  \/ \E edge \in Edges : RemoveEdge(edge)
  \/ Reverse

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ nextNode \in Nat
  /\ nextEdge \in Nat
  /\ nodes \subseteq 0..(nextNode - 1)
  /\ Edges \subseteq 0..(nextEdge - 1)

NoDanglingEdge == edges \in [Edges -> nodes \X nodes]

Inv == TypeOK /\ NoDanglingEdge

(* What appears in a step has an index that the graph never had. *)
FreshIndexes ==
  /\ \A node \in nodes' \ nodes : node = nextNode /\ nextNode' = nextNode + 1
  /\ \A edge \in DOMAIN edges' \ Edges : edge = nextEdge /\ nextEdge' = nextEdge + 1
=============================================================================
