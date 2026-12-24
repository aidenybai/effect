------------------------------ MODULE HashRing ------------------------------
(***************************************************************************)
(* A node with weight n has the points 1..n on a ring of hashes, and an    *)
(* input belongs to the node with the closest point.  So an input moves    *)
(* only to a node whose weight grows and away from one whose weight        *)
(* shrinks, and all other inputs stay.                                     *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Nodes, MaxWeight, Hash, Inputs

ASSUME Types ==
  /\ Nodes \subseteq Int
  /\ MaxWeight \in Nat
  /\ Hash \in [Nodes -> [1..MaxWeight -> Int]]
  /\ Inputs \subseteq Int

(* The number of points of each node: 0 for a node that isn't in the ring. *)
VARIABLE weight

Weights == [Nodes -> 0..MaxWeight]

Distance(input, hash) == IF hash >= input THEN hash - input ELSE input - hash

(***************************************************************************)
(* The higher of two hashes at the same distance wins.  Points with the    *)
(* same hash are sorted by node, and the search meets them from one side   *)
(* or from the other.                                                      *)
(***************************************************************************)
Closer(input, node, hash, other, limit) ==
  \/ Distance(input, hash) < Distance(input, limit)
  \/ /\ Distance(input, hash) = Distance(input, limit)
     /\ \/ hash > limit
        \/ hash = limit /\ hash >= input /\ node < other
        \/ hash = limit /\ hash < input /\ node > other

Owns(weights, input, node) ==
  \E i \in 1..weights[node] :
    \A other \in Nodes : \A j \in 1..weights[other] :
      ~Closer(input, other, Hash[other][j], node, Hash[node][i])

Init == weight = [node \in Nodes |-> 0]

SetWeight(node, points) == weight' = [weight EXCEPT ![node] = points]

Next == \E node \in Nodes, points \in 0..MaxWeight : SetWeight(node, points)

Spec == Init /\ [][Next]_weight

TypeOK == weight \in Weights

OneOwner ==
  \A input \in Inputs, node, other \in Nodes : Owns(weight, input, node) /\ Owns(weight, input, other) => node = other

(* An input without an owner means that the ring is empty. *)
HasOwner == \A input \in Inputs : (\E node \in Nodes : weight[node] > 0) => \E node \in Nodes : Owns(weight, input, node)

MovesFromOrTo(input, node, other) ==
  Owns(weight, input, node) /\ Owns(weight, input, other)' /\ node # other
    => weight'[node] < weight[node] \/ weight'[other] > weight[other]

(* Only one node changes at a time, so only its inputs move. *)
OnlyItsInputsMove == [][\A input \in Inputs, node, other \in Nodes : MovesFromOrTo(input, node, other)]_weight

(* For TLC: small hashes with collisions. *)
SmallHash == <<<<1, 4>>, <<4, 2>>, <<3, 4>>>>
=============================================================================
