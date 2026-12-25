---------------------------- MODULE SearchProofs ----------------------------
EXTENDS Search, Naturals, NaturalsInduction, FiniteSetTheorems, TLAPS

LEMMA Initial == Init => Inv
BY NodesFinite DEF Init, Inv, TypeOK, Expanded, Reachable, IsClosed

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, Inv, TypeOK, Expanded, Neighbors, Reachable, IsClosed
<1>2. CASE Next
  <2> SUFFICES ASSUME Inv, NEW node \in frontier, Visit(node) PROVE Inv'
    BY <1>2 DEF Next
  <2>1. Start \in seen' /\ TypeOK' /\ Expanded'
    BY DEF Inv, TypeOK, Expanded, Visit, Neighbors
  <2>2. ASSUME NEW other \in Neighbors(node) PROVE other \in Reachable
    BY NodesFinite DEF Inv, TypeOK, Reachable, IsClosed, Neighbors
  <2>3. Reachable' = Reachable
    BY DEF Reachable, IsClosed, Visit
  <2> QED BY <2>1, <2>2, <2>3 DEF Inv, Visit
<1> QED BY <1>1, <1>2

THEOREM Inductive == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec

THEOREM Correctness == Spec => []Correct
<1>1. Inv => Correct
  <2> SUFFICES ASSUME Inv, frontier = {} PROVE Reachable \subseteq seen
    BY DEF Correct, Inv
  <2>1. IsClosed(seen)
    <3>1. ASSUME NEW edge \in edges, edge[1] \in seen PROVE edge[2] \in seen
      <4>1. edge = <<edge[1], edge[2]>> /\ edge[2] \in Nodes
        BY DEF Inv, TypeOK
      <4>2. edge[2] \in Neighbors(edge[1])
        BY <4>1 DEF Neighbors
      <4> QED BY <3>1, <4>2 DEF Inv, Expanded
    <3> QED BY <3>1 DEF Inv, IsClosed
  <2> QED BY <2>1 DEF Inv, TypeOK, Reachable
<1> QED BY <1>1, Inductive, PTL

(* A visit takes one node off the frontier or sees more nodes, so this falls. *)
Measure == 2 * Cardinality(Nodes \ seen) + Cardinality(frontier)

AtMost(n) == Inv /\ Measure <= n

LEMMA MeasureType == Inv => Measure \in Nat /\ IsFiniteSet(frontier) /\ (Measure = 0 => frontier = {})
<1> SUFFICES ASSUME Inv PROVE Measure \in Nat /\ IsFiniteSet(frontier) /\ (Measure = 0 => frontier = {})
  OBVIOUS
<1>1. IsFiniteSet(frontier) /\ IsFiniteSet(Nodes \ seen)
  BY NodesFinite, FS_Subset DEF Inv, TypeOK
<1>2. Cardinality(frontier) \in Nat /\ Cardinality(Nodes \ seen) \in Nat
  BY <1>1, FS_CardinalityType
<1> QED BY <1>1, <1>2, FS_EmptySet DEF Measure

IsMeasured == Measure \in Nat

LEMMA MeasureNat == Inv => IsMeasured
BY MeasureType DEF IsMeasured

LEMMA MeasureNatNext == Inv' => IsMeasured'
BY MeasureNat, PTL

LEMMA MeasureFalls == ASSUME Inv, NEW node \in frontier, Visit(node) PROVE Measure' < Measure
<1> DEFINE fresh == Neighbors(node) \ seen
           rest == frontier \ {node}
<1>1. IsFiniteSet(frontier) /\ IsFiniteSet(Nodes \ seen) /\ IsFiniteSet(fresh) /\ IsFiniteSet(rest)
  BY NodesFinite, FS_Subset DEF Inv, TypeOK, Neighbors
<1>2. Cardinality(rest) = Cardinality(frontier) - 1
  BY <1>1, FS_RemoveElement
<1>3. frontier' = rest \cup fresh /\ rest \cap fresh = {}
  BY DEF Visit, Inv, TypeOK
<1>4. Cardinality(frontier') = Cardinality(rest) + Cardinality(fresh)
  <2>1. Cardinality(rest \cap fresh) = 0
    BY <1>3, FS_EmptySet
  <2>2. Cardinality(rest \cup fresh) = Cardinality(rest) + Cardinality(fresh) - Cardinality(rest \cap fresh)
    BY <1>1, FS_Union
  <2>3. Cardinality(rest) \in Nat /\ Cardinality(fresh) \in Nat
    BY <1>1, FS_CardinalityType
  <2> HIDE DEF fresh, rest
  <2> QED BY <2>1, <2>2, <2>3, <1>3
<1>5. Nodes \ seen' = (Nodes \ seen) \ fresh /\ fresh \subseteq Nodes \ seen
  BY DEF Visit, Neighbors
<1>6. Cardinality(Nodes \ seen') = Cardinality(Nodes \ seen) - Cardinality(fresh)
  <2>1. (Nodes \ seen) \cap fresh = fresh
    BY <1>5
  <2>2. Cardinality((Nodes \ seen) \ fresh) = Cardinality(Nodes \ seen) - Cardinality((Nodes \ seen) \cap fresh)
    BY <1>1, FS_Difference
  <2> QED BY <2>1, <2>2, <1>5
<1>7. /\ Cardinality(frontier) \in Nat
      /\ Cardinality(Nodes \ seen) \in Nat
      /\ Cardinality(fresh) \in Nat
      /\ Cardinality(rest) \in Nat
  BY <1>1, FS_CardinalityType
<1>8. Measure' = 2 * Cardinality(Nodes \ seen') + Cardinality(frontier')
  BY DEF Measure
<1> HIDE DEF fresh, rest
<1> QED BY <1>2, <1>4, <1>6, <1>7, <1>8 DEF Measure

THEOREM Termination == Spec => Ends
<1> DEFINE P(n) == Spec => (AtMost(n) ~> frontier = {})
<1>1. P(0)
  <2>1. AtMost(0) => frontier = {}
    BY MeasureType DEF AtMost
  <2> QED BY <2>1, PTL
<1>2. ASSUME NEW n, n \in Nat PROVE P(n) => P(n + 1)
  <2>1. AtMost(n + 1) /\ [Next]_vars => AtMost(n + 1)'
    <3>1. CASE UNCHANGED vars
      BY <3>1, Preserved DEF vars, AtMost, Measure
    <3>2. CASE Next
      <4> SUFFICES ASSUME AtMost(n + 1), NEW node \in frontier, Visit(node) PROVE AtMost(n + 1)'
        BY <3>2 DEF Next
      <4>1. Inv' /\ Measure' < Measure
        BY Preserved, MeasureFalls DEF AtMost, Next
      <4>2. Measure \in Nat /\ Measure' \in Nat
        BY <4>1, MeasureNat, MeasureNatNext DEF AtMost, IsMeasured
      <4> QED BY <1>2, <4>1, <4>2 DEF AtMost
    <3> QED BY <3>1, <3>2
  <2>2. AtMost(n + 1) /\ <<Next>>_vars => AtMost(n)'
    <3> SUFFICES ASSUME AtMost(n + 1), NEW node \in frontier, Visit(node) PROVE AtMost(n)'
      BY DEF Next
    <3>1. Inv' /\ Measure' < Measure
      BY Preserved, MeasureFalls DEF AtMost, Next
    <3>2. Measure \in Nat /\ Measure' \in Nat
      BY <3>1, MeasureNat, MeasureNatNext DEF AtMost, IsMeasured
    <3> QED BY <1>2, <3>1, <3>2 DEF AtMost
  <2>3. AtMost(n + 1) => frontier = {} \/ ENABLED <<Next>>_vars
    <3> SUFFICES ASSUME AtMost(n + 1), NEW node \in frontier PROVE ENABLED <<Next>>_vars
      OBVIOUS
    <3>1. node \notin (frontier \ {node}) \cup (Neighbors(node) \ seen)
      BY DEF AtMost, Inv, TypeOK
    <3> QED BY <3>1, ExpandENABLED DEF Next, Visit, vars
  <2>4. Spec => (AtMost(n + 1) ~> AtMost(n) \/ frontier = {})
    BY <2>1, <2>2, <2>3, PTL DEF Spec
  <2> QED BY <2>4, PTL
<1>3. \A n \in Nat : P(n)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, NatInduction, Isa
<1>4. PICK n : n \in Nat /\ (Init => AtMost(n))
  <2>1. CASE Init
    BY <2>1, Initial, MeasureType DEF AtMost
  <2>2. CASE ~Init
    BY <2>2, 0 \in Nat
  <2> QED BY <2>1, <2>2
<1>5. Spec => (AtMost(n) ~> frontier = {})
  BY <1>3, <1>4
<1> QED BY <1>4, <1>5, PTL DEF Spec, Ends
=============================================================================
