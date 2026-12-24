----------------------------- MODULE KahnProofs -----------------------------
EXTENDS Kahn, FiniteSetTheorems, NaturalsInduction, TLAPS

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. Placed = {} /\ edges \subseteq Nodes \X Nodes
  BY DEF Init, Placed
<1>2. ASSUME NEW node \in Nodes
      PROVE count[node] = Cardinality(Waiting(node)) /\ count[node] \in Int
  <2>1. Waiting(node) = {other \in Nodes : <<other, node>> \in edges} /\ IsFiniteSet(Waiting(node))
    BY <1>1, NodesFinite, FS_Subset DEF Waiting
  <2> QED BY <2>1, FS_CardinalityType DEF Init
<1>3. count = [node \in Nodes |-> count[node]]
  BY DEF Init
<1> QED BY <1>1, <1>2, <1>3 DEF Init, Inv, TypeOK, Counted, Ready, Ordered, Placed

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, Inv, TypeOK, Counted, Ready, Ordered, Placed, Waiting
<1>2. ASSUME Inv, NEW node \in ready, Take(node) PROVE Inv'
  <2>1. node \in Nodes /\ node \notin Placed /\ count[node] = 0
    BY <1>2 DEF Inv, Ready
  <2>2. Placed' = Placed \cup {node} /\ edges' = edges
    BY <1>2 DEF Take, Placed
  <2>3. /\ IsFiniteSet(Placed) /\ Cardinality(Placed) \in Nat
        /\ Cardinality(Placed') = Cardinality(Placed) + 1
    BY <1>2, <2>1, <2>2, NodesFinite, FS_Subset, FS_AddElement, FS_CardinalityType DEF Inv, TypeOK
  <2>4. place'[node] = Cardinality(Placed) /\ \A other \in Placed : place'[other] = place[other]
    BY <1>2, <2>1 DEF Take
  <2>5. TypeOK'
    <3>1. place' = [other \in Placed' |-> place'[other]]
      BY <1>2, <2>2 DEF Take
    <3>2. ASSUME NEW other \in Placed' PROVE place'[other] \in Nat /\ place'[other] < Cardinality(Placed')
      BY <1>2, <2>2, <2>3, <2>4 DEF Inv, TypeOK
    <3>3. count' \in [Nodes -> Int]
      BY <1>2 DEF Take, Inv, TypeOK
    <3> QED BY <1>2, <2>1, <2>2, <3>1, <3>2, <3>3 DEF Inv, TypeOK
  <2>6. Counted'
    <3> SUFFICES ASSUME NEW other \in Nodes PROVE count'[other] = Cardinality(Waiting(other)')
      BY DEF Counted
    <3>1. IsFiniteSet(Waiting(other)) /\ Cardinality(Waiting(other)) \in Nat /\ count[other] = Cardinality(Waiting(other))
      BY <1>2, NodesFinite, FS_Subset, FS_CardinalityType DEF Waiting, Inv, Counted
    <3>2. Waiting(other)' = Waiting(other) \ {node}
      BY <2>2 DEF Waiting
    <3>3. CASE Falls(node, other)
      <4>1. node \in Waiting(other)
        BY <2>1, <3>3 DEF Falls, Waiting
      <4>2. Cardinality(Waiting(other) \ {node}) = Cardinality(Waiting(other)) - 1
        BY <3>1, <4>1, FS_RemoveElement
      <4> QED BY <1>2, <3>1, <3>2, <3>3, <4>2 DEF Take
    <3>4. CASE ~Falls(node, other)
      <4>1. Waiting(other) \ {node} = Waiting(other)
        BY <3>4 DEF Falls, Waiting
      <4> QED BY <1>2, <3>1, <3>2, <3>4, <4>1 DEF Take
    <3> QED BY <3>3, <3>4
  <2>7. ASSUME NEW other \in Placed PROVE ~Falls(node, other)
    BY <1>2, <2>1, <2>7 DEF Falls, Inv, Ordered
  <2>8. ~Falls(node, node)
    <3>1. CASE Falls(node, node)
      <4>1. node \in Waiting(node) /\ IsFiniteSet(Waiting(node))
        BY <2>1, <3>1, NodesFinite, FS_Subset DEF Falls, Waiting
      <4>2. Cardinality(Waiting(node)) = 0
        BY <1>2, <2>1 DEF Inv, Counted
      <4> QED BY <4>1, <4>2, FS_EmptySet
    <3> QED BY <3>1
  <2>9. Ready'
    <3>1. ASSUME NEW other \in Nodes, Falls(node, other) PROVE count[other] # 0
      <4>1. node \in Waiting(other) /\ IsFiniteSet(Waiting(other))
        BY <2>1, <3>1, NodesFinite, FS_Subset DEF Falls, Waiting
      <4> QED BY <1>2, <4>1, FS_EmptySet DEF Inv, Counted
    <3>2. ASSUME NEW other \in Nodes PROVE other \in ready' <=> other \notin Placed' /\ count'[other] = 0
      <4>1. count[other] \in Int /\ (other \in ready <=> other \notin Placed /\ count[other] = 0)
        BY <1>2 DEF Inv, TypeOK, Ready
      <4>2. CASE Falls(node, other)
        <5>1. other \notin Placed' /\ count[other] # 0 /\ count'[other] = count[other] - 1
          BY <1>2, <2>2, <2>7, <2>8, <3>1, <4>2 DEF Take
        <5>2. other \in ready' <=> count[other] = 1
          BY <1>2, <4>1, <4>2, <5>1 DEF Take
        <5> QED BY <4>1, <5>1, <5>2
      <4>3. CASE ~Falls(node, other)
        BY <1>2, <2>2, <4>1, <4>3 DEF Take
      <4> QED BY <4>2, <4>3
    <3>3. ready' \subseteq Nodes
      BY <1>2 DEF Take, Inv, Ready
    <3> QED BY <3>2, <3>3 DEF Ready
  <2>10. Ordered'
    <3> SUFFICES ASSUME NEW edge \in edges, edge[2] \in Placed \cup {node}
                 PROVE edge[1] \in Placed' /\ place'[edge[1]] < place'[edge[2]]
      BY <2>2 DEF Ordered
    <3>1. edge = <<edge[1], edge[2]>> /\ edge[1] \in Nodes
      BY <1>2 DEF Inv, TypeOK
    <3>2. CASE edge[2] \in Placed
      BY <1>2, <2>2, <2>4, <3>2 DEF Inv, Ordered
    <3>3. CASE edge[2] = node
      <4>1. Waiting(node) = {}
        BY <1>2, <2>1, NodesFinite, FS_Subset, FS_EmptySet DEF Inv, Counted, Waiting
      <4>2. edge[1] \in Placed
        BY <3>1, <3>3, <4>1 DEF Waiting
      <4> QED BY <1>2, <2>2, <2>4, <3>3, <4>2 DEF Inv, TypeOK
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>5, <2>6, <2>9, <2>10 DEF Inv
<1> QED BY <1>1, <1>2 DEF Next

THEOREM Inductive == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec

THEOREM Correctness == Spec => []Correct
<1>1. Inv => Correct
  <2> SUFFICES ASSUME Inv, ready = {} PROVE Correct
    BY DEF Correct
  <2>1. ASSUME NEW node \in Nodes \ Placed PROVE \E other \in Nodes \ Placed : <<other, node>> \in edges
    <3>1. Cardinality(Waiting(node)) # 0
      BY DEF Inv, Ready, Counted
    <3>2. Waiting(node) # {}
      BY <3>1, FS_EmptySet
    <3> QED BY <3>2 DEF Waiting
  <2> QED BY <2>1 DEF Correct, IsAcyclic, Inv, TypeOK
<1> QED BY <1>1, Inductive, PTL

THEOREM Exactness == Spec => []OnlyAcyclic
<1>1. Inv => OnlyAcyclic
  <2> SUFFICES ASSUME Inv, Placed = Nodes, NEW set \in SUBSET Nodes, set # {}
               PROVE \E node \in set : \A other \in set : <<other, node>> \notin edges
    BY DEF OnlyAcyclic, IsAcyclic
  <2> DEFINE P(n) == \E node \in set : place[node] = n
  <2>1. PICK first \in Nat : P(first) /\ \A n \in 0..(first - 1) : ~P(n)
    <3>1. PICK node : node \in set
      OBVIOUS
    <3>2. place[node] \in Nat /\ P(place[node])
      BY <3>1 DEF Inv, TypeOK
    <3> HIDE DEF P
    <3> QED BY <3>2, SmallestNatural, Isa
  <2>2. PICK node \in set : place[node] = first
    BY <2>1
  <2>3. ASSUME NEW other \in set, <<other, node>> \in edges PROVE FALSE
    <3>1. place[other] \in Nat /\ place[other] < place[node]
      BY <2>3 DEF Inv, TypeOK, Ordered
    <3> QED BY <2>1, <2>2, <3>1
  <2> QED BY <2>3
<1> QED BY <1>1, Inductive, PTL
=============================================================================
