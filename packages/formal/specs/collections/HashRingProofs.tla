--------------------------- MODULE HashRingProofs ---------------------------
EXTENDS HashRing, FiniteSetTheorems, NaturalsInduction, TLAPS

THEOREM TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY Types DEF Init, TypeOK, Weights
<1>2. TypeOK /\ [Next]_weight => TypeOK'
  BY DEF TypeOK, Weights, Next, SetWeight
<1> QED BY <1>1, <1>2, PTL DEF Spec

LEMMA HashesAreIntegers ==
  ASSUME NEW weights \in Weights, NEW node \in Nodes, NEW i \in 1..weights[node]
  PROVE  Hash[node][i] \in Int /\ i \in 1..MaxWeight /\ node \in Int
<1>1. weights[node] \in 0..MaxWeight
  BY DEF Weights
<1>2. i \in 1..MaxWeight
  BY <1>1, Types
<1> QED BY <1>2, Types

(***************************************************************************)
(* The points of different nodes are never equally close.                  *)
(***************************************************************************)
LEMMA CloserIsTotal ==
  ASSUME NEW input \in Int, NEW node \in Int, NEW hash \in Int, NEW other \in Int, NEW limit \in Int, node # other
  PROVE  Closer(input, node, hash, other, limit) \/ Closer(input, other, limit, node, hash)
BY DEF Closer, Distance

LEMMA CloserIsTransitive ==
  ASSUME NEW input \in Int,
         NEW n1 \in Int, NEW h1 \in Int, NEW n2 \in Int, NEW h2 \in Int, NEW n3 \in Int, NEW h3 \in Int,
         ~Closer(input, n2, h2, n1, h1), ~Closer(input, n3, h3, n2, h2)
  PROVE  ~Closer(input, n3, h3, n1, h1)
BY DEF Closer, Distance

LEMMA CloserIsIrreflexive ==
  ASSUME NEW input \in Int, NEW node \in Int, NEW hash \in Int
  PROVE  ~Closer(input, node, hash, node, hash)
BY DEF Closer, Distance

LEMMA CloserIsAsymmetric ==
  ASSUME NEW input \in Int, NEW node \in Int, NEW hash \in Int, NEW other \in Int, NEW limit \in Int,
         Closer(input, node, hash, other, limit)
  PROVE  ~Closer(input, other, limit, node, hash)
BY DEF Closer, Distance

THEOREM Unique ==
  ASSUME NEW weights \in Weights, NEW input \in Inputs, NEW node \in Nodes, NEW other \in Nodes,
         Owns(weights, input, node), Owns(weights, input, other)
  PROVE  node = other
<1> SUFFICES ASSUME node # other PROVE FALSE
  OBVIOUS
<1>1. PICK i \in 1..weights[node] :
        \A next \in Nodes : \A j \in 1..weights[next] : ~Closer(input, next, Hash[next][j], node, Hash[node][i])
  BY DEF Owns
<1>2. PICK k \in 1..weights[other] :
        \A next \in Nodes : \A j \in 1..weights[next] : ~Closer(input, next, Hash[next][j], other, Hash[other][k])
  BY DEF Owns
<1>3. ~Closer(input, other, Hash[other][k], node, Hash[node][i]) /\ ~Closer(input, node, Hash[node][i], other, Hash[other][k])
  BY <1>1, <1>2
<1>4. /\ Hash[node][i] \in Int /\ node \in Int
      /\ Hash[other][k] \in Int /\ other \in Int
      /\ input \in Int
  BY HashesAreIntegers, Types
<1> QED BY <1>3, <1>4, CloserIsTotal

(***************************************************************************)
(* An input that moves goes to a node that grows or leaves one that        *)
(* shrinks.                                                                *)
(***************************************************************************)
THEOREM Stable ==
  ASSUME NEW before \in Weights, NEW after \in Weights, NEW input \in Inputs, NEW node \in Nodes, NEW other \in Nodes,
         Owns(before, input, node), Owns(after, input, other), node # other,
         after[node] >= before[node], after[other] <= before[other]
  PROVE  FALSE
<1>1. PICK i \in 1..before[node] :
        \A next \in Nodes : \A j \in 1..before[next] : ~Closer(input, next, Hash[next][j], node, Hash[node][i])
  BY DEF Owns
<1>2. PICK k \in 1..after[other] :
        \A next \in Nodes : \A j \in 1..after[next] : ~Closer(input, next, Hash[next][j], other, Hash[other][k])
  BY DEF Owns
<1>3. before[node] \in Nat /\ after[node] \in Nat /\ before[other] \in Nat /\ after[other] \in Nat
  BY Types DEF Weights
<1>4. i \in 1..after[node] /\ k \in 1..before[other]
  BY <1>3
<1>5. ~Closer(input, other, Hash[other][k], node, Hash[node][i]) /\ ~Closer(input, node, Hash[node][i], other, Hash[other][k])
  BY <1>1, <1>2, <1>4
<1>6. /\ Hash[node][i] \in Int /\ node \in Int
      /\ Hash[other][k] \in Int /\ other \in Int
      /\ input \in Int
  BY HashesAreIntegers, Types
<1> QED BY <1>5, <1>6, CloserIsTotal

THEOREM Movement == Spec => OnlyItsInputsMove
<1>1. TypeOK /\ TypeOK' /\ [Next]_weight => [\A input \in Inputs, node, other \in Nodes : MovesFromOrTo(input, node, other)]_weight
  <2> SUFFICES ASSUME TypeOK, TypeOK', NEW input \in Inputs, NEW node \in Nodes, NEW other \in Nodes,
                      Owns(weight, input, node), Owns(weight, input, other)', node # other,
                      ~(weight'[node] < weight[node]), ~(weight'[other] > weight[other])
               PROVE  FALSE
    BY DEF MovesFromOrTo
  <2>1. weight \in Weights /\ weight' \in Weights
    BY DEF TypeOK
  <2>2. weight[node] \in Nat /\ weight'[node] \in Nat /\ weight[other] \in Nat /\ weight'[other] \in Nat
    BY <2>1, Types DEF Weights
  <2>3. Owns(weight', input, other)
    BY DEF Owns
  <2>4. weight'[node] >= weight[node] /\ weight'[other] <= weight[other]
    BY <2>2
  <2> QED BY <2>1, <2>3, <2>4, Stable
<1> QED BY <1>1, TypeCorrect, PTL DEF Spec, OnlyItsInputsMove

(***************************************************************************)
(* A finite ring with a point has a closest one.                           *)
(***************************************************************************)
Points(weights) == {point \in Nodes \X (1..MaxWeight) : point[2] <= weights[point[1]]}

Closest(input, points, point) ==
  \A next \in points : ~Closer(input, next[1], Hash[next[1]][next[2]], point[1], Hash[point[1]][point[2]])

LEMMA ClosestExists ==
  ASSUME NEW input \in Inputs, NEW points \in SUBSET (Nodes \X (1..MaxWeight)), IsFiniteSet(points), points # {}
  PROVE  \E point \in points : Closest(input, points, point)
<1> DEFINE All == Nodes \X (1..MaxWeight)
           P(S) == S \in SUBSET All /\ S # {} => \E point \in S : Closest(input, S, point)
<1>0. input \in Int /\ \A point \in All : point[1] \in Int /\ Hash[point[1]][point[2]] \in Int
  BY Types
<1>1. P({})
  OBVIOUS
<1>2. ASSUME NEW S \in SUBSET points, IsFiniteSet(S), P(S), NEW added \in points \ S PROVE P(S \cup {added})
  <2> SUFFICES ASSUME S \cup {added} \in SUBSET All PROVE \E point \in S \cup {added} : Closest(input, S \cup {added}, point)
    OBVIOUS
  <2>1. added \in All /\ S \in SUBSET All
    OBVIOUS
  <2>2. ~Closer(input, added[1], Hash[added[1]][added[2]], added[1], Hash[added[1]][added[2]])
    BY <1>0, <2>1, CloserIsIrreflexive
  <2>3. CASE S = {}
    BY <2>2, <2>3 DEF Closest
  <2>4. CASE S # {}
    <3>1. PICK point \in S : Closest(input, S, point)
      BY <1>2, <2>1, <2>4
    <3>2. CASE ~Closer(input, added[1], Hash[added[1]][added[2]], point[1], Hash[point[1]][point[2]])
      BY <3>1, <3>2 DEF Closest
    <3>3. CASE Closer(input, added[1], Hash[added[1]][added[2]], point[1], Hash[point[1]][point[2]])
      <4>1. ~Closer(input, point[1], Hash[point[1]][point[2]], added[1], Hash[added[1]][added[2]])
        BY <1>0, <2>1, <3>1, <3>3, CloserIsAsymmetric
      <4>2. ASSUME NEW next \in S
            PROVE  ~Closer(input, next[1], Hash[next[1]][next[2]], added[1], Hash[added[1]][added[2]])
        <5>1. ~Closer(input, next[1], Hash[next[1]][next[2]], point[1], Hash[point[1]][point[2]])
          BY <3>1 DEF Closest
        <5>2. next \in All /\ point \in All
          BY <2>1, <3>1
        <5>3. /\ next[1] \in Int /\ Hash[next[1]][next[2]] \in Int
              /\ point[1] \in Int /\ Hash[point[1]][point[2]] \in Int
              /\ added[1] \in Int /\ Hash[added[1]][added[2]] \in Int
              /\ input \in Int
          BY <1>0, <2>1, <5>2
        <5>4. \A n1, h1, n2, h2, n3, h3 \in Int :
                ~Closer(input, n2, h2, n1, h1) /\ ~Closer(input, n3, h3, n2, h2) => ~Closer(input, n3, h3, n1, h1)
          BY <5>3, CloserIsTransitive
        <5> HIDE DEF All
        <5> QED BY ONLY <4>1, <5>1, <5>3, <5>4
      <4> QED BY <2>2, <4>2 DEF Closest
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>3, <2>4
<1> HIDE DEF P
<1>3. P(points)
  BY <1>1, <1>2, FS_Induction, IsaM("blast")
<1> QED BY <1>3 DEF P

THEOREM Exists ==
  ASSUME IsFiniteSet(Nodes), NEW weights \in Weights, NEW input \in Inputs, NEW some \in Nodes, weights[some] > 0
  PROVE  \E node \in Nodes : Owns(weights, input, node)
<1>1. \A node \in Nodes : weights[node] \in Nat /\ weights[node] <= MaxWeight /\ MaxWeight \in Nat
  BY Types DEF Weights
<1>2. <<some, 1>> \in Points(weights)
  BY <1>1 DEF Points
<1>3. IsFiniteSet(Nodes \X (1..MaxWeight))
  BY Types, FS_Interval, FS_Product
<1>4. IsFiniteSet(Points(weights)) /\ Points(weights) \in SUBSET (Nodes \X (1..MaxWeight))
  BY <1>3, FS_Subset DEF Points
<1>5. PICK point \in Points(weights) : Closest(input, Points(weights), point)
  BY <1>2, <1>4, ClosestExists
<1>6. point[1] \in Nodes /\ point[2] \in 1..weights[point[1]]
  BY <1>1 DEF Points
<1>7. ASSUME NEW other \in Nodes, NEW j \in 1..weights[other]
      PROVE  ~Closer(input, other, Hash[other][j], point[1], Hash[point[1]][point[2]])
  <2>1. <<other, j>> \in Points(weights)
    BY <1>1 DEF Points
  <2> QED BY <1>5, <2>1 DEF Closest
<1> QED BY <1>6, <1>7 DEF Owns

THEOREM Safety ==
  ASSUME IsFiniteSet(Nodes)
  PROVE  Spec => []OneOwner /\ []HasOwner
<1>1. TypeOK => OneOwner
  BY Unique DEF TypeOK, OneOwner
<1>2. TypeOK => HasOwner
  BY Exists DEF TypeOK, HasOwner
<1> QED BY <1>1, <1>2, TypeCorrect, PTL
=============================================================================
