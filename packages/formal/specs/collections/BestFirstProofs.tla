--------------------------- MODULE BestFirstProofs ---------------------------
EXTENDS BestFirst, TLAPS

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. TypeOK /\ StartIsNear /\ Relaxed /\ Final
  BY StartIsNode DEF Init, TypeOK, StartIsNear, Relaxed, Final, Reached
<1>2. Witnessed
  BY DEF Init, Witnessed, Reached, IsWalkCost, IsClosed
<1> QED BY <1>1, <1>2 DEF Init, Inv

LEMMA OneStepFurther ==
  ASSUME Inv, NEW edge \in DOMAIN edges, edge[1] \in Reached
  PROVE IsWalkCost(edge[2], distance[edge[1]] + edges[edge])
<1> SUFFICES ASSUME NEW set \in SUBSET (Nodes \X Int), IsClosed(set)
             PROVE <<edge[2], distance[edge[1]] + edges[edge]>> \in set
  BY DEF IsWalkCost
<1>1. <<edge[1], distance[edge[1]]>> \in set /\ distance[edge[1]] \in Int
  BY DEF Inv, TypeOK, Witnessed, IsWalkCost
<1> QED BY <1>1 DEF IsClosed

(* The best open node has its final distance: a walk that costs less would leave the settled nodes at a better one. *)
LEMMA BestIsFinal ==
  ASSUME Inv, NEW node \in Open, IsBest(node), NEW total \in Int, IsWalkCost(node, total)
  PROVE distance[node] <= total
<1> DEFINE best == distance[node] + rest[node]
           bounded == {pair \in Nodes \X Int :
             \/ pair[1] \in settled /\ distance[pair[1]] <= pair[2]
             \/ best <= pair[2] + rest[pair[1]]}
<1>1. best \in Int /\ rest[node] \in Int /\ distance[node] \in Int /\ node \in Nodes
  BY DEF Inv, TypeOK, Open
<1>2. <<Start, 0>> \in bounded
  <2>1. Start \in Nodes /\ rest[Start] \in Int /\ distance[Start] \in Int /\ distance[Start] <= 0
    BY StartIsNode DEF Inv, TypeOK, StartIsNear
  <2>2. CASE Start \in settled
    BY <2>1, <2>2
  <2>3. CASE Start \notin settled
    <3>1. best <= distance[Start] + rest[Start]
      BY <2>3 DEF Inv, StartIsNear, IsBest, Open
    <3> QED BY <1>1, <2>1, <3>1
  <2> QED BY <2>2, <2>3
<1>3. ASSUME NEW edge \in DOMAIN edges, NEW sum \in Int, <<edge[1], sum>> \in bounded
      PROVE <<edge[2], sum + edges[edge]>> \in bounded
  <2>1. edge[1] \in Nodes /\ edge[2] \in Nodes /\ edges[edge] \in Nat
    BY DEF Inv, TypeOK
  <2>2. rest[edge[1]] \in Int /\ rest[edge[2]] \in Int /\ rest[edge[1]] <= edges[edge] + rest[edge[2]]
    BY <2>1 DEF Inv, TypeOK, IsConsistent
  <2>3. CASE edge[1] \in settled /\ distance[edge[1]] <= sum
    <3>1. edge[2] \in Reached /\ distance[edge[2]] <= distance[edge[1]] + edges[edge]
      BY <2>3 DEF Inv, Relaxed
    <3>2. distance[edge[1]] \in Int /\ distance[edge[2]] \in Int
      BY <2>3, <3>1 DEF Inv, TypeOK
    <3>3. distance[edge[2]] <= sum + edges[edge]
      BY <2>1, <2>3, <3>1, <3>2
    <3>4. CASE edge[2] \in settled
      BY <2>1, <3>3, <3>4
    <3>5. CASE edge[2] \notin settled
      <4>1. best <= distance[edge[2]] + rest[edge[2]]
        BY <3>1, <3>5 DEF IsBest, Open
      <4>2. best <= (sum + edges[edge]) + rest[edge[2]]
        BY <1>1, <2>1, <2>2, <3>2, <3>3, <4>1
      <4> QED BY <2>1, <4>2
    <3> QED BY <3>4, <3>5
  <2>4. CASE best <= sum + rest[edge[1]]
    <3>1. best <= (sum + edges[edge]) + rest[edge[2]]
      BY <1>1, <2>1, <2>2, <2>4
    <3> QED BY <2>1, <3>1
  <2> QED BY <1>3, <2>3, <2>4
<1>4. IsClosed(bounded)
  BY <1>2, <1>3 DEF IsClosed
<1>5. <<node, total>> \in bounded
  BY <1>4 DEF IsWalkCost
<1>6. node \notin settled
  BY DEF Open
<1>7. best <= total + rest[node]
  BY <1>5, <1>6
<1> QED BY <1>1, <1>7

LEMMA Preserved == Inv /\ [Next]_vars => Inv' /\ Settled
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, Inv, TypeOK, IsConsistent, StartIsNear, Witnessed, Relaxed, Final, Settled, Reached, IsWalkCost, IsClosed
<1>2. ASSUME Inv, NEW node \in Open, Settle(node) PROVE Inv' /\ Settled
  <2>1. /\ Reached' = Reached \cup Targets(node)
        /\ edges' = edges /\ rest' = rest /\ settled' = settled \cup {node}
        /\ node \in Reached /\ node \notin settled /\ node \in Nodes /\ distance[node] \in Int
    BY <1>2 DEF Settle, Reached, Open, Inv, TypeOK
  <2>2. ASSUME NEW other \in Targets(node)
        PROVE /\ Through(node, other) \in Int
              /\ other \in Nodes \ settled
              /\ other \in Reached => distance[other] \in Int
    BY <1>2, <2>1 DEF Targets, Through, Inv, TypeOK
  <2>3. ASSUME NEW other \in Reached \ Targets(node) PROVE distance'[other] = distance[other]
    BY <1>2, <2>3 DEF Settle
  <2>4. ASSUME NEW other \in Targets(node)
        PROVE distance'[other] \in Int /\ distance'[other] <= Through(node, other)
    BY <1>2, <2>2 DEF Settle
  <2>5. ASSUME NEW other \in Reached PROVE distance'[other] \in Int /\ distance'[other] <= distance[other]
    <3>1. distance[other] \in Int
      BY <1>2 DEF Inv, TypeOK
    <3>2. CASE other \in Targets(node)
      BY <1>2, <2>2, <3>1, <3>2 DEF Settle
    <3>3. CASE other \notin Targets(node)
      BY <2>3, <3>1, <3>3
    <3> QED BY <3>2, <3>3
  <2>6. TypeOK'
    <3>1. distance' \in [Reached' -> Int]
      <4>1. distance' = [other \in Reached' |-> distance'[other]]
        BY <1>2, <2>1 DEF Settle
      <4>2. \A other \in Reached' : distance'[other] \in Int
        BY <2>1, <2>4, <2>5
      <4> QED BY <4>1, <4>2
    <3>2. Targets(node) \subseteq Nodes
      BY DEF Targets
    <3> QED BY <1>2, <2>1, <3>1, <3>2 DEF Inv, TypeOK
  <2>7. IsConsistent' /\ StartIsNear'
    <3>1. distance'[Start] \in Int /\ distance'[Start] <= distance[Start] /\ distance[Start] \in Int
      BY <1>2, <2>5 DEF Inv, TypeOK, StartIsNear
    <3> QED BY <1>2, <2>1, <3>1 DEF Inv, IsConsistent, StartIsNear
  <2>8. ASSUME NEW other \in settled PROVE distance'[other] = distance[other] /\ other \in Reached
    BY <1>2, <2>2, <2>3 DEF Inv, TypeOK
  <2>9. distance'[node] = distance[node]
    <3>1. CASE node \in Targets(node)
      <4>1. <<node, node>> \in DOMAIN edges /\ edges[<<node, node>>] \in Nat
        BY <1>2, <3>1 DEF Targets, Inv, TypeOK
      <4>2. ~(Through(node, node) < distance[node])
        BY <2>1, <4>1 DEF Through
      <4> QED BY <1>2, <2>1, <4>2 DEF Settle
    <3>2. CASE node \notin Targets(node)
      BY <2>1, <2>3, <3>2
    <3> QED BY <3>1, <3>2
  <2>10. Relaxed'
    <3> SUFFICES ASSUME NEW edge \in DOMAIN edges, edge[1] \in settled \cup {node}
                 PROVE edge[2] \in Reached' /\ distance'[edge[2]] <= distance'[edge[1]] + edges[edge]
      BY <2>1 DEF Relaxed
    <3>1. edge = <<edge[1], edge[2]>> /\ edge[2] \in Nodes /\ edges[edge] \in Nat
      BY <1>2 DEF Inv, TypeOK
    <3>2. CASE edge[1] \in settled
      <4>1. edge[2] \in Reached /\ distance[edge[2]] <= distance[edge[1]] + edges[edge]
        BY <1>2, <3>2 DEF Inv, Relaxed
      <4>2. distance'[edge[1]] = distance[edge[1]] /\ distance[edge[1]] \in Int /\ distance[edge[2]] \in Int
        BY <1>2, <2>8, <3>2, <4>1 DEF Inv, TypeOK
      <4>3. distance'[edge[2]] \in Int /\ distance'[edge[2]] <= distance[edge[2]]
        BY <2>5, <4>1
      <4> QED BY <2>1, <3>1, <4>1, <4>2, <4>3
    <3>3. CASE edge[1] = node /\ edge[2] \notin settled
      <4>1. edge[2] \in Targets(node)
        BY <3>1, <3>3 DEF Targets
      <4>2. Through(node, edge[2]) = distance[node] + edges[edge]
        BY <3>1, <3>3 DEF Through
      <4> QED BY <2>1, <2>4, <2>9, <3>3, <4>1, <4>2
    <3>4. CASE edge[1] = node /\ edge[2] \in settled
      <4>1. distance[node] + edges[edge] \in Int
        BY <2>1, <3>1
      <4>2. distance[edge[2]] <= distance[node] + edges[edge]
        BY <1>2, <2>1, <3>4, <4>1, OneStepFurther DEF Inv, Final
      <4> QED BY <2>1, <2>8, <2>9, <3>4, <4>2
    <3> QED BY <3>2, <3>3, <3>4
  <2>11. Final'
    <3>1. IsBest(node)
      BY <1>2 DEF Settle
    <3> SUFFICES ASSUME NEW other \in settled \cup {node}, NEW total \in Int, IsWalkCost(other, total)
                 PROVE distance'[other] <= total
      BY <2>1 DEF Final, IsWalkCost, IsClosed
    <3>2. CASE other \in settled
      BY <1>2, <2>8, <3>2 DEF Inv, Final
    <3>3. CASE other = node
      BY <1>2, <2>9, <3>1, <3>3, BestIsFinal
    <3> QED BY <3>2, <3>3
  <2>12. ASSUME NEW other, NEW total PROVE IsWalkCost(other, total)' <=> IsWalkCost(other, total)
    BY <2>1 DEF IsWalkCost, IsClosed
  <2>13. Witnessed'
    <3> SUFFICES ASSUME NEW other \in Reached' PROVE IsWalkCost(other, distance'[other])
      BY <2>12 DEF Witnessed
    <3>1. CASE other \in Targets(node)
      <4>1. IsWalkCost(other, Through(node, other))
        BY <1>2, <2>1, <3>1, OneStepFurther DEF Targets, Through
      <4>2. distance'[other] = Through(node, other) \/ (other \in Reached /\ distance'[other] = distance[other])
        BY <1>2, <2>1, <3>1 DEF Settle
      <4> QED BY <1>2, <4>1, <4>2 DEF Inv, Witnessed
    <3>2. CASE other \notin Targets(node)
      BY <1>2, <2>1, <2>3, <3>2 DEF Inv, Witnessed
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>13, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>1 DEF Inv, Settled
<1> QED BY <1>1, <1>2 DEF Next

THEOREM Inductive == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec
=============================================================================
