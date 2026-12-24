------------------------- MODULE ShortestPathsProofs -------------------------
EXTENDS ShortestPaths, TLAPS

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. TypeOK /\ StartIsNear
  BY StartIsNode DEF Init, TypeOK, StartIsNear, Reached
<1>2. Witnessed
  BY DEF Init, Witnessed, Reached, IsWalkCost, IsClosed
<1> QED BY <1>1, <1>2 DEF Inv

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, Inv, TypeOK, Witnessed, StartIsNear, Reached, IsWalkCost, IsClosed
<1>2. ASSUME Inv, NEW edge \in DOMAIN edges, Relax(edge) PROVE Inv'
  <2>1. edge = <<edge[1], edge[2]>> /\ edge[1] \in Nodes /\ edge[2] \in Nodes /\ edges[edge] \in Int
    BY <1>2 DEF Inv, TypeOK
  <2>2. edge[1] \in Reached /\ distance[edge[1]] \in Int
    BY <1>2 DEF Relax, Improves, Inv, TypeOK
  <2>3. Reached' = Reached \cup {edge[2]} /\ edges' = edges
    BY <1>2 DEF Relax, Reached
  <2>4. TypeOK'
    BY <1>2, <2>1, <2>2, <2>3 DEF Relax, Inv, TypeOK, Reached
  <2>5. StartIsNear'
    <3>1. CASE edge[2] = Start
      BY <1>2, <2>1, <2>2, <2>3, <3>1 DEF Relax, Improves, Inv, TypeOK, StartIsNear
    <3>2. CASE edge[2] # Start
      BY <1>2, <2>3, <3>2 DEF Relax, Inv, StartIsNear
    <3> QED BY <3>1, <3>2
  <2>6. IsWalkCost(edge[2], distance[edge[1]] + edges[edge])
    <3> SUFFICES ASSUME NEW set \in SUBSET (Nodes \X Int), IsClosed(set)
                 PROVE <<edge[2], distance[edge[1]] + edges[edge]>> \in set
      BY DEF IsWalkCost
    <3>1. <<edge[1], distance[edge[1]]>> \in set
      BY <1>2, <2>2 DEF Inv, Witnessed, IsWalkCost
    <3> QED BY <2>2, <3>1 DEF IsClosed
  <2>7. ASSUME NEW node, NEW total PROVE IsWalkCost(node, total)' <=> IsWalkCost(node, total)
    BY <2>3 DEF IsWalkCost, IsClosed
  <2>8. Witnessed'
    <3> SUFFICES ASSUME NEW node \in Reached' PROVE IsWalkCost(node, distance'[node])
      BY <2>7 DEF Witnessed
    <3>1. CASE node = edge[2]
      BY <1>2, <2>6, <3>1 DEF Relax
    <3>2. CASE node # edge[2]
      BY <1>2, <2>3, <3>2 DEF Relax, Inv, Witnessed
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>4, <2>5, <2>8 DEF Inv
<1> QED BY <1>1, <1>2 DEF Next

THEOREM Inductive == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec

(* The nodes and totals that the distances bound are closed under a step. *)
THEOREM Optimal == Spec => []Shortest
<1>1. Inv => Shortest
  <2> SUFFICES ASSUME Inv, IsDone, NEW node \in Nodes, NEW total \in Int, IsWalkCost(node, total)
               PROVE node \in Reached /\ distance[node] <= total
    BY DEF Shortest
  <2> DEFINE bounded == {pair \in Nodes \X Int : pair[1] \in Reached /\ distance[pair[1]] <= pair[2]}
  <2>1. <<Start, 0>> \in bounded
    BY StartIsNode DEF Inv, StartIsNear
  <2>2. ASSUME NEW edge \in DOMAIN edges, NEW sum \in Int, <<edge[1], sum>> \in bounded
        PROVE <<edge[2], sum + edges[edge]>> \in bounded
    <3>1. edge[2] \in Nodes /\ edges[edge] \in Int
      BY DEF Inv, TypeOK
    <3>2. edge[1] \in Reached /\ distance[edge[1]] <= sum /\ distance[edge[1]] \in Int
      BY <2>2 DEF Inv, TypeOK
    <3>3. edge[2] \in Reached /\ distance[edge[2]] <= distance[edge[1]] + edges[edge]
      BY <3>1, <3>2 DEF IsDone, Improves, Inv, TypeOK
    <3>4. distance[edge[2]] \in Int
      BY <3>3 DEF Inv, TypeOK
    <3>5. distance[edge[2]] <= sum + edges[edge]
      BY <3>1, <3>2, <3>3, <3>4
    <3> QED BY <3>1, <3>3, <3>5
  <2>3. IsClosed(bounded)
    BY <2>1, <2>2 DEF IsClosed
  <2>4. <<node, total>> \in bounded
    BY <2>3 DEF IsWalkCost
  <2> QED BY <2>4
<1> QED BY <1>1, Inductive, PTL
=============================================================================
