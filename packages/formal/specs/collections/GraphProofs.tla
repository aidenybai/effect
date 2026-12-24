----------------------------- MODULE GraphProofs -----------------------------
EXTENDS Graph, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, NoDanglingEdge, Edges
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK, NoDanglingEdge, Edges
  <2>1. ASSUME AddNode PROVE Inv'
    <3>1. nodes \subseteq nodes' /\ edges' = edges
      BY <2>1 DEF AddNode
    <3>2. nodes' \subseteq 0..(nextNode' - 1) /\ nextNode' \in Nat
      BY <2>1 DEF AddNode
    <3> QED BY <2>1, <3>1, <3>2 DEF AddNode
  <2>2. ASSUME NEW source \in nodes, NEW target \in nodes, AddEdge(source, target) PROVE Inv'
    <3>1. DOMAIN edges' = DOMAIN edges \cup {nextEdge} /\ nextEdge' = nextEdge + 1 /\ nodes' = nodes /\ nextNode' = nextNode
      BY <2>2 DEF AddEdge
    <3>2. \A edge \in DOMAIN edges' : edges'[edge] \in nodes \X nodes
      BY <2>2 DEF AddEdge
    <3>3. edges' = [edge \in DOMAIN edges' |-> edges'[edge]]
      BY <2>2 DEF AddEdge
    <3>4. DOMAIN edges' \subseteq 0..(nextEdge' - 1)
      BY <3>1
    <3> QED BY <3>1, <3>2, <3>3, <3>4
  <2>3. ASSUME NEW node \in nodes, RemoveNode(node) PROVE Inv'
    <3>1. DOMAIN edges' = {edge \in DOMAIN edges : ~Touches(edge, node)} /\ nodes' = nodes \ {node}
          /\ nextNode' = nextNode /\ nextEdge' = nextEdge
      BY <2>3 DEF RemoveNode, Restrict
    <3>2. ASSUME NEW edge \in DOMAIN edges' PROVE edges'[edge] \in nodes' \X nodes'
      <4>1. edges'[edge] = edges[edge] /\ edges[edge] \in nodes \X nodes /\ ~Touches(edge, node)
        BY <2>3, <3>1, <3>2 DEF RemoveNode, Restrict
      <4> QED BY <3>1, <4>1 DEF Touches
    <3>3. edges' = [edge \in DOMAIN edges' |-> edges'[edge]]
      BY <2>3 DEF RemoveNode, Restrict
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. ASSUME NEW gone \in Edges, RemoveEdge(gone) PROVE Inv'
    <3>1. DOMAIN edges' = DOMAIN edges \ {gone} /\ nodes' = nodes /\ nextNode' = nextNode /\ nextEdge' = nextEdge
      BY <2>4 DEF RemoveEdge, Restrict
    <3>2. \A edge \in DOMAIN edges' : edges'[edge] \in nodes \X nodes
      BY <2>4, <3>1 DEF RemoveEdge, Restrict
    <3>3. edges' = [edge \in DOMAIN edges' |-> edges'[edge]]
      BY <2>4 DEF RemoveEdge, Restrict
    <3> QED BY <3>1, <3>2, <3>3
  <2>5. ASSUME Reverse PROVE Inv'
    <3>1. DOMAIN edges' = DOMAIN edges /\ nodes' = nodes /\ nextNode' = nextNode /\ nextEdge' = nextEdge
      BY <2>5 DEF Reverse
    <3>2. \A edge \in DOMAIN edges' : edges'[edge] \in nodes \X nodes
      BY <2>5, <3>1 DEF Reverse
    <3>3. edges' = [edge \in DOMAIN edges' |-> edges'[edge]]
      BY <2>5 DEF Reverse
    <3> QED BY <3>1, <3>2, <3>3
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Indexes == Spec => [][FreshIndexes]_vars
<1>1. Inv /\ [Next]_vars => [FreshIndexes]_vars
  <2> SUFFICES ASSUME Inv, Next PROVE FreshIndexes
    OBVIOUS
  <2> USE DEF FreshIndexes, Edges
  <2>1. ASSUME AddNode PROVE FreshIndexes
    BY <2>1 DEF AddNode
  <2>2. ASSUME NEW source \in nodes, NEW target \in nodes, AddEdge(source, target) PROVE FreshIndexes
    BY <2>2 DEF AddEdge
  <2>3. ASSUME NEW node \in nodes, RemoveNode(node) PROVE FreshIndexes
    BY <2>3 DEF RemoveNode, Restrict
  <2>4. ASSUME NEW gone \in Edges, RemoveEdge(gone) PROVE FreshIndexes
    BY <2>4 DEF RemoveEdge, Restrict
  <2>5. ASSUME Reverse PROVE FreshIndexes
    BY <2>5 DEF Reverse
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1> QED BY <1>1, Inductive, PTL DEF Spec

(* Two reversals give back the edges. *)
THEOREM ReverseTwice ==
  ASSUME NEW S, NEW D, NEW e \in [D -> S \X S],
         NEW once, once = [edge \in D |-> <<e[edge][2], e[edge][1]>>]
  PROVE  [edge \in D |-> <<once[edge][2], once[edge][1]>>] = e
<1>1. \A edge \in D : <<once[edge][2], once[edge][1]>> = e[edge]
  OBVIOUS
<1> QED BY <1>1
=============================================================================
