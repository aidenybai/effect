------------------------ MODULE AtomRegistryProofs ------------------------
EXTENDS AtomRegistry, TLAPS

THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Fresh, Cached
<1>2. Inv /\ [Next]_value => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_value PROVE Inv'
    OBVIOUS
  <2> USE GraphType DEF Inv, TypeOK
  <2>1. ASSUME NEW run \in SUBSET Nodes, NEW next \in Cached, Update(run, next)
        PROVE Inv'
    <3>1. DOMAIN next \subseteq Nodes /\ value' \in Cached
      BY <2>1 DEF Update, Cached
    <3>2. ASSUME NEW n \in DOMAIN next, n \notin Sources
          PROVE next[n] = Compute(n, Inputs(n, next))
      <4>1. CASE n \in run
        BY <2>1, <3>2, <4>1 DEF Update
      <4>2. CASE n \notin run
        <5>1. n \in DOMAIN value /\ next[n] = value[n]
          BY <2>1, <3>2, <4>2 DEF Update
        <5>2. \A p \in Parents[n] : next[p] = value[p]
          BY <2>1, <3>2, <4>2 DEF Update
        <5>3. Inputs(n, next) = Inputs(n, value)
          BY <5>2 DEF Inputs
        <5> QED BY <5>1, <5>3, <3>2 DEF Fresh
      <4> QED BY <4>1, <4>2
    <3> QED BY <2>1, <3>1, <3>2 DEF Fresh, Update
  <2>2. ASSUME NEW removed \in SUBSET Nodes, Dispose(removed) PROVE Inv'
    <3> DEFINE next == [n \in DOMAIN value \ removed |-> value[n]]
    <3>1. DOMAIN value \in SUBSET Nodes /\ value \in [DOMAIN value -> Values]
      BY DEF Cached
    <3>2. value' = next /\ next \in [DOMAIN value \ removed -> Values]
      BY <2>2, <3>1 DEF Dispose
    <3>3. TypeOK'
      BY <3>1, <3>2 DEF Cached
    <3>4. ASSUME NEW n \in DOMAIN next
          PROVE Parents[n] \subseteq DOMAIN next /\ Inputs(n, next) = Inputs(n, value)
      BY <2>2, <3>1, <3>4 DEF Dispose, Fresh, Inputs
    <3> QED BY <3>2, <3>3, <3>4 DEF Fresh
  <2>3. CASE UNCHANGED value
    BY <2>3 DEF Fresh, Inputs
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec
=============================================================================
