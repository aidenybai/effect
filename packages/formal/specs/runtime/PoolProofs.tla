----------------------------- MODULE PoolProofs ------------------------------
EXTENDS Pool, FiniteSetTheorems, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE CountNat DEF Inv, TypeOK, InOrder, Complete, Items
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW concurrency \in 1..(Count + 1), Start(concurrency) PROVE Inv'
    <3>1. next = 0 /\ next' \in 0..Count
      BY <2>1 DEF Start
    <3>2. done = {} /\ done' = {} /\ running' = 0..(next' - 1)
      BY <2>1, <3>1 DEF Start
    <3>3. TypeOK' /\ InOrder'
      BY <2>1, <3>1, <3>2 DEF Start
    <3>4. ASSUME returned' PROVE running' = {} /\ done' = Items
      <4>1. running' = {}
        BY <2>1, <3>4 DEF Start
      <4>2. next' = 0
        <5>1. next' > 0 => 0 \in running'
          BY <3>1, <3>2
        <5> QED BY <4>1, <5>1, <3>1
      <4>3. Count = 0
        BY <2>1, <4>2 DEF Start
      <4> QED BY <4>1, <4>3, <3>2
    <3> QED BY <3>3, <3>4 DEF Complete
  <2>2. ASSUME NEW to \in 0..Count, NEW ended \in SUBSET Items, NEW fails \in BOOLEAN,
               Step(to, ended, fails)
        PROVE Inv'
    <3>1. TypeOK'
      BY <2>2 DEF Step
    <3>2. (running \cup next..(to - 1)) \cap done = {}
      BY <2>2 DEF Step
    <3>3. running \cup next..(to - 1) \cup done = 0..(to - 1)
      BY <2>2 DEF Step
    <3>4. InOrder'
      BY <2>2, <3>2, <3>3 DEF Step
    <3>5. ASSUME returned' PROVE running' = {} /\ (failed' \/ done' = Items)
      <4>1. running' = {}
        BY <2>2, <3>5 DEF Step
      <4>2. CASE to = Count
        BY <2>2, <3>4, <4>1, <4>2 DEF Step
      <4>3. CASE ~failed' /\ Cardinality(running') = limit
        BY <2>2, <4>1, <4>3, FS_EmptySet DEF Step
      <4> QED BY <2>2, <4>1, <4>2, <4>3 DEF Step
    <3> QED BY <3>1, <3>4, <3>5
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Bounded == Spec => []NeverTooMany
<1>1. Init => NeverTooMany
  BY FS_EmptySet DEF Init, NeverTooMany
<1>2. NeverTooMany /\ Inv /\ [Next]_vars => NeverTooMany'
  <2> SUFFICES ASSUME NeverTooMany, Inv, [Next]_vars PROVE NeverTooMany'
    OBVIOUS
  <2>1. ASSUME NEW concurrency \in 1..(Count + 1), Start(concurrency) PROVE NeverTooMany'
    <3>1. next' \in Nat /\ next' <= concurrency
      BY <2>1, CountNat DEF Start
    <3>2. Cardinality(0..(next' - 1)) = next'
      BY <3>1, FS_Interval
    <3> QED BY <2>1, <3>1, <3>2 DEF Start, NeverTooMany
  <2>2. ASSUME NEW to \in 0..Count, NEW ended \in SUBSET Items, NEW fails \in BOOLEAN,
               Step(to, ended, fails)
        PROVE NeverTooMany'
    BY <2>2 DEF Step, NeverTooMany
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars, NeverTooMany
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec
=============================================================================
