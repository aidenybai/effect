------------------------- MODULE TxPriorityQueueProofs -------------------------
EXTENDS TxPriorityQueue, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE PriorityType DEF Inv, TypeOK, Conserves, InOrder
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW S \in SUBSET Elements, Offer(S) PROVE Inv'
    BY <2>1 DEF Offer
  <2>2. ASSUME NEW S \in SUBSET Elements, Remove(S) PROVE Inv'
    BY <2>2 DEF Remove
  <2>3. ASSUME NEW e \in Elements, Take(e) PROVE Inv'
    BY <2>3 DEF Take, IsSmallest
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Smallest == Spec => TakesSmallest /\ TakesOnce
<1>1. [Next]_vars => [\A e \in Elements : e \in taken' \ taken => IsSmallest(e)]_vars
  BY DEF Next, vars, Offer, Take, Remove
<1>2. Inv /\ Inv' /\ [Next]_vars => [taken \subseteq taken' /\ taken' \cap queue' = {}]_vars
  BY DEF Inv, Conserves, Next, vars, Offer, Take, Remove
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec, TakesSmallest, TakesOnce
=============================================================================
