-------------------------- MODULE OtlpDeltasProofs --------------------------
EXTENDS OtlpDeltas, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE DEF Inv, TypeOK, CountsOnce, MovesForward, None
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Observe
    BY <2>1 DEF Observe
  <2>2. CASE Remove
    BY <2>2 DEF Remove
  <2>3. CASE Send
    BY <2>3 DEF Send
  <2>4. CASE Accept
    BY <2>4 DEF Accept, Difference
  <2>5. CASE Reject
    BY <2>5 DEF Reject
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Growth == Spec => OnlyGrows
<1>1. Inv /\ [Next]_vars => [reported' >= reported]_vars
  BY DEF Inv, TypeOK, None, Next, vars, Observe, Remove, Send, Accept, Reject, Difference
<1> QED BY <1>1, Safety, PTL DEF Spec, OnlyGrows
=============================================================================
