-------------------------- MODULE QueueClaimsProofs --------------------------
EXTENDS QueueClaims, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Types DEF Claimed, OneClaimant, CanBeTaken, AtLeastOnce
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. CASE Recover
    BY <2>1 DEF Recover
  <2>2. ASSUME NEW w \in Workers, Take(w) PROVE Inv'
    BY <2>2 DEF Take
  <2>3. ASSUME NEW w \in Workers, Succeed(w) PROVE Inv'
    BY <2>3 DEF Succeed, Settle
  <2>4. ASSUME NEW w \in Workers, Fail(w) PROVE Inv'
    BY <2>4 DEF Fail, Settle
  <2>5. ASSUME NEW w \in Workers, Interrupt(w) PROVE Inv'
    BY <2>5 DEF Interrupt, Settle
  <2>6. ASSUME NEW w \in Workers, Crash(w) PROVE Inv'
    BY <2>6 DEF Crash
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](OneClaimant /\ AtLeastOnce)
<1>1. Inv => OneClaimant /\ AtLeastOnce
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Final == Spec => EndIsFinal
<1>1. Inv /\ [Next]_vars => [status \in {"completed", "failed"} => status' = status]_vars
  BY DEF Inv, TypeOK, Claimed, Next, vars, Recover, Take, Succeed, Fail, Interrupt, Crash, Settle
<1> QED BY <1>1, Inductive, PTL DEF Spec, EndIsFinal
===============================================================================
