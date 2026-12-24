--------------------------- MODULE ShardLeaseProofs ---------------------------
EXTENDS ShardLease, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Types
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Lease
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK, Enough
  <2>1. CASE Tick
    BY <2>1 DEF Tick, Lease
  <2>2. ASSUME NEW r \in Runners, Take(r) PROVE Inv'
    <3>1. TypeOK'
      BY <2>2 DEF Take
    <3>2. ASSUME Enough PROVE Lease'
      <4>1. \A q \in Runners : q # r => phase[q] \notin {"taking", "using"}
        BY <2>2, <3>2 DEF Take, IsFree, Lease
      <4> QED BY <2>2, <4>1 DEF Take, Lease
    <3> QED BY <3>1, <3>2
  <2>3. ASSUME NEW r \in Runners, Use(r) PROVE Inv'
    BY <2>3 DEF Use, Lease
  <2>4. ASSUME NEW r \in Runners, Ask(r) PROVE Inv'
    BY <2>4 DEF Ask, Lease
  <2>5. ASSUME NEW r \in Runners, Renew(r) PROVE Inv'
    BY <2>5 DEF Renew, Lease
  <2>6. ASSUME NEW r \in Runners, Stop(r) PROVE Inv'
    BY <2>6 DEF Stop, Lease
  <2>7. ASSUME NEW r \in Runners, Release(r) PROVE Inv'
    BY <2>7 DEF Release, Lease
  <2>8. ASSUME NEW r \in Runners, Crash(r) PROVE Inv'
    BY <2>8 DEF Crash, Lease
  <2>9. CASE UNCHANGED vars
    BY <2>9 DEF vars, Lease
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []Safe
<1>1. Inv => Safe
  BY DEF Inv, Safe, Lease, OneRunner
<1> QED BY <1>1, Inductive, PTL
===============================================================================
