---------------------------- MODULE RpcPingProofs -----------------------------
EXTENDS RpcPing, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE Times DEF Inv, TypeOK, Longest
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Tick
    BY <2>1 DEF Tick
  <2>2. CASE Frame
    BY <2>2 DEF Frame
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Detection == Spec => [](OnlySilent /\ FoundInTime)
<1>1. Inv => OnlySilent /\ FoundInTime
  BY Times DEF Inv, TypeOK, Longest, OnlySilent, FoundInTime
<1> QED BY <1>1, Safety, PTL
=============================================================================
