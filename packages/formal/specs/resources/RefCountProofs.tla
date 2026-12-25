-------------------------- MODULE RefCountProofs --------------------------
EXTENDS RefCount, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE DEF Inv, Phases, TypeOK, NoUseAfterRelease, Shared, ReleasedIsStale, Untouched
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Next
    <3> USE <2>1 DEF Next, Lifetime, Sharing, OneCurrent
    <3>1. TypeOK' /\ Shared' /\ ReleasedIsStale'
      OBVIOUS
    <3>2. ASSUME NEW r \in Resources, phase'[r] = "new" PROVE holds'[r] = {}
      BY <3>2
    <3>3. ASSUME ~closed', NEW r \in Resources, holds'[r] # {} PROVE phase'[r] = "live"
      BY <3>2, <3>3
    <3> QED
      BY <3>1, <3>2, <3>3
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars
  <2> QED
    BY <2>1, <2>2
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NoUseAfterRelease /\ Shared)
<1>1. Inv => NoUseAfterRelease /\ Shared
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Released == Spec => ReleasedOnce /\ NobodyJoinsClosedOwner
<1>1. [Next]_vars => [\A r \in Resources : phase[r] = "released" => phase'[r] = "released"]_vars
  BY DEF Next, Lifetime, vars
<1>2. [Next]_vars => [closed => \A r \in Resources : phase[r] # "new" => holds'[r] \subseteq holds[r]]_vars
  BY DEF Next, Sharing, vars
<1> QED
  BY <1>1, <1>2, PTL DEF Spec, ReleasedOnce, NobodyJoinsClosedOwner
=============================================================================
