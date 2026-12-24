----------------------------- MODULE RaceProofs ------------------------------
EXTENDS Race, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE NobodyNotRacer DEF Inv, TypeOK, WaitsForLosers, LosersAsked, WinnerCounts, NobodyWon, Running, Endings
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW outcomes \in [Racers -> {"running"} \cup Endings],
               NEW interrupted \in SUBSET Racers, NEW cancels \in BOOLEAN,
               Advance(outcomes, interrupted, cancels)
        PROVE Inv'
    <3>1. WinnerCounts'
      BY <2>1 DEF Advance, Decides, Expected
    <3>2. LosersAsked' /\ WaitsForLosers'
      BY <2>1 DEF Advance
    <3>3. result' \in {"none"} \cup Endings
      BY <2>1, <3>1 DEF Advance, Expected
    <3>4. TypeOK'
      BY <2>1, <3>3 DEF Advance
    <3>5. NobodyWon'
      BY <2>1 DEF Advance, Decides
    <3> QED BY <3>1, <3>2, <3>4, <3>5
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars
  <2> QED BY <2>1, <2>2 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Failure == Spec => []FailsLast
<1>1. Inv => FailsLast
  BY DEF Inv, TypeOK, WaitsForLosers, WinnerCounts, NobodyWon, FailsLast, Running, Endings
<1> QED BY <1>1, Inductive, PTL

THEOREM Once == Spec => DecidesOnce
<1>1. [Next]_vars => [winner # Nobody => winner' = winner]_vars
  BY DEF Next, Advance, vars
<1> QED BY <1>1, PTL DEF Spec, DecidesOnce
=============================================================================
