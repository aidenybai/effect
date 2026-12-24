------------------------- MODULE MessageStorageProofs -------------------------
EXTENDS MessageStorage, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Types DEF OneUnacked, NoGap, OnlySaved
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. ASSUME NEW i \in Ids, NEW k \in Keys, Save(i, k) PROVE Inv'
    BY <2>1 DEF Save
  <2>2. ASSUME NEW k \in Keys, Lapse(k) PROVE Inv'
    BY <2>2 DEF Lapse
  <2>3. ASSUME NEW k \in Keys, Ack(k) PROVE Inv'
    BY <2>3 DEF Ack
  <2>4. ASSUME NEW k \in Keys, Reset(k) PROVE Inv'
    BY <2>4 DEF Reset
  <2>5. ASSUME NEW r \in Runners, NEW k \in Keys, Claim(r, k) PROVE Inv'
    BY <2>5 DEF Claim, IsUnprocessed
  <2>6. ASSUME NEW r \in Runners, NEW k \in Keys, Crash(r, k) PROVE Inv'
    BY <2>6 DEF Crash
  <2>7. ASSUME NEW r \in Runners, NEW k \in Keys, SaveChunk(r, k) PROVE Inv'
    BY <2>7 DEF SaveChunk
  <2>8. ASSUME NEW r \in Runners, NEW k \in Keys, SaveExit(r, k) PROVE Inv'
    BY <2>8 DEF SaveExit
  <2>9. CASE UNCHANGED vars
    BY <2>9 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](OneUnacked /\ NoGap)
<1>1. Inv => OneUnacked /\ NoGap
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Steps == Spec => FirstWins /\ ExitIsLast
<1> USE Types DEF Inv, TypeOK, Next, vars, Save, Lapse, Ack, Reset, Claim, Crash, SaveChunk, SaveExit
<1>1. Inv /\ [Next]_vars => [\A k \in Keys : saved[k] # None => saved'[k] = saved[k]]_vars
  OBVIOUS
<1>2. Inv /\ [Next]_vars =>
        [\A k \in Keys : exits[k] = 1 /\ exits'[k] = 1 => chunks'[k] = chunks[k]]_vars
  OBVIOUS
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec, FirstWins, ExitIsLast
===============================================================================
