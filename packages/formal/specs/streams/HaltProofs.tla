------------------------------ MODULE HaltProofs -----------------------------
EXTENDS Halt, TLAPS

Inv == TypeOK /\ Prompt /\ Complete /\ Closes

THEOREM Safety == Spec => [](TypeOK /\ Prompt /\ Complete /\ Closes)
<1> USE LengthType DEF Inv, TypeOK, Prompt, Complete, Closes
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Start
    BY <2>1 DEF Start
  <2>2. CASE Signal
    BY <2>2 DEF Signal
  <2>3. CASE Advance
    <3>1. ASSUME NEW isLate \in BOOLEAN, Show(isLate), UNCHANGED <<phase, isClosed>> PROVE Inv'
      BY <3>1 DEF Show
    <3>2. ASSUME NEW isLate \in BOOLEAN, Show(isLate), End PROVE Inv'
      BY <3>2 DEF Show, End
    <3>3. ASSUME phase = "running", UNCHANGED <<signal, shown, late>>, End PROVE Inv'
      BY <3>3 DEF End
    <3> QED BY <2>3, <3>1, <3>2, <3>3 DEF Advance
  <2>4. CASE Interrupt
    BY <2>4 DEF Interrupt
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec
===============================================================================
