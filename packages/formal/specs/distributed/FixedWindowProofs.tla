-------------------------- MODULE FixedWindowProofs --------------------------
EXTENDS FixedWindow, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Bounds
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, SlotIsQuotient
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. CASE Tick
    BY <2>1 DEF Tick, SlotIsQuotient
  <2>2. ASSUME NEW n \in 1..Limit, Grant(n) PROVE Inv'
    BY <2>2 DEF Grant, SlotIsQuotient
  <2>3. CASE Delay
    <3>1. TypeOK'
      BY <2>3 DEF Delay
    <3>2. (slot + 1) * Limit = slot * Limit + Limit /\ slot * Limit \in Int
      OBVIOUS
    <3>3. SlotIsQuotient'
      BY <2>3, <3>2 DEF Delay, SlotIsQuotient
    <3> QED BY <3>1, <3>3
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars, SlotIsQuotient
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

(* The start slot that the source computes by a division is the slot of the spec. *)
THEOREM Quotient == Inv /\ delayed > 0 => (delayed - 1) \div Limit = slot
  BY Bounds DEF Inv, TypeOK, SlotIsQuotient

THEOREM Safety == Spec => []NeverExceeds
<1>1. Inv => NeverExceeds
  BY Bounds DEF Inv, TypeOK, NeverExceeds
<1> QED BY <1>1, Inductive, PTL

THEOREM Windows == Spec => WholeWindow
<1>1. Inv /\ [Next]_vars => [count' < count => until <= now]_vars
  BY Bounds DEF Inv, TypeOK, Next, Tick, Grant, Delay, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec, WholeWindow
===============================================================================
