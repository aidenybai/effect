---------------------------- MODULE BracketProofs ----------------------------
EXTENDS Bracket, NaturalsInduction, TLAPS

LEMMA NextKeepsInv == Inv /\ [Next]_vars => Inv'
<1> USE DepthNat DEF Inv, TypeOK, Balanced, NothingHeld, Prompt, Resources, Unwind
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1>1. CASE Acquire
  BY <1>1 DEF Acquire
<1>2. CASE Acquired
  BY <1>2 DEF Acquired
<1>3. CASE AcquireFails
  BY <1>3 DEF AcquireFails
<1>4. CASE Leave
  BY <1>4 DEF Leave
<1>5. CASE Release
  BY <1>5 DEF Release
<1>6. CASE Interrupt
  BY <1>6 DEF Interrupt
<1>7. CASE UNCHANGED vars
  BY <1>7 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

THEOREM Inductive == Spec => []Inv
<1> USE DepthNat DEF Inv, TypeOK, Balanced, NothingHeld, Prompt, Resources, Unwind
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY NextKeepsInv
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []NothingLeaks
<1>1. Inv => NothingLeaks
  BY DepthNat DEF Inv, TypeOK, Balanced, NothingHeld, NothingLeaks, Resources
<1> QED BY <1>1, Inductive, PTL

(* With an interrupt pending, each release leaves one resource less to release. *)
Unwinding(n) == Inv /\ pending /\ mode = "release" /\ level <= n
Ended == mode = "done"

LEMMA ReleaseEnabled == mode = "release" /\ level \in Int => ENABLED <<Release>>_vars
  BY ExpandENABLED DEF Release, Unwind, vars

THEOREM Unwinds == Spec => (Unwinding(Depth) ~> Ended)
<1> DEFINE P(k) == Spec => (Unwinding(k) ~> Ended)
           Q(k) == Spec => (Unwinding(k + 1) ~> (Unwinding(k) \/ Ended))
<1>1. P(0)
  <2>1. ~Unwinding(0)
    BY DEF Unwinding, Inv, TypeOK
  <2> QED BY <2>1, PTL
<1>2. ASSUME NEW CONSTANT k, k \in Nat PROVE Q(k)
  <2> USE DepthNat, <1>2 DEF Inv, TypeOK, Balanced, NothingHeld, Prompt, Resources, Unwind, Unwinding, Ended
  <2>1. ASSUME Unwinding(k + 1), Release PROVE (Unwinding(k) \/ Ended)'
    <3>1. level' = level - 1 /\ level' <= k
      BY <2>1 DEF Release
    <3>2. CASE level = 1
      BY <2>1, <3>1, <3>2 DEF Release
    <3>3. CASE level # 1
      <4>1. mode' = "release" /\ pending'
        BY <2>1, <3>1, <3>3 DEF Release
      <4>2. TypeOK' /\ NothingHeld' /\ Prompt'
        BY <2>1, <3>1, <4>1, <3>3 DEF Release
      <4>3. Balanced'
        BY <2>1, <3>1 DEF Release
      <4> QED BY <3>1, <4>1, <4>2, <4>3
    <3> QED BY <3>2, <3>3
  <2>2. Unwinding(k + 1) /\ [Next]_vars => Unwinding(k + 1)' \/ (Unwinding(k) \/ Ended)'
    <3> SUFFICES ASSUME Unwinding(k + 1), [Next]_vars
                 PROVE Unwinding(k + 1)' \/ (Unwinding(k) \/ Ended)'
      OBVIOUS
    <3>1. CASE Release
      BY <2>1, <3>1
    <3>2. CASE Interrupt
      BY <3>2 DEF Interrupt
    <3>3. CASE UNCHANGED vars
      BY <3>3 DEF vars
    <3> QED BY <3>1, <3>2, <3>3 DEF Next, Acquire, Acquired, AcquireFails, Leave
  <2>3. Unwinding(k + 1) /\ <<Next /\ Release>>_vars => (Unwinding(k) \/ Ended)'
    BY <2>1
  <2>4. Unwinding(k + 1) => ENABLED <<Release>>_vars
    BY ReleaseEnabled
  <2> QED BY <2>2, <2>3, <2>4, PTL DEF Spec
<1>3. ASSUME NEW k \in Nat, P(k) PROVE P(k + 1)
  <2>1. Q(k)
    <3> HIDE DEF Q
    <3> QED BY <1>2
  <2> QED BY <2>1, <1>3, PTL
<1>4. \A k \in Nat : P(k)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>3, NatInduction, Isa
<1>5. P(Depth)
  <2> HIDE DEF P
  <2> QED BY <1>4, DepthNat
<1> QED BY <1>5

THEOREM InterruptsEnd == Spec => Interrupts
<1> DEFINE Acquiring == Inv /\ pending /\ mode = "acquire"
<1>1. Acquiring /\ [Next]_vars => Acquiring' \/ (Unwinding(Depth) \/ Ended)'
  <2> SUFFICES ASSUME Acquiring, [Next]_vars PROVE Acquiring' \/ (Unwinding(Depth) \/ Ended)'
    OBVIOUS
  <2>1. Inv'
    BY NextKeepsInv
  <2> QED BY <2>1, DepthNat DEF Next, Acquire, Acquired, AcquireFails, Leave, Release, Interrupt, Unwind,
             Unwinding, Ended, Inv, TypeOK, vars
<1>2. Acquiring /\ <<Next /\ (Acquired \/ AcquireFails)>>_vars => (Unwinding(Depth) \/ Ended)'
  <2> SUFFICES ASSUME Acquiring, [Next]_vars, Acquired \/ AcquireFails
               PROVE (Unwinding(Depth) \/ Ended)'
    OBVIOUS
  <2>1. Inv'
    BY NextKeepsInv
  <2> QED BY <2>1, DepthNat DEF Acquired, AcquireFails, Unwind, Unwinding, Ended, Inv, TypeOK
<1>3. Acquiring => ENABLED <<Acquired \/ AcquireFails>>_vars
  BY DepthNat, ExpandENABLED DEF Acquired, AcquireFails, Unwind, Inv, TypeOK, vars
<1>4. Inv /\ pending => Acquiring \/ Unwinding(Depth) \/ Ended
  BY DepthNat DEF Inv, TypeOK, Prompt, Unwinding, Ended
<1> QED BY <1>1, <1>2, <1>3, <1>4, Unwinds, Inductive, PTL DEF Spec, Interrupts, Ended
=============================================================================
