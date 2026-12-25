--------------------------- MODULE DeferredProofs ---------------------------
(* Deferred.tla for any number of fibers and any results. *)
EXTENDS Deferred, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE ConstantTypes DEF Inv, TypeOK, NobodyLeftBehind, EveryoneSeesTheResult, OneWinner
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW f, Await(f) PROVE Inv'
    BY <2>1 DEF Await, Give
  <2>2. ASSUME NEW f, Interrupt(f) PROVE Inv'
    BY <2>2 DEF Interrupt
  <2>3. ASSUME NEW r \in Results, Complete(r) PROVE Inv'
    <3>1. got = [f \in {} |-> None] \/ DOMAIN got = {}
      BY <2>3 DEF Complete
    <3>2. DOMAIN got' = DOMAIN got \cup waiting /\ \A f \in DOMAIN got' : got'[f] = r
      BY <2>3, <3>1 DEF Complete, Give
    <3> QED BY <2>3, <3>2 DEF Complete, Give
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Final == Spec => ResultIsFinal
<1>1. [Next]_vars => [result # None => result' = result]_vars
  BY DEF Next, Await, Interrupt, Complete, vars
<1> QED BY <1>1, PTL DEF Spec, ResultIsFinal
=============================================================================
