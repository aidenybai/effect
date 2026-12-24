------------------------ MODULE SynchronizedRefProofs ------------------------
(* SynchronizedRef.tla for any number of updates. *)
EXTENDS SynchronizedRef, TLAPS

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE ConstantTypes DEF Inv, TypeOK, NoLostUpdate, Exclusive, SawFinished, Serial, Arrived, None
<1>1. ASSUME NEW i \in Updates, Wait(i) PROVE Inv'
  BY <1>1 DEF Wait
<1>2. ASSUME NEW i \in Updates, Start(i) PROVE Inv'
  BY <1>2 DEF Start
<1>3. ASSUME NEW i \in Updates, Update(i) PROVE Inv'
  BY <1>3 DEF Update
<1>4. ASSUME NEW i \in Updates, Leave(i) PROVE Inv'
  BY <1>4 DEF Leave
<1>5. CASE Finish
  BY <1>5 DEF Finish
<1>6. CASE Abandon
  BY <1>6 DEF Abandon
<1>7. CASE UNCHANGED vars
  BY <1>7 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY ConstantTypes DEF Init, Inv, TypeOK, NoLostUpdate, Exclusive, SawFinished, Serial, None
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Safety == Spec => OneAtATime
<1>1. Inv /\ [Next]_vars => [value' = value \/ \E i \in Updates \ value : value' = value \cup {i}]_vars
  BY DEF Inv, TypeOK, NoLostUpdate, Exclusive, Next, Wait, Start, Update, Leave, Finish, Abandon, vars, None, Arrived
<1> QED BY <1>1, Inductive, PTL DEF Spec, OneAtATime
=============================================================================
