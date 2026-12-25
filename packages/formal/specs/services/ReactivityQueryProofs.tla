----------------------- MODULE ReactivityQueryProofs -----------------------
EXTENDS ReactivityQuery, TLAPS

LEMMA Inductive == Init /\ [][Next]_vars => []Inv
<1> USE DEF Inv, TypeOK
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Next, Invalidate, Succeed, Stop, vars
<1> QED BY <1>1, <1>2, PTL

THEOREM Safety == Spec => [](Inv /\ RestsOnTheNewest)
<1>1. Inv => RestsOnTheNewest
  BY DEF Inv, RestsOnTheNewest
<1> QED BY <1>1, Inductive, PTL DEF Spec

(***************************************************************************)
(* The run in progress may have started before version v.  Then one more   *)
(* run is pending, and it sees v.                                          *)
(***************************************************************************)
Known(v) == version >= v
Late(v) == Known(v) /\ status = "running" /\ started < v
Seen(v) == Known(v) /\ status = "running" /\ started >= v
Done(v) == delivered >= v \/ status = "stopped"

THEOREM Progress == ASSUME NEW v, v \in Nat PROVE Spec => Arrives(v)
<1>1. Inv /\ version = v => Late(v) \/ Seen(v) \/ Done(v)
  BY DEF Inv, TypeOK, Known, Late, Seen, Done
<1>2. []Inv /\ [][Next]_vars /\ WF_vars(Succeed) => (Late(v) ~> (Seen(v) \/ Done(v)))
  <2>1. Inv /\ Late(v) /\ [Next]_vars => Late(v)' \/ Seen(v)' \/ Done(v)'
    BY DEF Inv, TypeOK, Known, Late, Seen, Done, Next, Invalidate, Succeed, Stop, vars
  <2>2. Inv /\ Late(v) /\ <<Succeed>>_vars => Seen(v)' \/ Done(v)'
    BY DEF Inv, TypeOK, Known, Late, Seen, Done, Succeed, vars
  <2>3. Inv /\ Late(v) => ENABLED <<Succeed>>_vars
    BY ExpandENABLED DEF Inv, TypeOK, Late, Succeed, vars
  <2> QED BY <2>1, <2>2, <2>3, PTL
<1>3. []Inv /\ [][Next]_vars /\ WF_vars(Succeed) => (Seen(v) ~> Done(v))
  <2>1. Inv /\ Seen(v) /\ [Next]_vars => Seen(v)' \/ Done(v)'
    BY DEF Inv, TypeOK, Known, Seen, Done, Next, Invalidate, Succeed, Stop, vars
  <2>2. Inv /\ Seen(v) /\ <<Succeed>>_vars => Done(v)'
    BY DEF Inv, TypeOK, Known, Seen, Done, Succeed, vars
  <2>3. Inv /\ Seen(v) => ENABLED <<Succeed>>_vars
    BY ExpandENABLED DEF Inv, TypeOK, Seen, Succeed, vars
  <2> QED BY <2>1, <2>2, <2>3, PTL
<1>4. Done(v) => delivered >= v \/ status = "stopped"
  BY DEF Done
<1> QED BY <1>1, <1>2, <1>3, <1>4, Inductive, PTL DEF Spec, Arrives
=============================================================================
