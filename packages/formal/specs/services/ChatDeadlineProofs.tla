------------------------- MODULE ChatDeadlineProofs -------------------------
EXTENDS ChatDeadline, TLAPS

ASSUME Kinds == Kind \subseteq {"click", "submit"}

LEMMA Step == Inv /\ [Next]_vars => Inv'
  BY Kinds DEF Inv, TypeOK, RefusedIsLate, StoppedForAReason, Settled, Quiet, Next, vars,
         Begin, Reply, Take, Expire, Interrupt, Stop, Leave, Withdraw, Refuse

THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, RefusedIsLate, StoppedForAReason, Settled, Quiet
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Refusal == Spec => Tells
<1> DEFINE P == kind = "click" /\ caller = "late" /\ handler = "modal"
<1>1. P /\ [Next]_vars => P' \/ refused'
  BY DEF Next, vars, Begin, Reply, Take, Expire, Interrupt, Stop, Leave, Withdraw, Refuse
<1>3. Inv /\ P /\ ~refused => ENABLED <<Refuse>>_vars
  BY ExpandENABLED DEF Refuse, vars, Inv, TypeOK
<1>4. P /\ <<Refuse>>_vars => refused'
  BY DEF Refuse
<1> QED BY <1>1, <1>3, <1>4, Safety, PTL DEF Spec, Fairness, Tells

THEOREM Stopping == Spec => Stops
<1> DEFINE P == kind = "submit" /\ caller = "late"
<1> DEFINE Q == handler # "running"
<1>1. P /\ [Next]_vars => P' \/ Q'
  BY DEF Next, vars, Begin, Reply, Take, Expire, Interrupt, Stop, Leave, Withdraw, Refuse
<1>2. Inv /\ P /\ ~Q => ENABLED <<Stop>>_vars
  BY ExpandENABLED DEF Stop, vars, Inv, TypeOK
<1>3. P /\ <<Stop>>_vars => Q'
  BY DEF Stop
<1> QED BY <1>1, <1>2, <1>3, Safety, PTL DEF Spec, Fairness, Stops
=============================================================================
