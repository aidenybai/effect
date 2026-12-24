------------------------ MODULE EntityLifecycleProofs ------------------------
EXTENDS EntityLifecycle, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Types DEF Hosted, EvictedIsIdle, Idle
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. CASE Open \/ Mark \/ Detach \/ Move \/ Close
    BY <2>1 DEF Open, Mark, Detach, Move, Close
  <2>2. CASE Crash
    BY <2>2 DEF Crash
  <2>3. ASSUME NEW r \in Requests, Send(r) \/ Deliver(r) PROVE Inv'
    BY <2>3 DEF Send, Deliver
  <2>4. ASSUME NEW r \in Requests, Finish(r) \/ Interrupt(r) PROVE Inv'
    BY <2>4 DEF Finish, Interrupt
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](Hosted /\ EvictedIsIdle)
<1>1. Inv => Hosted /\ EvictedIsIdle
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Kept == Spec => NeverLost
<1>1. Inv /\ [Next]_vars => [\A r \in Requests :
        /\ request[r] # "new" => request'[r] # "new"
        /\ request[r] = "done" => request'[r] = "done"]_vars
  BY DEF Inv, TypeOK, Next, vars, Open, Mark, Detach, Move, Close, Crash, Send, Deliver, Finish, Interrupt
<1> QED BY <1>1, Inductive, PTL DEF Spec, NeverLost
===============================================================================
