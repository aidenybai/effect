-------------------------- MODULE RpcSessionProofs --------------------------
EXTENDS RpcSession, TLAPS

LEMMA InitInv == Init => Inv
  BY DEF Init, Inv, TypeOK, Accounted, ClientStates, ServerStates, Wire

LEMMA NextInv == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE DEF Inv, TypeOK, Accounted, ClientStates, ServerStates, Wire
<1>1. ASSUME NEW r \in Calls, Call(r) PROVE Inv'
  BY <1>1 DEF Call
<1>2. ASSUME NEW r \in Calls, Interrupt(r) PROVE Inv'
  BY <1>2 DEF Interrupt
<1>3. ASSUME NEW r \in Calls, Start(r) PROVE Inv'
  BY <1>3 DEF Start
<1>4. ASSUME NEW r \in Calls, Finish(r) PROVE Inv'
  BY <1>4 DEF Finish
<1>5. ASSUME NEW r \in Calls, DeliverInterrupt(r) PROVE Inv'
  BY <1>5 DEF DeliverInterrupt
<1>6. ASSUME NEW r \in Calls, DeliverExit(r) PROVE Inv'
  BY <1>6 DEF DeliverExit
<1>8. CASE UNCHANGED vars
  BY <1>8 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>8 DEF Next, Step

THEOREM Safety == Spec => []Inv
  BY InitInv, NextInv, PTL DEF Spec

THEOREM NeverLost == Spec => [](NoLostExit /\ AtMostOneExit)
<1>1. Inv => NoLostExit /\ AtMostOneExit
  BY DEF Inv, TypeOK, Accounted, ClientStates, ServerStates, Wire, NoLostExit, AtMostOneExit
<1> QED BY <1>1, Safety, PTL

THEOREM OneRun == Spec => RunsOnce
<1>1. Inv /\ [Next]_vars =>
        [\A r \in Calls : server[r] # "idle" => server'[r] # "idle"
                            /\ (server[r] = "done" => server'[r] = "done")]_vars
  BY DEF Inv, TypeOK, Accounted, ClientStates, ServerStates, Wire, Next, Step, vars,
     Call, Interrupt, Start, Finish, DeliverInterrupt, DeliverExit
<1> QED BY <1>1, Safety, PTL DEF Spec, RunsOnce

(***************************************************************************)
(* Progress.  A waiting call is in one of three stages, and each one has a  *)
(* fair action that ends it.                                               *)
(***************************************************************************)
Requested(r) == client[r] = "waiting" /\ up[r] = <<"Request">>
Running(r) == client[r] = "waiting" /\ server[r] = "running"
Exiting(r) == client[r] = "waiting" /\ down[r] = 1
Ended(r) == client[r] \in {"returned", "interrupted"}

THEOREM Progress == FairSpec => Returns
<1> SUFFICES ASSUME NEW r, r \in Calls
             PROVE FairSpec => ((client[r] = "waiting") ~> Ended(r))
  BY DEF Returns, Ended
<1> DEFINE Fair == WF_vars(Start(r)) /\ WF_vars(Finish(r)) /\ WF_vars(DeliverExit(r))
<1>0. FairSpec => []Inv /\ [][Next]_vars /\ Fair
  <2>1. Fairness => Fair
    BY DEF Fairness
  <2> QED BY <2>1, Safety, PTL DEF FairSpec, Spec
<1> USE DEF Inv, TypeOK, Accounted, ClientStates, ServerStates, Wire, Requested, Running,
            Exiting, Ended
<1>a. Inv /\ client[r] = "waiting" => Requested(r) \/ Running(r) \/ Exiting(r)
  OBVIOUS
<1>1. []Inv /\ [][Next]_vars /\ Fair => (Requested(r) ~> (Running(r) \/ Ended(r)))
  <2>1. Inv /\ Requested(r) /\ [Next]_vars => (Requested(r) \/ Running(r) \/ Ended(r))'
    BY DEF Next, Step, vars, Call, Interrupt, Start, Finish, DeliverInterrupt, DeliverExit
  <2>2. Inv /\ Requested(r) /\ <<Start(r)>>_vars => (Running(r) \/ Ended(r))'
    BY DEF Start, vars
  <2>3. Inv /\ Requested(r) => ENABLED <<Start(r)>>_vars
    BY ExpandENABLED DEF Start, vars
  <2> QED BY <2>1, <2>2, <2>3, PTL
<1>2. []Inv /\ [][Next]_vars /\ Fair => (Running(r) ~> (Exiting(r) \/ Ended(r)))
  <2>1. Inv /\ Running(r) /\ [Next]_vars => (Running(r) \/ Exiting(r) \/ Ended(r))'
    BY DEF Next, Step, vars, Call, Interrupt, Start, Finish, DeliverInterrupt, DeliverExit
  <2>2. Inv /\ Running(r) /\ <<Finish(r)>>_vars => (Exiting(r) \/ Ended(r))'
    BY DEF Finish, vars
  <2>3. Inv /\ Running(r) => ENABLED <<Finish(r)>>_vars
    BY ExpandENABLED DEF Finish, vars
  <2> QED BY <2>1, <2>2, <2>3, PTL
<1>3. []Inv /\ [][Next]_vars /\ Fair => (Exiting(r) ~> Ended(r))
  <2>1. Inv /\ Exiting(r) /\ [Next]_vars => (Exiting(r) \/ Ended(r))'
    BY DEF Next, Step, vars, Call, Interrupt, Start, Finish, DeliverInterrupt, DeliverExit
  <2>2. Inv /\ Exiting(r) /\ <<DeliverExit(r)>>_vars => Ended(r)'
    BY DEF DeliverExit, vars
  <2>3. Inv /\ Exiting(r) => ENABLED <<DeliverExit(r)>>_vars
    BY ExpandENABLED DEF DeliverExit, vars
  <2> QED BY <2>1, <2>2, <2>3, PTL
<1> QED BY <1>0, <1>a, <1>1, <1>2, <1>3, PTL
=============================================================================
