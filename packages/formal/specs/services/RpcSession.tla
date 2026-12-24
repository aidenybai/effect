----------------------------- MODULE RpcSession -----------------------------
(***************************************************************************)
(* The session of effect/rpc between one client and one server, for calls  *)
(* that return one value.  up[r] holds the messages of call r that are on  *)
(* their way to the server, in order.  down[r] counts its exits on their   *)
(* way back.                                                               *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANT Calls

VARIABLES client, server, up, down

vars == <<client, server, up, down>>

ClientStates == {"idle", "waiting", "returned", "interrupted"}
ServerStates == {"idle", "running", "done"}
Wire == {<<>>, <<"Request">>, <<"Interrupt">>, <<"Request", "Interrupt">>}

Init ==
  /\ client = [r \in Calls |-> "idle"]
  /\ server = [r \in Calls |-> "idle"]
  /\ up = [r \in Calls |-> <<>>]
  /\ down = [r \in Calls |-> 0]

Call(r) ==
  /\ client[r] = "idle"
  /\ client' = [client EXCEPT ![r] = "waiting"]
  /\ up' = [up EXCEPT ![r] = <<"Request">>]
  /\ UNCHANGED <<server, down>>

Interrupt(r) ==
  /\ client[r] = "waiting"
  /\ client' = [client EXCEPT ![r] = "interrupted"]
  /\ up' = [up EXCEPT ![r] = IF @ = <<"Request">> THEN <<"Request", "Interrupt">>
                                                  ELSE <<"Interrupt">>]
  /\ UNCHANGED <<server, down>>

Start(r) ==
  /\ up[r] \in {<<"Request">>, <<"Request", "Interrupt">>}
  /\ up' = [up EXCEPT ![r] = IF @ = <<"Request">> THEN <<>> ELSE <<"Interrupt">>]
  /\ server' = [server EXCEPT ![r] = "running"]
  /\ UNCHANGED <<client, down>>

(* The handler ends, by itself or because it was interrupted.              *)
Finish(r) ==
  /\ server[r] = "running"
  /\ server' = [server EXCEPT ![r] = "done"]
  /\ down' = [down EXCEPT ![r] = @ + 1]
  /\ UNCHANGED <<client, up>>

(* An interrupted handler ends at once, or later if it can't stop now. The *)
(* interrupt of a call that is done gets an answer of its own.             *)
DeliverInterrupt(r) ==
  /\ up[r] = <<"Interrupt">>
  /\ up' = [up EXCEPT ![r] = <<>>]
  /\ \/ /\ server' = [server EXCEPT ![r] = "done"]
        /\ down' = [down EXCEPT ![r] = @ + 1]
     \/ /\ server[r] = "running"
        /\ UNCHANGED <<server, down>>
  /\ UNCHANGED client

DeliverExit(r) ==
  /\ down[r] > 0
  /\ down' = [down EXCEPT ![r] = @ - 1]
  /\ client' = [client EXCEPT ![r] = IF @ = "waiting" THEN "returned" ELSE @]
  /\ UNCHANGED <<server, up>>

Step(r) ==
  \/ Call(r) \/ Interrupt(r) \/ Start(r) \/ Finish(r)
  \/ DeliverInterrupt(r) \/ DeliverExit(r)

Next == \E r \in Calls : Step(r)

Spec == Init /\ [][Next]_vars

Fairness ==
  \A r \in Calls :
    /\ WF_vars(Start(r))
    /\ WF_vars(Finish(r))
    /\ WF_vars(DeliverExit(r))

FairSpec == Spec /\ Fairness

TypeOK ==
  /\ client \in [Calls -> ClientStates]
  /\ server \in [Calls -> ServerStates]
  /\ up \in [Calls -> Wire]
  /\ down \in [Calls -> 0..2]

(* Where the one exit of each call is.                                     *)
Accounted ==
  \A r \in Calls :
    /\ client[r] = "idle" => server[r] = "idle" /\ up[r] = <<>> /\ down[r] = 0
    /\ client[r] # "idle" /\ server[r] = "idle" =>
         up[r] \in {<<"Request">>, <<"Request", "Interrupt">>} /\ down[r] = 0
    /\ server[r] # "idle" => up[r] \in {<<>>, <<"Interrupt">>}
    /\ server[r] = "running" => down[r] = 0 /\ client[r] \in {"waiting", "interrupted"}
    /\ client[r] = "waiting" => up[r] \in {<<>>, <<"Request">>}
    /\ client[r] = "waiting" /\ server[r] = "done" => down[r] = 1
    /\ client[r] = "returned" => down[r] = 0 /\ up[r] = <<>> /\ server[r] = "done"
    /\ up[r] = <<"Interrupt">> => down[r] <= 1

Inv == TypeOK /\ Accounted

(* A call never waits for an exit that no one will send.                   *)
NoLostExit ==
  \A r \in Calls :
    client[r] = "waiting" => up[r] = <<"Request">> \/ server[r] = "running" \/ down[r] = 1

(* A call that returned never gets a second exit.                          *)
AtMostOneExit == \A r \in Calls : client[r] = "returned" => down[r] = 0

(* Every call returns or is interrupted.                                   *)
Returns ==
  \A r \in Calls : (client[r] = "waiting") ~> (client[r] \in {"returned", "interrupted"})

(* A handler never runs twice for one call.                                *)
RunsOnce == [][\A r \in Calls : server[r] # "idle" => server'[r] # "idle"
                                  /\ (server[r] = "done" => server'[r] = "done")]_vars
=============================================================================
