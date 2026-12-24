--------------------------- MODULE EntityLifecycle ---------------------------
(***************************************************************************)
(* One entity of effect/cluster/Sharding and its stored requests. Its      *)
(* runner opens it for a request, rebuilds its handlers after a defect,    *)
(* evicts it when it is idle, and closes it when the shard moves. The      *)
(* reaper finds an idle entity and detaches it later, so a request may     *)
(* arrive in between and it has to look again. A closing entity drains     *)
(* before the next instance opens.                                         *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Requests, MaxFaults

ASSUME Types == MaxFaults \in Nat

VARIABLES request, entity, marked, faults

vars == <<request, entity, marked, faults>>

Init ==
  /\ request = [r \in Requests |-> "new"]
  /\ entity = "none"
  /\ marked = FALSE
  /\ faults = 0

Idle == \A r \in Requests : request[r] # "active"

Send(r) ==
  /\ request[r] = "new"
  /\ request' = [request EXCEPT ![r] = "stored"]
  /\ UNCHANGED <<entity, marked, faults>>

Open ==
  /\ entity = "none"
  /\ \E r \in Requests : request[r] = "stored"
  /\ entity' = "open"
  /\ UNCHANGED <<request, marked, faults>>

Deliver(r) ==
  /\ entity = "open" /\ request[r] = "stored"
  /\ request' = [request EXCEPT ![r] = "active"]
  /\ UNCHANGED <<entity, marked, faults>>

(* The reply is stored, and a closing entity still finishes what it runs. *)
Finish(r) ==
  /\ request[r] = "active"
  /\ request' = [request EXCEPT ![r] = "done"]
  /\ UNCHANGED <<entity, marked, faults>>

Mark ==
  /\ entity = "open" /\ Idle /\ ~marked
  /\ marked' = TRUE
  /\ UNCHANGED <<request, entity, faults>>

(* The mark can belong to an instance that is gone, so the state is what counts. *)
Detach ==
  /\ marked
  /\ marked' = FALSE
  /\ entity' = IF entity = "open" /\ Idle THEN "evicted" ELSE entity
  /\ UNCHANGED <<request, faults>>

(* The runner loses the shard. Handlers that take too long are interrupted, and their requests stay stored. *)
Move ==
  /\ entity = "open" /\ faults < MaxFaults
  /\ faults' = faults + 1
  /\ entity' = "moving"
  /\ UNCHANGED <<request, marked>>

Interrupt(r) ==
  /\ entity = "moving" /\ request[r] = "active"
  /\ request' = [request EXCEPT ![r] = "stored"]
  /\ UNCHANGED <<entity, marked, faults>>

Close ==
  /\ entity \in {"evicted", "moving"} /\ Idle
  /\ entity' = "none"
  /\ UNCHANGED <<request, marked, faults>>

Crash ==
  /\ faults < MaxFaults
  /\ faults' = faults + 1
  /\ entity' = "none"
  /\ marked' = FALSE
  /\ request' = [r \in Requests |-> IF request[r] = "active" THEN "stored" ELSE request[r]]

Next ==
  \/ Open \/ Mark \/ Detach \/ Move \/ Close \/ Crash
  \/ \E r \in Requests : Send(r) \/ Deliver(r) \/ Finish(r) \/ Interrupt(r)

(* Delivery is strongly fair: the reaper waits for maxIdleTime before it takes an idle entity away. *)
Fairness ==
  /\ WF_vars(Open) /\ WF_vars(Close)
  /\ \A r \in Requests : SF_vars(Deliver(r)) /\ WF_vars(Finish(r))

Spec == Init /\ [][Next]_vars /\ Fairness

TypeOK ==
  /\ request \in [Requests -> {"new", "stored", "active", "done"}]
  /\ entity \in {"none", "open", "evicted", "moving"}
  /\ marked \in BOOLEAN
  /\ faults \in Nat

(* A request runs only in a live instance. *)
Hosted == (\E r \in Requests : request[r] = "active") => entity \in {"open", "moving"}

(* The reaper never takes an entity away from a request. *)
EvictedIsIdle == entity = "evicted" => Idle

Inv == TypeOK /\ Hosted /\ EvictedIsIdle

(* A sent request stays stored until it is done, and a finished one never runs again. *)
NeverLost == [][\A r \in Requests :
  /\ (request[r] # "new") => request'[r] # "new"
  /\ (request[r] = "done") => request'[r] = "done"]_vars

Answered == \A r \in Requests : request[r] = "stored" ~> request[r] = "done"
===============================================================================
