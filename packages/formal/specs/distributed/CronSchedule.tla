----------------------------- MODULE CronSchedule -----------------------------
(***************************************************************************)
(* effect/cluster/ClusterCron with calculateNextRunFromPrevious. Each run  *)
(* is a stored message whose primary key is its time. After a run ended,   *)
(* its handler stores the message of the next run, and then its own reply  *)
(* is stored. The runner can crash in between, and then the run is         *)
(* delivered again.                                                        *)
(***************************************************************************)
EXTENDS Integers

VARIABLES last, done, step, started, now

vars == <<last, done, step, started, now>>

(* Runs 1..last have a message, runs 1..done a reply. Run i is due at time i. *)
Init ==
  /\ last = 1
  /\ done = 0
  /\ step = "waiting"
  /\ started = 0
  /\ now = 0

Tick == now' = now + 1 /\ UNCHANGED <<last, done, step, started>>

(* DeliverAt holds the message back until it is due. *)
Run ==
  /\ step = "waiting" /\ done < last /\ done + 1 <= now
  /\ step' = "running"
  /\ started' = done + 1
  /\ UNCHANGED <<last, done, now>>

(* A second message for the same time is the same request. *)
Schedule ==
  /\ step = "running"
  /\ last' = IF started + 1 > last THEN started + 1 ELSE last
  /\ step' = "scheduled"
  /\ UNCHANGED <<done, started, now>>

Reply ==
  /\ step = "scheduled"
  /\ done' = started
  /\ step' = "waiting"
  /\ UNCHANGED <<last, started, now>>

Crash == step' = "waiting" /\ UNCHANGED <<last, done, started, now>>

Next == Tick \/ Run \/ Schedule \/ Reply \/ Crash

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ last \in Nat /\ done \in Nat /\ started \in Nat /\ now \in Nat
  /\ step \in {"waiting", "running", "scheduled"}

(* There is always exactly one run to come, or two while the older one waits for its reply. *)
NeverStops == done < last /\ last <= done + 2

(* No run is skipped, and none has a reply before it ran. *)
InOrder ==
  /\ step # "waiting" => started = done + 1
  /\ step = "scheduled" => last = done + 2
  /\ started \in {done, done + 1}

NotEarly == started <= now

Inv == TypeOK /\ NeverStops /\ InOrder /\ NotEarly

Short == now <= 5
===============================================================================
