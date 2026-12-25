---------------------------- MODULE ClusterResume ----------------------------
(***************************************************************************)
(* One execution in effect/cluster/ClusterWorkflowEngine. The run is a     *)
(* stored request, and Suspended is a stored reply with an id of its own.  *)
(* A result that the run waits for comes with a stored wake. The wake      *)
(* waits until the current run has replied, reads the reply, and resets    *)
(* the request only if that very reply is still there (expectedReplyId).   *)
(* The runner can crash at any moment, and then stored requests without a  *)
(* reply are delivered again.                                              *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Wakes, MaxCrashes

ASSUME Types == MaxCrashes \in Nat

VARIABLES run, reply, issued, seen, arrived, wake, expected, crashes

vars == <<run, reply, issued, seen, arrived, wake, expected, crashes>>

(* reply is the id of the stored reply, 0 without one. *)
Init ==
  /\ run = "stored"
  /\ reply = 0
  /\ issued = 0
  /\ seen = {}
  /\ arrived = {}
  /\ wake = [w \in Wakes |-> "none"]
  /\ expected = [w \in Wakes |-> 0]
  /\ crashes = 0

Start ==
  /\ run = "stored"
  /\ run' = "running"
  /\ UNCHANGED <<reply, issued, seen, arrived, wake, expected, crashes>>

(* The run reads which results have arrived. One that arrives after this read is missed by this run. *)
Decide ==
  /\ run = "running"
  /\ seen' = arrived
  /\ run' = IF arrived = Wakes THEN "completing" ELSE "suspending"
  /\ UNCHANGED <<reply, issued, arrived, wake, expected, crashes>>

Reply(from, to) ==
  /\ run = from
  /\ run' = to
  /\ issued' = issued + 1
  /\ reply' = issued + 1
  /\ UNCHANGED <<seen, arrived, wake, expected, crashes>>

Suspend == Reply("suspending", "suspended")
Complete == Reply("completing", "complete")

Arrive(w) ==
  /\ w \notin arrived
  /\ arrived' = arrived \cup {w}
  /\ wake' = [wake EXCEPT ![w] = "stored"]
  /\ UNCHANGED <<run, reply, issued, seen, expected, crashes>>

(* waitForRunReply, then runReply *)
Read(w) ==
  /\ wake[w] = "stored"
  /\ run \in {"stored", "suspended", "complete"}
  /\ IF run = "suspended"
       THEN wake' = [wake EXCEPT ![w] = "read"] /\ expected' = [expected EXCEPT ![w] = reply]
       ELSE wake' = [wake EXCEPT ![w] = "ended"] /\ UNCHANGED expected
  /\ UNCHANGED <<run, reply, issued, seen, arrived, crashes>>

(* sharding.reset. A reset that finds another reply fails, and the wake reads again. *)
Reset(w) ==
  /\ wake[w] = "read"
  /\ IF reply = expected[w]
       THEN /\ run' = "stored" /\ reply' = 0
            /\ wake' = [wake EXCEPT ![w] = "ended"]
       ELSE /\ wake' = [wake EXCEPT ![w] = "stored"]
            /\ UNCHANGED <<run, reply>>
  /\ UNCHANGED <<issued, seen, arrived, expected, crashes>>

Crash ==
  /\ crashes < MaxCrashes
  /\ crashes' = crashes + 1
  /\ run' = IF reply = 0 THEN "stored" ELSE run
  /\ wake' = [w \in Wakes |-> IF wake[w] = "read" THEN "stored" ELSE wake[w]]
  /\ UNCHANGED <<reply, issued, seen, arrived, expected>>

Next ==
  \/ Start \/ Decide \/ Suspend \/ Complete \/ Crash
  \/ \E w \in Wakes : Arrive(w) \/ Read(w) \/ Reset(w)

Fairness ==
  /\ WF_vars(Start) /\ WF_vars(Decide) /\ WF_vars(Suspend) /\ WF_vars(Complete)
  /\ \A w \in Wakes : WF_vars(Read(w)) /\ WF_vars(Reset(w))

Spec == Init /\ [][Next]_vars /\ Fairness

TypeOK ==
  /\ run \in {"stored", "running", "suspending", "completing", "suspended", "complete"}
  /\ issued \in Nat
  /\ reply \in 0..issued
  /\ seen \subseteq arrived
  /\ arrived \subseteq Wakes
  /\ wake \in [Wakes -> {"none", "stored", "read", "ended"}]
  /\ expected \in [Wakes -> 0..issued]
  /\ crashes \in Nat

(* Exactly a run that has suspended or completed has a stored reply. *)
Replied == reply # 0 <=> run \in {"suspended", "complete"}

(* A wake never expects the final reply, so it can't take it away. *)
ExpectsSuspended == \A w \in Wakes :
  wake[w] = "read" => expected[w] # 0 /\ (expected[w] = reply => run = "suspended")

(* A result that a suspended run has missed still has its wake. *)
NoLostWake ==
  run \in {"suspending", "suspended"} =>
    \A w \in arrived \ seen : wake[w] \in {"stored", "read"}

(* A run suspends only when a result was missing. *)
SuspendsForAReason ==
  /\ run \in {"suspending", "suspended"} => seen # Wakes
  /\ run \in {"completing", "complete"} => seen = Wakes

Inv == TypeOK /\ Replied /\ ExpectsSuspended /\ NoLostWake /\ SuspendsForAReason

ResultIsFinal == [][(run = "complete") => (run' = "complete" /\ reply' = reply)]_vars

(* Once all results have arrived, the execution completes. *)
Completes == (arrived = Wakes) ~> (run = "complete")
===============================================================================
