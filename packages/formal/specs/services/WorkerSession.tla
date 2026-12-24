---------------------------- MODULE WorkerSession -----------------------------
(* Messages to a worker that starts, runs and stops, again and again. What is *)
(* sent before it is ready waits in a buffer.                                 *)
EXTENDS Naturals

VARIABLES
  phase,
  sent,
  buffered,
  posted,
  dropped   \* buffered for a run that ended

vars == <<phase, sent, buffered, posted, dropped>>

Init ==
  /\ phase = "idle"
  /\ sent = 0 /\ buffered = 0 /\ posted = 0 /\ dropped = 0

Run ==
  /\ phase = "idle"
  /\ phase' = "starting"
  /\ UNCHANGED <<sent, buffered, posted, dropped>>

Connect ==
  /\ phase = "starting"
  /\ phase' = "ready"
  /\ posted' = posted + buffered
  /\ buffered' = 0
  /\ UNCHANGED <<sent, dropped>>

Post == posted' = posted + 1 /\ UNCHANGED buffered
Keep == buffered' = buffered + 1 /\ UNCHANGED posted

(* A worker that stops loses its port at some point. *)
Send ==
  /\ \/ phase \in {"idle", "starting"} /\ Keep
     \/ phase = "ready" /\ Post
     \/ phase = "stopping" /\ buffered = 0 /\ Post
     \/ phase = "stopping" /\ Keep
  /\ sent' = sent + 1
  /\ UNCHANGED <<phase, dropped>>

Stop ==
  /\ phase \in {"starting", "ready"}
  /\ phase' = "stopping"
  /\ UNCHANGED <<sent, buffered, posted, dropped>>

Discard ==
  /\ phase' = "idle"
  /\ dropped' = dropped + buffered
  /\ buffered' = 0
  /\ UNCHANGED <<sent, posted>>

End == phase = "stopping" /\ Discard

(* A run whose cleanup takes no time *)
Halt == phase \in {"starting", "ready"} /\ Discard

Next == Run \/ Connect \/ Send \/ Stop \/ End \/ Halt

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Connect) /\ WF_vars(End)
-----------------------------------------------------------------------------
Phases == {"idle", "starting", "ready", "stopping"}

TypeOK ==
  /\ phase \in Phases
  /\ sent \in Nat /\ buffered \in Nat /\ posted \in Nat /\ dropped \in Nat

(* Every message is in one place. *)
Accounted == sent = posted + buffered + dropped

(* A ready worker has everything that was sent for it. *)
NothingWaits == phase = "ready" => buffered = 0

Inv == TypeOK /\ Accounted /\ NothingWaits

(* Nothing waits for ever once the worker starts. *)
Emptied == phase = "starting" ~> buffered = 0
-----------------------------------------------------------------------------
(* For the model checker *)
Bound == sent <= 4
=============================================================================
