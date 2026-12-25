------------------------------ MODULE ChatReply ------------------------------
(* A reply that is written while its text arrives, by a post and then edits    *)
(* of the same message. A write takes all the text there is when it is sent,   *)
(* and one is out at a time.                                                   *)
EXTENDS Integers

CONSTANT Length  \* of the whole text

ASSUME LengthIsNat == Length \in Nat

VARIABLES
  upstream,  \* "open", "done" or "failed"
  arrived,   \* text that came from upstream
  shown,     \* what the platform shows
  sending,   \* what the write that is out will show, or None
  known,     \* what the platform confirmed
  outcome    \* "none", "ok" or "failed"

vars == <<upstream, arrived, shown, sending, known, outcome>>

None == -1

Init ==
  /\ upstream = "open" /\ arrived = 0
  /\ shown = 0 /\ sending = None /\ known = 0
  /\ outcome = "none"

Arrive ==
  /\ upstream = "open" /\ arrived < Length
  /\ arrived' = arrived + 1
  /\ UNCHANGED <<upstream, shown, sending, known, outcome>>

End ==
  /\ upstream = "open"
  /\ upstream' \in {"done", "failed"}
  /\ UNCHANGED <<arrived, shown, sending, known, outcome>>

Send ==
  /\ outcome = "none" /\ sending = None /\ known < arrived
  /\ sending' = arrived
  /\ UNCHANGED <<upstream, arrived, shown, known, outcome>>

Confirm ==
  /\ sending # None
  /\ shown' = sending /\ known' = sending /\ sending' = None
  /\ UNCHANGED <<upstream, arrived, outcome>>

(* An edit that didn't land is dropped while more will follow. *)
Drop ==
  /\ sending # None /\ known > 0 /\ upstream = "open"
  /\ sending' = None
  /\ UNCHANGED <<upstream, arrived, shown, known, outcome>>

(* The post, or the last edit, was refused. *)
Refuse ==
  /\ sending # None /\ outcome = "none"
  /\ sending' = None /\ outcome' = "failed"
  /\ UNCHANGED <<upstream, arrived, shown, known>>

Finish ==
  /\ outcome = "none" /\ sending = None
  /\ upstream # "open" /\ known = arrived
  /\ outcome' = IF upstream = "done" THEN "ok" ELSE "failed"
  /\ UNCHANGED <<upstream, arrived, shown, sending, known>>

Next == Arrive \/ End \/ Send \/ Confirm \/ Drop \/ Refuse \/ Finish

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(End) /\ WF_vars(Send) /\ WF_vars(Confirm \/ Refuse) /\ WF_vars(Finish)
-----------------------------------------------------------------------------
TypeOK ==
  /\ upstream \in {"open", "done", "failed"}
  /\ arrived \in 0..Length
  /\ shown \in 0..Length /\ known \in 0..Length
  /\ sending \in {None} \cup 1..Length
  /\ outcome \in {"none", "ok", "failed"}

(* What it takes for confirmed is what is there, and it came from upstream. *)
Honest == shown = known /\ known <= arrived /\ sending <= arrived

(* A write always adds text. *)
Adds == sending # None => sending > known

(* A reply that succeeds shows everything. *)
Delivered == outcome = "ok" => shown = arrived /\ upstream = "done" /\ sending = None

Over == outcome # "none" => sending = None

Inv == TypeOK /\ Honest /\ Adds /\ Delivered /\ Over

(* Text never disappears again. *)
Grows == [][shown' >= shown]_vars

Settles == <>(outcome # "none")
=============================================================================
