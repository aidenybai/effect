----------------------------- MODULE ChatHistory ------------------------------
(* Calls to one chat take turns. Each asks with the whole history before it,  *)
(* and adds its question and the answer to the end.                           *)
EXTENDS Integers

CONSTANTS Calls, Streams

ASSUME StreamsAreCalls == Streams \subseteq Calls

VARIABLES
  phase,
  size,   \* turns in the history
  place,  \* the turn of a call in the history, or 0
  saw     \* turns that a call was asked with

vars == <<phase, size, place, saw>>

Init ==
  /\ phase = [c \in Calls |-> "new"]
  /\ size = 0
  /\ place = [c \in Calls |-> 0]
  /\ saw = [c \in Calls |-> 0]

Ask(c) ==
  /\ phase[c] = "new"
  /\ \A other \in Calls : phase[other] # "asking"
  /\ phase' = [phase EXCEPT ![c] = "asking"]
  /\ saw' = [saw EXCEPT ![c] = size]
  /\ UNCHANGED <<size, place>>

GiveUp(c) ==
  /\ phase[c] = "new"
  /\ phase' = [phase EXCEPT ![c] = "over"]
  /\ UNCHANGED <<size, place, saw>>

Keep(c) ==
  /\ phase[c] = "asking"
  /\ phase' = [phase EXCEPT ![c] = "over"]
  /\ size' = size + 1
  /\ place' = [place EXCEPT ![c] = size + 1]
  /\ UNCHANGED saw

(* A call that fails leaves nothing. A stream keeps what it got so far. *)
Drop(c) ==
  /\ phase[c] = "asking" /\ c \notin Streams
  /\ phase' = [phase EXCEPT ![c] = "over"]
  /\ UNCHANGED <<size, place, saw>>

(* A stream that is interrupted while it waits still takes its turn, *)
(* but asks nothing.                                                  *)
Skip(c) ==
  /\ phase[c] = "new" /\ c \in Streams
  /\ \A other \in Calls : phase[other] # "asking"
  /\ phase' = [phase EXCEPT ![c] = "over"]
  /\ saw' = [saw EXCEPT ![c] = size]
  /\ size' = size + 1
  /\ place' = [place EXCEPT ![c] = size + 1]

Next ==
  \E c \in Calls : Ask(c) \/ GiveUp(c) \/ Keep(c) \/ Drop(c) \/ Skip(c)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ \A c \in Calls : WF_vars(Keep(c))
-----------------------------------------------------------------------------
TypeOK ==
  /\ phase \in [Calls -> {"new", "asking", "over"}]
  /\ size \in Nat
  /\ place \in [Calls -> Nat]
  /\ saw \in [Calls -> Nat]

TakesTurns ==
  \A a, b \in Calls : phase[a] = "asking" /\ phase[b] = "asking" => a = b

(* The history doesn't change under a call. *)
UpToDate == \A c \in Calls : phase[c] = "asking" => saw[c] = size

(* A turn follows exactly what its call was asked with. *)
Follows ==
  \A c \in Calls :
    /\ place[c] # 0 => place[c] = saw[c] + 1 /\ phase[c] = "over"
    /\ place[c] <= size

(* No turn takes the place of another. *)
Apart == \A a, b \in Calls : place[a] = place[b] /\ place[a] # 0 => a = b

Inv == TypeOK /\ TakesTurns /\ UpToDate /\ Follows /\ Apart

(* What is in the history stays where it is. *)
Grows ==
  [][size' >= size /\ \A c \in Calls : place[c] # 0 => place'[c] = place[c]]_vars

Ends == \A c \in Calls : phase[c] = "asking" ~> phase[c] # "asking"
=============================================================================
