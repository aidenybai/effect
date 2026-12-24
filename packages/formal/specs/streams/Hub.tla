---------------------------------- MODULE Hub ---------------------------------
(***************************************************************************)
(* Stream.broadcastN with the strategy "suspend": one producer pulls the   *)
(* source and shows each element to every consumer.  Consumer c takes at   *)
(* most quota[c] elements and then leaves.                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS
  Consumers,   (* the number of consumers                                  *)
  Elements,    (* the source produces 1..Elements                          *)
  Capacity

ASSUME Constants == Consumers \in Nat /\ Elements \in Nat /\ Capacity \in Nat

Ids == 1..Consumers

VARIABLES quota, pulled, out, ended, closed

vars == <<quota, pulled, out, ended, closed>>

Init ==
  /\ quota = [c \in Ids |-> 0]
  /\ pulled = 0
  /\ out = [c \in Ids |-> <<>>]
  /\ ended = [c \in Ids |-> FALSE]
  /\ closed = FALSE

Start(q) ==
  /\ quota = [c \in Ids |-> 0]
  /\ quota' = q
  /\ UNCHANGED <<pulled, out, ended, closed>>

(* The producer waits for the slowest consumer that is still there, and    *)
(* never for one that has left.                                            *)
Produce ==
  \/ pulled' = pulled
  \/ /\ pulled < Elements
     /\ pulled' = pulled + 1
     /\ \A c \in Ids : ~ended'[c] => pulled' <= Len(out[c]) + Capacity + 1

Consume(c) ==
  /\ \/ out'[c] = out[c]
     \/ /\ ~ended[c]
        /\ Len(out[c]) < quota[c]
        /\ Len(out[c]) < pulled'
        /\ out'[c] = Append(out[c], Len(out[c]) + 1)
  /\ ended[c] => ended'[c]
  /\ ended'[c] => Len(out'[c]) = quota[c]

Work ==
  /\ \E c \in Ids : quota[c] /= 0
  /\ UNCHANGED quota
  /\ ended' \in [Ids -> BOOLEAN]
  /\ Produce
  /\ \E next \in [Ids -> 0..1] :
       out' = [c \in Ids |-> IF next[c] = 1 THEN Append(out[c], Len(out[c]) + 1) ELSE out[c]]
  /\ \A c \in Ids : Consume(c)
  /\ closed' \in {closed, TRUE}
  /\ closed' => pulled' = Elements \/ \A c \in Ids : ended'[c]

Next == (\E q \in [Ids -> 1..Elements] : Start(q)) \/ Work

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ quota \in [Ids -> 0..Elements]
  /\ pulled \in 0..Elements
  /\ out \in [Ids -> Seq(Nat)]
  /\ ended \in [Ids -> BOOLEAN]
  /\ closed \in BOOLEAN

(* Every consumer sees the source from its start, in order, with no        *)
(* element lost and none twice.                                            *)
SameElements == \A c \in Ids :
  /\ Len(out[c]) <= pulled
  /\ Len(out[c]) <= quota[c]
  /\ \A i \in 1..Len(out[c]) : out[c][i] = i

(* A full hub and one element that waits in front of it.                   *)
Backpressure == \A c \in Ids : ~ended[c] => pulled <= Len(out[c]) + Capacity + 1

(* A consumer ends only behind its last element.                           *)
Complete == \A c \in Ids : ended[c] => Len(out[c]) = quota[c]

ClosedInv == closed => pulled = Elements \/ \A c \in Ids : ended[c]

NotStarted == (\A c \in Ids : quota[c] = 0) => pulled = 0 /\ \A c \in Ids : ~ended[c]

Inv == TypeOK /\ NotStarted /\ SameElements /\ Backpressure /\ Complete /\ ClosedInv
===============================================================================
