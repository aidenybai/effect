---------------------------- MODULE OtlpExporter ----------------------------
(***************************************************************************)
(* What effect/observability/OtlpExporter promises.  Items are numbered in *)
(* the order the exporter accepts them.  An item waits in the queue, then  *)
(* is part of one request, and is then sent or lost.  An item is lost when *)
(* its request fails, when any request fails while it is in the queue, and *)
(* when shutdown runs out of time.                                         *)
(*                                                                         *)
(* One step of the source can finish a request, start the next one and     *)
(* wake several flushes, so a step here can move every item.               *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Flushes

VARIABLES
  items,   \* the status of each accepted item
  flushes  \* for each flush: not called, the items it waits for, or returned

vars == <<items, flushes>>

Status == {"queued", "flying", "sent", "lost"}
Settled == {"sent", "lost"}

(* No way back: a sent item is never sent again. *)
Reaches(old, new) ==
  \/ new = old
  \/ old = "queued"
  \/ old = "flying" /\ new \in Settled

Init ==
  /\ items = <<>>
  /\ flushes = [f \in Flushes |-> [called |-> FALSE, upto |-> 0, returned |-> FALSE]]

ItemsMove ==
  /\ \E pushed \in {0, 1} : items' \in [1..Len(items) + pushed -> Status]
  /\ \A i \in 1..Len(items) : Reaches(items[i], items'[i])

FlushMoves(f) ==
  \/ flushes'[f] = flushes[f]
  \/ /\ ~flushes[f].called
     /\ flushes'[f].called
     /\ flushes'[f].upto = Len(items)
     /\ flushes'[f].returned \in BOOLEAN
  \/ /\ flushes[f].called
     /\ ~flushes[f].returned
     /\ flushes'[f] = [flushes[f] EXCEPT !.returned = TRUE]

Next ==
  /\ ItemsMove
  /\ flushes' \in [Flushes -> [called : BOOLEAN, upto : 0..Len(items), returned : BOOLEAN]]
  /\ \A f \in Flushes : FlushMoves(f)
  /\ \A f \in Flushes :
       flushes'[f].returned => \A i \in 1..flushes'[f].upto : items'[i] \in Settled

Spec == Init /\ [][Next]_vars

(* For TLC. *)
FewItems == Len(items) <= 3
=============================================================================
