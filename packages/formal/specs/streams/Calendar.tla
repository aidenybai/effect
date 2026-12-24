------------------------------- MODULE Calendar -------------------------------
(***************************************************************************)
(* The search of Cron.next.  A time is a pair of a high and a low field,   *)
(* such as a day and the minute in it, and a rule allows some values of    *)
(* each.  When a field isn't allowed, the search jumps to the next value   *)
(* that is, or carries into the higher field and starts again with the     *)
(* first low value.  Cron.prev is the mirror image.                        *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS
  Radix,      (* the number of values of the low field                     *)
  Low,        (* the values allowed for it                                 *)
  High        (* the values allowed for the high field                     *)

ASSUME Constants ==
  /\ Radix \in Nat \ {0}
  /\ Low \subseteq 0..(Radix - 1)
  /\ Low # {}
  /\ High \subseteq Nat

VARIABLES
  high0, low0,   (* the start                                              *)
  high, low,     (* where the search is                                    *)
  isDone

vars == <<high0, low0, high, low, isDone>>

IsFirst(x) == x \in Low /\ \A y \in Low : x <= y

IsBehind(x, y) == y \in Low /\ x < y /\ \A z \in Low : x < z => y <= z

CONSTANT Horizon

(* The search starts one tick behind the start.                            *)
Init ==
  /\ high0 \in 0..Horizon
  /\ low0 \in 0..(Radix - 1)
  /\ IF low0 + 1 = Radix
     THEN high = high0 + 1 /\ low = 0
     ELSE high = high0 /\ low = low0 + 1
  /\ isDone = FALSE

Jump ==
  /\ ~isDone
  /\ low \notin Low
  /\ low' \in 0..(Radix - 1)
  /\ IsBehind(low, low')
  /\ UNCHANGED <<high0, low0, high, isDone>>

Carry ==
  /\ ~isDone
  /\ (low \notin Low /\ \A y \in Low : y <= low) \/ (low \in Low /\ high \notin High)
  /\ low' \in 0..(Radix - 1)
  /\ IsFirst(low')
  /\ high' = high + 1
  /\ UNCHANGED <<high0, low0, isDone>>

Find ==
  /\ ~isDone
  /\ low \in Low
  /\ high \in High
  /\ isDone' = TRUE
  /\ UNCHANGED <<high0, low0, high, low>>

Next == Jump \/ Carry \/ Find

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

Before(h1, l1, h2, l2) == h1 < h2 \/ (h1 = h2 /\ l1 < l2)

TypeOK ==
  /\ high0 \in Nat
  /\ low0 \in 0..(Radix - 1)
  /\ high \in Nat
  /\ low \in 0..(Radix - 1)
  /\ isDone \in BOOLEAN

(* The result is strictly behind the start.                                *)
Later == Before(high0, low0, high, low)

(* No time that the rule allows lies between the start and the search, so  *)
(* the result is the nearest one.                                          *)
NothingSkipped == \A h \in High, l \in Low :
  Before(high0, low0, h, l) => ~Before(h, l, high, low)

Matches == isDone => high \in High /\ low \in Low

(* The search ends when the rule allows a day behind the start.            *)
Finds == (\E h \in High : high0 < h) => <>isDone
===============================================================================
