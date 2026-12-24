----------------------------- MODULE MutableList -----------------------------
(***************************************************************************)
(* effect/MutableList: a list of buckets.  Elements are numbered by their  *)
(* place, so an appended one gets the number `top` and a prepended one     *)
(* gets `bottom`, and "in order" means "lowest first".                     *)
(*                                                                         *)
(*   items    what is in the list                                          *)
(*   firsts   the first remaining element of each bucket                   *)
(*   length   the counter that the implementation keeps                    *)
(*   out      what the last call returned                                  *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxItems, MaxBatch

ASSUME ConstantTypes == MaxItems \in Nat /\ MaxBatch \in Nat

VARIABLES items, firsts, length, out, top, bottom

vars == <<items, firsts, length, out, top, bottom>>

Init ==
  /\ items = {} /\ firsts = {} /\ out = {}
  /\ length = 0
  /\ top = 1 /\ bottom = 0

(* New elements go into the last bucket or into a new one. *)
Append(n) ==
  /\ items' = items \cup top..(top + n - 1)
  /\ firsts' = firsts \cup {top} \/ (firsts' = firsts /\ items # {})
  /\ length' = length + n
  /\ top' = top + n
  /\ out' = {} /\ bottom' = bottom

Prepend(n) ==
  /\ items' = items \cup (bottom - n + 1)..bottom
  /\ firsts' = firsts \cup {bottom - n + 1}
  /\ length' = length + n
  /\ bottom' = bottom - n
  /\ out' = {} /\ top' = top

(* The first n elements leave, or all of them if there are fewer. *)
TakeN(n, isVoid) ==
  \E S \in SUBSET items :
    /\ \A s \in S, i \in items \ S : s < i
    /\ Cardinality(S) = IF n < length THEN n ELSE length
    /\ items' = items \ S
    /\ firsts' = {i \in items \ S : i \in firsts \/ \A j \in items \ S : i <= j}
    /\ length' = length - Cardinality(S)
    /\ out' = IF isVoid THEN {} ELSE S
    /\ UNCHANGED <<top, bottom>>

(* `filter`, `remove` and `clear`: what stays is in one bucket. *)
Keep(S) ==
  /\ items' = S
  /\ firsts' = {i \in S : \A j \in S : i <= j}
  /\ length' = Cardinality(S)
  /\ out' = {} /\ UNCHANGED <<top, bottom>>

Next ==
  \/ \E n \in 1..MaxBatch : top - bottom + n <= MaxItems + 1 /\ (Append(n) \/ Prepend(n))
  \/ \E n \in 0..MaxItems, isVoid \in BOOLEAN : TakeN(n, isVoid)
  \/ \E S \in SUBSET items : Keep(S)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------

TypeOK ==
  /\ IsFiniteSet(items) /\ items \subseteq Int
  /\ firsts \subseteq items
  /\ length \in Nat /\ top \in Int /\ bottom \in Int

(* The numbers that `append` and `prepend` give keep the order. *)
Fresh == bottom < top /\ \A i \in items : bottom < i /\ i < top

LengthIsRight == length = Cardinality(items)

(* The list starts with a bucket that isn't used up. *)
FirstBucketHasFirst == items # {} => \E i \in firsts : \A j \in items : i <= j

Inv == TypeOK /\ Fresh /\ LengthIsRight /\ FirstBucketHasFirst

(* What was taken came before all that is left, and nothing is lost. *)
TakesInOrder ==
  [][out' # {} => /\ items = items' \cup out'
                  /\ \A i \in out', j \in items' : i < j]_vars
=============================================================================
