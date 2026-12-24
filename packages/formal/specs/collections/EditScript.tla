----------------------------- MODULE EditScript -----------------------------
(***************************************************************************)
(* Any edit script that TextDiff.diff may give.  It walks both sequences   *)
(* and pairs an item with an equal one, deletes it or inserts it.          *)
(* `applied` is what TextDiff.apply makes of the script so far, `inverted` *)
(* what its inverse makes of the target.  A pair saves two edits, so the   *)
(* script with the most pairs has the fewest edits.                        *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Items, MaxLength

VARIABLES before, after, i, j, applied, inverted, pairs, edits

vars == <<before, after, i, j, applied, inverted, pairs, edits>>

Bounded == UNION {[1..n -> Items] : n \in 0..MaxLength}

Init ==
  /\ before \in Bounded /\ after \in Bounded
  /\ i = 0 /\ j = 0
  /\ applied = <<>> /\ inverted = <<>>
  /\ pairs = 0 /\ edits = 0

Equal ==
  /\ i < Len(before) /\ j < Len(after)
  /\ before[i + 1] = after[j + 1]
  /\ i' = i + 1 /\ j' = j + 1
  /\ applied' = Append(applied, before[i + 1])
  /\ inverted' = Append(inverted, after[j + 1])
  /\ pairs' = pairs + 1
  /\ UNCHANGED <<before, after, edits>>

Delete ==
  /\ i < Len(before)
  /\ i' = i + 1
  /\ inverted' = Append(inverted, before[i + 1])
  /\ edits' = edits + 1
  /\ UNCHANGED <<before, after, j, applied, pairs>>

Insert ==
  /\ j < Len(after)
  /\ j' = j + 1
  /\ applied' = Append(applied, after[j + 1])
  /\ edits' = edits + 1
  /\ UNCHANGED <<before, after, i, inverted, pairs>>

Next == Equal \/ Delete \/ Insert

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ before \in Seq(Items) /\ after \in Seq(Items)
  /\ i \in 0..Len(before) /\ j \in 0..Len(after)
  /\ applied \in Seq(Items) /\ inverted \in Seq(Items)
  /\ pairs \in Nat /\ edits \in Nat

Follows(result, source, count) == Len(result) = count /\ \A k \in 1..count : result[k] = source[k]

Inv ==
  /\ TypeOK
  /\ Follows(applied, after, j)
  /\ Follows(inverted, before, i)
  /\ edits + 2 * pairs = i + j

IsDone == i = Len(before) /\ j = Len(after)

RoundTrip == IsDone => applied = after /\ inverted = before

Cost == IsDone => edits = Len(before) + Len(after) - 2 * pairs
=============================================================================
