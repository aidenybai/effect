----------------------------- MODULE ArrayPatch -----------------------------
(***************************************************************************)
(* The patch that JsonPatch.get makes for two arrays, as JsonPatch.apply   *)
(* runs it.  It fixes the items that both have, then takes the rest off    *)
(* from the end or adds what is missing at the end.  So each index means   *)
(* the same place to `get` and to `apply`.                                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Items, MaxLength

VARIABLES target, document, fixed

vars == <<target, document, fixed>>

Bounded == UNION {[1..n -> Items] : n \in 0..MaxLength}

Init == target \in Bounded /\ document \in Bounded /\ fixed = 0

IsShared(index) == index <= Len(target) /\ index <= Len(document)

Fix ==
  /\ IsShared(fixed + 1)
  /\ document' = [document EXCEPT ![fixed + 1] = target[fixed + 1]]
  /\ fixed' = fixed + 1
  /\ UNCHANGED target

Remove ==
  /\ ~IsShared(fixed + 1)
  /\ Len(document) > Len(target)
  /\ document' = SubSeq(document, 1, Len(document) - 1)
  /\ UNCHANGED <<target, fixed>>

Add ==
  /\ ~IsShared(fixed + 1)
  /\ Len(document) < Len(target)
  /\ document' = Append(document, target[Len(document) + 1])
  /\ fixed' = fixed + 1
  /\ UNCHANGED target

Next == Fix \/ Remove \/ Add

Spec == Init /\ [][Next]_vars

TypeOK == target \in Seq(Items) /\ document \in Seq(Items) /\ fixed \in Nat

Inv ==
  /\ TypeOK
  /\ fixed <= Len(target) /\ fixed <= Len(document)
  /\ \A index \in 1..fixed : document[index] = target[index]

IsDone == ~IsShared(fixed + 1) /\ Len(document) = Len(target)

RoundTrip == IsDone => document = target

(* The patch never stops before the end. *)
Ends == IsDone \/ ENABLED Next
=============================================================================
