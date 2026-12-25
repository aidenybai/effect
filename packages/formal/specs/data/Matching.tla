------------------------------ MODULE Matching ------------------------------
(***************************************************************************)
(* compareHashed of Equal.ts: how Equal.equals compares sets and maps, and *)
(* makeCompareSet and makeCompareMap compare with any equivalence.         *)
(*                                                                         *)
(* An item stands for its class: two items are equivalent if they are the  *)
(* same here.  Equal items have the same hash, and others may have it too. *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Classes, Hashes, MaxLength
ASSUME ConstantsNat == MaxLength \in Nat

VARIABLES self, that, hash,  \* what is compared
          i,                 \* the next item of self
          rest,              \* the positions in that that have no partner yet
          partner,           \* the partner of each earlier item of self, which the source doesn't keep
          answer
vars == <<self, that, hash, i, rest, partner, answer>>

Lists == UNION {[1..n -> Classes] : n \in 0..MaxLength}

Init ==
  /\ self \in Lists /\ that \in Lists /\ hash \in [Classes -> Hashes]
  /\ i = 1 /\ rest = 1..Len(that) /\ partner = <<>> /\ answer = "none"

Matches(j) == hash[that[j]] = hash[self[i]] /\ that[j] = self[i]
Next ==
  /\ answer = "none" /\ UNCHANGED <<self, that, hash>>
  /\ IF i > Len(self) THEN
       answer' = (IF rest = {} THEN "equal" ELSE "different") /\ UNCHANGED <<i, rest, partner>>
     ELSE IF \E j \in rest : Matches(j) THEN
       /\ \E j \in rest : /\ Matches(j) /\ rest' = rest \ {j}
                          /\ partner' = [k \in 1..i |-> IF k < i THEN partner[k] ELSE j]
       /\ i' = i + 1 /\ UNCHANGED answer
     ELSE answer' = "different" /\ UNCHANGED <<i, rest, partner>>
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

(* Both have the same items, as often as each other: the items can be paired off *)
SameItems ==
  \E g \in [1..Len(self) -> 1..Len(that)] :
    /\ \A k, l \in 1..Len(self) : g[k] = g[l] => k = l
    /\ \A j \in 1..Len(that) : \E k \in 1..Len(self) : g[k] = j
    /\ \A k \in 1..Len(self) : that[g[k]] = self[k]

AnswersRight == /\ answer = "equal" => SameItems
                /\ answer = "different" => ~SameItems
Answers == <>(answer # "none")
=============================================================================
