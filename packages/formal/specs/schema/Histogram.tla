------------------------------ MODULE Histogram ------------------------------
(***************************************************************************)
(* The histogram of effect/Metric. An update finds the bucket of a value  *)
(* with a binary search over the sorted boundaries, and a read adds the   *)
(* buckets up. Metric promises that each bucket counts the observations   *)
(* that are at most its boundary.                                         *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANT Size
ASSUME SizeType == Size \in Nat

VARIABLES bounds, seen, counts, value, from, to, searching
vars == <<bounds, seen, counts, value, from, to, searching>>

Indexes == 0 .. (Size - 1)

Sorted == \A i, j \in Indexes : i <= j => bounds[i] <= bounds[j]

Init ==
  /\ bounds \in [Indexes -> Int]
  /\ Sorted
  /\ seen = <<>>
  /\ counts = [i \in 0 .. Size |-> 0]
  /\ value = 0
  /\ from = 0
  /\ to = 0
  /\ searching = FALSE

Observe(v) ==
  /\ ~searching
  /\ value' = v
  /\ from' = 0
  /\ to' = Size
  /\ searching' = TRUE
  /\ UNCHANGED <<bounds, seen, counts>>

Middle == from + ((to - from) \div 2)
Left == IF value <= bounds[Middle] THEN from ELSE Middle
Right == IF value <= bounds[Middle] THEN Middle ELSE to
IsLast == Right = Left + 1
Chosen == IF value <= bounds[Left] THEN Left ELSE Right

Narrow ==
  /\ searching
  /\ from # to
  /\ from' = IF IsLast THEN Chosen ELSE Left
  /\ to' = IF IsLast THEN Chosen ELSE Right
  /\ UNCHANGED <<bounds, seen, counts, value, searching>>

Record ==
  /\ searching
  /\ from = to
  /\ counts' = [counts EXCEPT ![from] = @ + 1]
  /\ seen' = Append(seen, value)
  /\ searching' = FALSE
  /\ UNCHANGED <<bounds, value, from, to>>

Next == (\E v \in Int : Observe(v)) \/ Narrow \/ Record

Spec == Init /\ [][Next]_vars /\ WF_vars(Narrow \/ Record)

(* A bucket holds the values up to its boundary that no earlier one holds. *)
InBucket(v, i) ==
  /\ i < Size => v <= bounds[i]
  /\ \A j \in 0 .. (i - 1) : bounds[j] < v

Cumulated[i \in Nat] == IF i = 0 THEN counts[0] ELSE Cumulated[i - 1] + counts[i]

EachInItsBucket ==
  \A i \in 0 .. Size : counts[i] = Cardinality({n \in 1 .. Len(seen) : InBucket(seen[n], i)})

CountsUpToTheBoundary ==
  \A i \in Indexes : Cumulated[i] = Cardinality({n \in 1 .. Len(seen) : seen[n] <= bounds[i]})

SearchEnds == searching ~> ~searching
=============================================================================
