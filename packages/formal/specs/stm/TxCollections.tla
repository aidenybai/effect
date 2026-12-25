----------------------------- MODULE TxCollections -----------------------------
(***************************************************************************)
(* The operations of TxChunk on sequences and of TxHashSet on sets.        *)
(***************************************************************************)
EXTENDS Integers, Sequences

Min(a, b) == IF a <= b THEN a ELSE b

Taken(s, n) == SubSeq(s, 1, Min(n, Len(s)))

Dropped(s, n) == SubSeq(s, n + 1, Len(s))

(* The elements from start to end, without end, counted from 0. *)
Slice(s, start, end) == Taken(Dropped(s, start), end - start)

Difference(a, b) == {x \in a : x \notin b}
=============================================================================
