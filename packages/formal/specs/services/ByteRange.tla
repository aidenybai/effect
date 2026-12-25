------------------------------ MODULE ByteRange ------------------------------
(* The bytes that a `Range` header of RFC 9110 selects, and how              *)
(* HttpStaticServer computes them.                                           *)
EXTENDS Integers

(* `bytes=first-last`, `bytes=first-` and `bytes=-suffix` *)
Between(first, last, size) == {i \in 0..size - 1: first <= i /\ i <= last}
From(first, size) == {i \in 0..size - 1: first <= i}
Suffix(length, size) == {i \in 0..size - 1: i >= size - length}

IsSatisfiable(range) == range.start <= range.end
BetweenRange(first, last, size) == [start |-> first, end |-> IF last < size THEN last ELSE size - 1]
FromRange(first, size) == [start |-> first, end |-> size - 1]
SuffixRange(length, size) == [start |-> IF size > length THEN size - length ELSE 0, end |-> size - 1]

Bytes(range) == range.start..range.end
Count(range) == range.end - range.start + 1
=============================================================================
