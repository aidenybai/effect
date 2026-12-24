-------------------------- MODULE ByteRangeProofs ----------------------------
EXTENDS ByteRange, TLAPS

THEOREM BetweenIsExact ==
  ASSUME NEW size \in Nat, NEW first \in Nat, NEW last \in Nat
  PROVE  /\ (first > last \/ first >= size) <=> Between(first, last, size) = {}
         /\ first <= last /\ first < size =>
              /\ Bytes(BetweenRange(first, last, size)) = Between(first, last, size)
              /\ Count(BetweenRange(first, last, size)) \in 1..size - first
<1>1. first <= last /\ first < size => first \in Between(first, last, size)
  BY DEF Between
<1> QED BY <1>1 DEF Between, BetweenRange, Bytes, Count

THEOREM FromIsExact ==
  ASSUME NEW size \in Nat, NEW first \in Nat
  PROVE  /\ first >= size <=> From(first, size) = {}
         /\ first < size =>
              /\ Bytes(FromRange(first, size)) = From(first, size)
              /\ Count(FromRange(first, size)) \in 1..size
<1>1. first < size => first \in From(first, size)
  BY DEF From
<1> QED BY <1>1 DEF From, FromRange, Bytes, Count

THEOREM SuffixIsExact ==
  ASSUME NEW size \in Nat, NEW length \in Nat
  PROVE  /\ (length = 0 \/ size = 0) <=> Suffix(length, size) = {}
         /\ length > 0 /\ size > 0 =>
              /\ Bytes(SuffixRange(length, size)) = Suffix(length, size)
              /\ Count(SuffixRange(length, size)) \in 1..length
<1>1. length > 0 /\ size > 0 => size - 1 \in Suffix(length, size)
  BY DEF Suffix
<1> QED BY <1>1 DEF Suffix, SuffixRange, Bytes, Count
=============================================================================
