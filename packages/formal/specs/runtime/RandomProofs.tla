---------------------------- MODULE RandomProofs -----------------------------
(***************************************************************************)
(* The arithmetic of effect/Random without bounds.  A draw is the fraction *)
(* n / d with 0 <= n < d, so Pick is Math.floor(draw * size).              *)
(***************************************************************************)
EXTENDS Integers, TLAPS

Pick(n, d, size) == (n * size) \div d

THEOREM PickInRange ==
  ASSUME NEW d \in Nat \ {0}, NEW n \in 0..(d - 1), NEW size \in Nat \ {0}
  PROVE  Pick(n, d, size) \in 0..(size - 1)
<1> DEFINE q == Pick(n, d, size)
<1>1. n * size \in Nat
  OBVIOUS
<1>2. q \in Int /\ d * q <= n * size /\ n * size < d * q + d
  BY <1>1 DEF Pick
<1>3. n * size < d * size
  OBVIOUS
<1>4. q >= 0
  BY <1>1, <1>2
<1>5. q < size
  <2>1. d * q < d * size
    BY <1>2, <1>3
  <2> QED BY <2>1, <1>2
<1> QED BY <1>2, <1>4, <1>5

(* nextIntBetween with integer bounds, inclusive and half open. *)
THEOREM IntBetween ==
  ASSUME NEW d \in Nat \ {0}, NEW n \in 0..(d - 1), NEW min \in Int, NEW max \in Int
  PROVE  /\ min <= max => Pick(n, d, max - min + 1) + min \in min..max
         /\ min < max => Pick(n, d, max - min) + min \in min..(max - 1)
<1>1. ASSUME min <= max PROVE Pick(n, d, max - min + 1) + min \in min..max
  <2>1. max - min + 1 \in Nat \ {0}
    BY <1>1
  <2>2. Pick(n, d, max - min + 1) \in 0..(max - min + 1 - 1)
    BY <2>1, PickInRange
  <2> QED BY <2>2
<1>2. ASSUME min < max PROVE Pick(n, d, max - min) + min \in min..(max - 1)
  <2>1. max - min \in Nat \ {0}
    BY <1>2
  <2>2. Pick(n, d, max - min) \in 0..(max - min - 1)
    BY <2>1, PickInRange
  <2> QED BY <2>2
<1> QED BY <1>1, <1>2

(* A step of shuffle swaps two places of the buffer. *)
Swap(buffer, i, j) == [buffer EXCEPT ![i] = buffer[j], ![j] = buffer[i]]

Permutation(buffer, S) ==
  /\ buffer \in [S -> S]
  /\ \A i, j \in S : buffer[i] = buffer[j] => i = j
  /\ \A v \in S : \E i \in S : buffer[i] = v

(* The buffer holds places of the input, so shuffle keeps every element once. *)
THEOREM SwapPermutes ==
  ASSUME NEW S, NEW buffer, Permutation(buffer, S), NEW i \in S, NEW j \in S
  PROVE  Permutation(Swap(buffer, i, j), S)
<1> DEFINE new == Swap(buffer, i, j)
<1>1. new \in [S -> S]
  BY DEF Permutation, Swap
<1>2. new[i] = buffer[j] /\ new[j] = buffer[i] /\ \A k \in S \ {i, j} : new[k] = buffer[k]
  BY DEF Permutation, Swap
<1>3. \A k, l \in S : new[k] = new[l] => k = l
  <2> SUFFICES ASSUME NEW k \in S, NEW l \in S, new[k] = new[l] PROVE k = l
    OBVIOUS
  <2>1. \A m, n \in S : buffer[m] = buffer[n] => m = n
    BY DEF Permutation
  <2> HIDE DEF new
  <2>2. CASE k \in {i, j} /\ l \in {i, j}
    BY <1>2, <2>1, <2>2
  <2>3. CASE k \in {i, j} /\ l \notin {i, j}
    BY <1>2, <2>1, <2>3
  <2>4. CASE k \notin {i, j} /\ l \in {i, j}
    BY <1>2, <2>1, <2>4
  <2>5. CASE k \notin {i, j} /\ l \notin {i, j}
    BY <1>2, <2>1, <2>5
  <2> QED BY <2>2, <2>3, <2>4, <2>5
<1>4. ASSUME NEW v \in S PROVE \E k \in S : new[k] = v
  <2>1. PICK k \in S : buffer[k] = v
    BY DEF Permutation
  <2> QED BY <2>1, <1>2
<1> QED BY <1>1, <1>3, <1>4 DEF Permutation
=============================================================================
