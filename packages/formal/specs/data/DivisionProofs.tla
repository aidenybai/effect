--------------------------- MODULE DivisionProofs ---------------------------
(* What the proofs of durations, dates and sizes need of \div and % *)
EXTENDS Integers, TLAPS

LEMMA DivMod ==
  ASSUME NEW v \in Int, NEW g \in Nat, g > 0
  PROVE  v = (v \div g) * g + (v % g) /\ v \div g \in Int /\ v % g \in 0..(g - 1) /\ (v >= 0 => v \div g >= 0)
<1>1. v \div g \in Int /\ v % g \in 0..(g - 1) /\ (v >= 0 => v \div g >= 0)
  OBVIOUS
<1>2. v = (v \div g) * g + (v % g)
  OBVIOUS
<1> QED BY <1>1, <1>2

(* A quotient is known from one way to divide *)
LEMMA DivModUnique ==
  ASSUME NEW g \in Nat, g > 0, NEW i \in Int, NEW j \in Int, NEW s \in 0..(g - 1), NEW t \in 0..(g - 1),
         i * g + s = j * g + t
  PROVE  i = j /\ s = t
<1>1. (i - j) * g = t - s
  <2>1. (i - j) * g = i * g - j * g /\ i * g \in Int /\ j * g \in Int
    OBVIOUS
  <2> QED BY <2>1
<1>2. \A k \in Int : (k >= 1 => k * g >= g) /\ (k <= -1 => k * g <= -g) /\ (k = 0 => k * g = 0)
  <2> SUFFICES ASSUME NEW k \in Int PROVE (k >= 1 => k * g >= g) /\ (k <= -1 => k * g <= -g) /\ (k = 0 => k * g = 0)
    OBVIOUS
  <2>1. (k - 1) * g = k * g - g /\ (-1 - k) * g = -g - k * g /\ k * g \in Int
    OBVIOUS
  <2>2. \A u, v \in Nat : u * v >= 0
    OBVIOUS
  <2>3. (k >= 1 => (k - 1) * g >= 0) /\ (k <= -1 => (-1 - k) * g >= 0)
    BY <2>2
  <2> QED BY <2>1, <2>3
<1>3. i - j \in Int /\ ~(i - j >= 1) /\ ~(i - j <= -1)
  BY <1>1, <1>2
<1>4. i - j = 0
  BY <1>3
<1> QED BY <1>1, <1>2, <1>4

(* Dividing what a longer unit of k short ones leaves *)
LEMMA Nested ==
  ASSUME NEW a \in Nat, NEW k \in Nat, k > 0, NEW g \in Nat, g > 0, NEW u \in Nat, u = k * g
  PROVE  /\ (a % u) \div g \in 0..(k - 1) /\ a % g \in 0..(g - 1)
         /\ a % u = ((a % u) \div g) * g + (a % g)
<1> DEFINE q == a \div u  t == a % u  i == t \div g  s == t % g
<1>1. u > 0
  <2>1. \A x, y \in Nat : x > 0 /\ y > 0 => x * y > 0
    OBVIOUS
  <2> QED BY <2>1
<1>2. a = q * u + t /\ q \in Int /\ t \in 0..(u - 1)
  BY <1>1, DivMod
<1> HIDE DEF q, t
<1>3. t = i * g + s /\ i \in Int /\ s \in 0..(g - 1) /\ i >= 0
  BY <1>2, DivMod
<1> HIDE DEF i, s
<1>4. a % g = s
  <2>1. a = (q * k + i) * g + s
    <3>1. (q * k + i) * g = q * (k * g) + i * g /\ q * (k * g) \in Int /\ i * g \in Int
      BY <1>2, <1>3
    <3> DEFINE A == q * (k * g)  B == i * g
    <3>2. A \in Int /\ B \in Int /\ a = A + t /\ t = B + s
      BY <1>2, <1>3, <3>1
    <3> HIDE DEF A, B
    <3>3. a = (A + B) + s
      BY <1>3, <3>2
    <3> QED BY <3>1, <3>3 DEF A, B
  <2>2. a = (a \div g) * g + (a % g) /\ a \div g \in Int /\ a % g \in 0..(g - 1)
    BY DivMod
  <2> QED BY <1>2, <1>3, <2>1, <2>2, DivModUnique, q * k + i \in Int
<1>5. i <= k - 1
  <2>1. ASSUME i >= k PROVE FALSE
    <3>1. (i - k) * g >= 0
      <4>1. \A x, y \in Nat : x * y >= 0
        OBVIOUS
      <4> QED BY <1>3, <2>1, <4>1, i - k \in Nat
    <3>2. (i - k) * g = i * g - k * g /\ i * g \in Int /\ k * g \in Int
      BY <1>3
    <3>3. i * g >= u
      BY <3>1, <3>2
    <3> QED BY <1>2, <1>3, <3>2, <3>3
  <2> QED BY <1>3, <2>1
<1> QED BY <1>3, <1>4, <1>5 DEF t, i
=============================================================================
