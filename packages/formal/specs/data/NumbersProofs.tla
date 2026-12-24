--------------------------- MODULE NumbersProofs ---------------------------
EXTENDS Numbers, PowersProofs, DivisionProofs

(* An integer c * f, split by d *)
LEMMA Nearest ==
  ASSUME NEW n \in Int, NEW d \in Nat, d > 0, NEW k \in Int, k = (2 * n + d) \div (2 * d)
  PROVE  2 * (k * d - n) <= d /\ 2 * (n - k * d) < d
<1> DEFINE g == 2 * d  v == 2 * n + d
<1>1. g \in Nat /\ g > 0 /\ v \in Int
  OBVIOUS
<1>2. v = k * g + (v % g) /\ v % g \in 0..(g - 1)
  BY <1>1, DivMod
<1>3. k * g = 2 * (k * d) /\ k * d \in Int
  OBVIOUS
<1> DEFINE r == v % g  z == k * d
<1>4. v = 2 * z + r /\ r \in Int /\ 0 <= r /\ r < g /\ z \in Int
  BY <1>1, <1>2, <1>3
<1> HIDE DEF r, z
<1>5. 2 * n + d = 2 * z + r /\ r < 2 * d
  BY <1>4
<1> QED BY <1>4, <1>5 DEF z

LEMMA Close ==
  ASSUME NEW x \in Int, NEW y \in Int, NEW u \in Int, NEW v \in Int, NEW d \in Nat,
         u <= v, 2 * (x - u) <= d, 2 * (v - y) < d
  PROVE  x < y + d
  OBVIOUS

LEMMA NextMultiple ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW d \in Nat, a >= b + 1
  PROVE  a * d >= b * d + d
<1> DEFINE m == a - b - 1
<1>1. m \in Nat /\ a = b + m + 1
  OBVIOUS
<1>2. m * d >= 0 /\ m * d \in Int /\ b * d \in Int
  <2>1. \A x, y \in Nat : x * y >= 0
    OBVIOUS
  <2> QED BY <1>1, <2>1
<1>3. (b + m + 1) * d = b * d + m * d + d
  BY <1>1
<1> HIDE DEF m
<1> QED BY <1>1, <1>2, <1>3

(* No other integer is nearest *)
LEMMA NearestIsUnique ==
  ASSUME NEW n \in Int, NEW d \in Nat, d > 0, NEW k \in Int, NEW m \in Int,
         2 * (k * d - n) <= d, 2 * (n - k * d) < d, 2 * (m * d - n) <= d, 2 * (n - m * d) < d
  PROVE  k = m
<1>1. k * d < m * d + d /\ m * d < k * d + d
  BY Close, k * d \in Int, m * d \in Int, n <= n
<1>2. ~(k >= m + 1) /\ ~(m >= k + 1)
  BY <1>1, NextMultiple, k * d \in Int, m * d \in Int
<1> QED BY <1>2

LEMMA Ten == \A p \in Nat : Pow(10, p) \in Nat /\ Pow(10, p) > 0
  BY PowType

THEOREM RoundIsNearestInteger ==
  ASSUME NEW c \in Int, NEW d \in Nat, d > 0, NEW p \in Nat
  PROVE  RoundAt(c, d, p) \in Int /\ IsNearest(c, d, Pow(10, p), RoundAt(c, d, p))
<1> DEFINE n == c * Pow(10, p)
<1>1. n \in Int
  BY Ten
<1>2. RoundAt(c, d, p) = (2 * n + d) \div (2 * d)
  BY DEF RoundAt
<1> HIDE DEF n
<1>3. (2 * n + d) \div (2 * d) \in Int
  BY <1>1, 2 * d \in Nat, 2 * d > 0, 2 * n + d \in Int, DivMod
<1>4. LET k == RoundAt(c, d, p) IN 2 * (k * d - n) <= d /\ 2 * (n - k * d) < d
  BY <1>1, <1>2, <1>3, Nearest
<1> QED BY <1>2, <1>3, <1>4 DEF IsNearest, n

(* A number with p decimals or fewer stays as it is: c / d = m / 10 ** p *)
THEOREM RoundKeepsShorter ==
  ASSUME NEW c \in Int, NEW d \in Nat, d > 0, NEW p \in Nat, NEW m \in Int, c * Pow(10, p) = m * d
  PROVE  RoundAt(c, d, p) = m
<1> DEFINE n == c * Pow(10, p)  k == RoundAt(c, d, p)
<1>1. n \in Int /\ k \in Int /\ 2 * (k * d - n) <= d /\ 2 * (n - k * d) < d
  BY Ten, RoundIsNearestInteger DEF IsNearest
<1>2. n = m * d /\ m * d \in Int
  OBVIOUS
<1>3. 2 * (m * d - n) <= d /\ 2 * (n - m * d) < d
  BY <1>1, <1>2
<1> HIDE DEF n, k
<1>4. k = m
  BY <1>1, <1>3, NearestIsUnique
<1> QED BY <1>4 DEF k

(* so rounding again, with the same precision or more, changes nothing *)
THEOREM RoundTwice ==
  ASSUME NEW c \in Int, NEW d \in Nat, d > 0, NEW p \in Nat, NEW more \in Nat
  PROVE  RoundAt(RoundAt(c, d, p), Pow(10, p), p + more) = RoundAt(c, d, p) * Pow(10, more)
<1> DEFINE k == RoundAt(c, d, p)
<1>1. k \in Int
  BY RoundIsNearestInteger
<1> HIDE DEF k
<1>2. Pow(10, p + more) = Pow(10, p) * Pow(10, more) /\ p + more \in Nat
  BY PowSum
<1>3. \A x, y \in Int : k * (x * y) = (k * y) * x /\ k * y \in Int
  BY <1>1
<1>4. k * Pow(10, p + more) = (k * Pow(10, more)) * Pow(10, p) /\ k * Pow(10, more) \in Int
  BY <1>2, <1>3, Ten
<1>5. RoundAt(k, Pow(10, p), p + more) = k * Pow(10, more)
  BY <1>1, <1>2, <1>4, Ten, RoundKeepsShorter
<1> QED BY <1>5 DEF k

(* a / d <= b / d gives the same order after rounding *)
THEOREM RoundIsMonotone ==
  ASSUME NEW a \in Int, NEW b \in Int, a <= b, NEW d \in Nat, d > 0, NEW p \in Nat
  PROVE  RoundAt(a, d, p) <= RoundAt(b, d, p)
<1> DEFINE f == Pow(10, p)  j == RoundAt(a, d, p)  k == RoundAt(b, d, p)
<1>1. f \in Nat /\ f > 0
  BY Ten
<1>2. j \in Int /\ k \in Int /\ 2 * (j * d - a * f) <= d /\ 2 * (b * f - k * d) < d
  BY RoundIsNearestInteger DEF IsNearest
<1> HIDE DEF f, j, k
<1>3. a * f <= b * f /\ a * f \in Int /\ b * f \in Int
  <2>1. \A x, y \in Nat : x * y >= 0
    OBVIOUS
  <2>2. (b - a) * f >= 0
    BY <1>1, <2>1, b - a \in Nat
  <2>3. (b - a) * f = b * f - a * f /\ a * f \in Int /\ b * f \in Int
    BY <1>1
  <2> QED BY <2>2, <2>3
<1>4. j * d < k * d + d
  BY <1>2, <1>3, Close, j * d \in Int, k * d \in Int
<1>5. ASSUME j >= k + 1 PROVE FALSE
  BY <1>2, <1>4, <1>5, NextMultiple, j * d \in Int, k * d \in Int
<1>6. j <= k
  BY <1>2, <1>5
<1> QED BY <1>6 DEF j, k

-----------------------------------------------------------------------------
LEMMA AbsType == \A n \in Int : Abs(n) \in Nat /\ (n # 0 => Abs(n) > 0) /\ (Abs(n) = n \/ Abs(n) = -n)
  BY DEF Abs

THEOREM TruncatedIsRemainder ==
  ASSUME NEW a \in Int, NEW b \in Int, b # 0
  PROVE  Truncated(a, b) \in Int /\ IsRemainder(a, b, Truncated(a, b))
<1> DEFINE m == Abs(a)  g == Abs(b)  q == m \div g  s == m % g  r == Truncated(a, b)
<1>1. m \in Nat /\ g \in Nat /\ g > 0 /\ (a < 0 => m = -a) /\ (a >= 0 => m = a)
  BY DEF Abs
<1>2. m = q * g + s /\ q \in Int /\ s \in 0..(g - 1)
  BY <1>1, DivMod
<1>3. r = IF a < 0 THEN -s ELSE s
  BY DEF Truncated
<1> HIDE DEF m, g, q, s, r
<1>4. r \in Int /\ Abs(r) = s /\ s < g /\ (r # 0 => (r < 0 <=> a < 0))
  <2>1. s \in Int /\ 0 <= s /\ s < g
    BY <1>1, <1>2
  <2>2. CASE a < 0
    <3>1. r = -s
      BY <1>3, <2>2
    <3> QED BY <2>1, <2>2, <3>1 DEF Abs
  <2>3. CASE ~(a < 0)
    <3>1. r = s
      BY <1>3, <2>3
    <3> QED BY <2>1, <2>3, <3>1 DEF Abs
  <2> QED BY <2>2, <2>3
<1>5. (a - r) % g = 0
  <2>1. q * g \in Int /\ (-q) * g = -(q * g)
    BY <1>1, <1>2
  <2>2. a - r = q * g \/ a - r = (-q) * g
    BY <1>1, <1>2, <1>3, <2>1
  <2>3. \A i \in Int : (i * g) % g = 0
    <3> SUFFICES ASSUME NEW i \in Int PROVE (i * g) % g = 0
      OBVIOUS
    <3>1. i * g \in Int
      BY <1>1
    <3>2. i * g = ((i * g) \div g) * g + ((i * g) % g) /\ (i * g) \div g \in Int /\ (i * g) % g \in 0..(g - 1)
      BY <1>1, <3>1, DivMod
    <3>3. i * g + 0 = ((i * g) \div g) * g + ((i * g) % g) /\ 0 \in 0..(g - 1)
      BY <1>1, <3>1, <3>2
    <3> QED BY <1>1, <3>2, <3>3, DivModUnique
  <2> QED BY <1>2, <2>2, <2>3, -q \in Int
<1> QED BY <1>4, <1>5 DEF IsRemainder, r, g

(* Only one number is the remainder *)
THEOREM RemainderIsUnique ==
  ASSUME NEW a \in Int, NEW b \in Int, b # 0, NEW r \in Int, NEW s \in Int,
         IsRemainder(a, b, r), IsRemainder(a, b, s)
  PROVE  r = s
<1> DEFINE g == Abs(b)  i == (a - r) \div g  j == (a - s) \div g
<1>1. g \in Nat /\ g > 0
  BY AbsType
<1>2. a - r = i * g + ((a - r) % g) /\ a - s = j * g + ((a - s) % g) /\ i \in Int /\ j \in Int
  BY <1>1, a - r \in Int, a - s \in Int, DivMod
<1>3. (a - r) % g = 0 /\ (a - s) % g = 0
  BY DEF IsRemainder
<1>4. Abs(r) < g /\ Abs(s) < g /\ (r # 0 => (r < 0 <=> a < 0)) /\ (s # 0 => (s < 0 <=> a < 0))
  BY DEF IsRemainder
<1> HIDE DEF g, i, j
<1>5. i * g \in Int /\ j * g \in Int /\ a - r = i * g /\ a - s = j * g
  BY <1>1, <1>2, <1>3
<1>6. (r >= 0 /\ s >= 0 /\ r < g /\ s < g) \/ (r <= 0 /\ s <= 0 /\ -r < g /\ -s < g)
  BY <1>1, <1>4 DEF Abs
<1>7. CASE r >= 0 /\ s >= 0 /\ r < g /\ s < g
  <2>1. i * g + r = j * g + s /\ r \in 0..(g - 1) /\ s \in 0..(g - 1)
    BY <1>1, <1>5, <1>7
  <2> QED BY <1>1, <1>2, <2>1, DivModUnique
<1>8. CASE r <= 0 /\ s <= 0 /\ -r < g /\ -s < g
  <2>1. (-i) * g = -(i * g) /\ (-j) * g = -(j * g)
    BY <1>1, <1>2
  <2>2. (-i) * g + (-r) = (-j) * g + (-s) /\ -r \in 0..(g - 1) /\ -s \in 0..(g - 1)
    BY <1>1, <1>5, <1>8, <2>1
  <2>3. -r = -s
    BY <1>1, <1>2, <2>2, DivModUnique, -i \in Int, -j \in Int
  <2> QED BY <2>3
<1> QED BY <1>6, <1>7, <1>8

LEMMA Scaled ==
  ASSUME NEW a \in Int, a # 0, NEW e \in Nat
  PROVE  a * Pow(10, e) \in Int /\ a * Pow(10, e) # 0
<1>1. \A x \in Int, y \in Nat : x # 0 /\ y > 0 => x * y \in Int /\ x * y # 0
  OBVIOUS
<1> QED BY <1>1, Ten

LEMMA MaxFacts == \A i, j \in Nat : Max(i, j) - i \in Nat /\ Max(i, j) - j \in Nat
  BY DEF Max

THEOREM DecimalRemainder ==
  ASSUME NEW a \in Int, NEW i \in Nat, NEW b \in Int, b # 0, NEW j \in Nat
  PROVE  IsRemainder(a * Pow(10, Max(i, j) - i), b * Pow(10, Max(i, j) - j), Remainder(a, i, b, j))
<1>1. a * Pow(10, Max(i, j) - i) \in Int
  BY Ten, MaxFacts
<1>2. b * Pow(10, Max(i, j) - j) \in Int /\ b * Pow(10, Max(i, j) - j) # 0
  BY Scaled, MaxFacts
<1> QED BY <1>1, <1>2, TruncatedIsRemainder DEF Remainder

-----------------------------------------------------------------------------
LEMMA Two == \A e \in Nat : Pow(2, e) \in Nat /\ Pow(2, e) >= 1 /\ Pow(2, e + 1) = Pow(2, e) * 2
<1>1. \A e \in Nat : Pow(2, e) \in Int /\ Pow(2, e) > 0
  BY PowType
<1> QED BY <1>1, PowStep

THEOREM NextPow2IsSmallest ==
  ASSUME NEW n \in Nat, n > 0, NEW e \in Nat, IsExponent(n, e)
  PROVE  LET p == NextPow2(n, e) IN
         /\ n <= p /\ (p = 2 \/ p < 2 * n)
         /\ \E k \in Nat \ {0} : p = Pow(2, k)
         /\ \A k \in Nat \ {0} : n <= Pow(2, k) => p <= Pow(2, k)
<1> DEFINE v == Pow(2, e)  p == NextPow2(n, e)
<1>1. v \in Nat /\ v >= 1 /\ v < 2 * n /\ n <= v * 2 /\ Pow(2, e + 1) = v * 2
  BY Two DEF IsExponent
<1>2. p = Max(IF v < n THEN v * 2 ELSE v, 2)
  BY DEF NextPow2
<1>3. Pow(2, 1) = 2 /\ Pow(2, 0) = 1
  <2>1. Pow(2, 0) = 1 /\ Pow(2, 0 + 1) = Pow(2, 0) * 2
    BY PowStep, 0 \in Nat
  <2>2. 0 + 1 = 1 /\ 1 * 2 = 2
    OBVIOUS
  <2> QED BY <2>1, <2>2
<1>4. e = 0 \/ v >= 2
  <2>1. ASSUME e # 0 PROVE v >= 2
    <3>1. Pow(2, 1) <= Pow(2, e)
      BY <2>1, PowMonotone, 1 <= e, 1 \in Nat
    <3> QED BY <1>3, <3>1
  <2> QED BY <2>1
<1>5. n <= p /\ (p = 2 \/ p < 2 * n)
  BY <1>1, <1>2 DEF Max
<1>6. \E k \in Nat \ {0} : p = Pow(2, k)
  <2>1. p = 2 \/ p = v * 2 \/ (p = v /\ v >= 2)
    BY <1>1, <1>2 DEF Max
  <2>2. CASE p = 2
    BY <2>2, <1>3, 1 \in Nat \ {0}
  <2>3. CASE p = v * 2
    BY <2>3, <1>1, e + 1 \in Nat \ {0}
  <2>4. CASE p = v /\ v >= 2
    <3>1. e # 0
      BY <1>3, <2>4
    <3> QED BY <2>4, <3>1
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>7. ASSUME NEW k \in Nat \ {0}, n <= Pow(2, k) PROVE p <= Pow(2, k)
  <2>1. Pow(2, k) \in Nat /\ Pow(2, k) >= 2
    BY <1>3, Two, PowMonotone, 1 <= k, 1 \in Nat
  <2>2. v <= Pow(2, k)
    <3>1. CASE e <= k
      BY <3>1, PowMonotone
    <3>2. CASE k + 1 <= e
      <4>1. Pow(2, k + 1) <= v /\ Pow(2, k + 1) = Pow(2, k) * 2
        BY <3>2, PowMonotone, Two
      <4> QED BY <1>1, <1>7, <2>1, <4>1
    <3> QED BY <3>1, <3>2
  <2>3. v < n => v * 2 <= Pow(2, k)
    <3>1. ASSUME v < n PROVE e + 1 <= k
      <4>1. ASSUME k <= e PROVE FALSE
        <5>1. Pow(2, k) <= v
          BY <4>1, PowMonotone
        <5> QED BY <1>1, <1>7, <2>1, <3>1, <5>1
      <4> QED BY <4>1
    <3>2. e + 1 <= k => Pow(2, e + 1) <= Pow(2, k)
      BY PowMonotone, e + 1 \in Nat
    <3> QED BY <1>1, <3>1, <3>2
  <2> QED BY <1>1, <1>2, <2>1, <2>2, <2>3 DEF Max
<1> HIDE DEF p
<1> QED BY <1>5, <1>6, <1>7 DEF p

-----------------------------------------------------------------------------
Made == call \in Calls /\ answer = Answer(call)
Inv == call = NoCall \/ Made

LEMMA SignedInt == \A S : S \subseteq Nat => Signed(S) \subseteq Int
  BY DEF Signed

LEMMA MadeRound == Made => RoundIsNearest
<1> SUFFICES ASSUME Made, call.op = "round"
             PROVE  IsNearest(call.self, 8, Pow(10, call.precision), answer.units)
  BY DEF RoundIsNearest
<1>1. call.self \in Int /\ call.precision \in Nat
  BY ConstantsNat, SignedInt DEF Made, Calls
<1>2. answer.units = RoundAt(call.self, 8, call.precision)
  BY DEF Made, Answer
<1> QED BY <1>1, <1>2, RoundIsNearestInteger, 8 \in Nat, 8 > 0

LEMMA MadeRemainder == Made => RemainderIsRemainder
<1> SUFFICES ASSUME Made, call.op = "remainder"
             PROVE  IsRemainder(call.self * Pow(10, Max(call.exponent, call.divisorExponent) - call.exponent),
                                call.divisor * Pow(10, Max(call.exponent, call.divisorExponent) - call.divisorExponent),
                                answer.units)
  BY DEF RemainderIsRemainder
<1>1. call \in [op : {"remainder"}, self : Signed(Magnitudes), exponent : Exponents,
                divisor : Signed(Divisors), divisorExponent : Exponents]
  BY DEF Made, Calls
<1>2. call.self \in Int /\ call.exponent \in Nat /\ call.divisorExponent \in Nat
  BY <1>1, ConstantsNat, SignedInt
<1>3. call.divisor \in Int /\ call.divisor # 0
  BY <1>1, ConstantsNat DEF Signed
<1>4. answer.units = Remainder(call.self, call.exponent, call.divisor, call.divisorExponent)
  BY DEF Made, Answer
<1> QED BY <1>2, <1>3, <1>4, DecimalRemainder

THEOREM Safe == Spec => [](RoundIsNearest /\ RemainderIsRemainder)
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Inv, Made, Next, Answer
<1>3. Inv => RoundIsNearest /\ RemainderIsRemainder
  <2>1. call = NoCall => call.op = "none"
    BY DEF NoCall
  <2> QED BY <2>1, MadeRound, MadeRemainder DEF Inv, RoundIsNearest, RemainderIsRemainder
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
=============================================================================
