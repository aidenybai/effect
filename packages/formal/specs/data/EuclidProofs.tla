---------------------------- MODULE EuclidProofs ----------------------------
EXTENDS Euclid, TLAPS

LEMMA Division ==
  ASSUME NEW n \in Nat, NEW d \in Nat, d > 0
  PROVE  n \div d \in Nat /\ n = d * (n \div d) + (n % d) /\ n % d \in 0..(d - 1)
<1>1. n \div d \in Nat /\ n % d \in 0..(d - 1)
  OBVIOUS
<1>2. n = (n \div d) * d + (n % d)
  OBVIOUS
<1>3. \A q \in Int : q * d = d * q
  OBVIOUS
<1> QED BY <1>1, <1>2, <1>3

LEMMA Products ==
  ASSUME NEW x \in Int, NEW y \in Int, NEW z \in Int
  PROVE  /\ x * y = y * x /\ x * (y - z) = x * y - x * z
         /\ (x * y) * z = x * (y * z) /\ (x * z) * y = x * (y * z)
         /\ (x * y) * (x * z) = x * (x * (y * z))
  OBVIOUS

LEMMA SignedProducts ==
  ASSUME NEW x \in Int, NEW y \in Int
  PROVE  (-x) * y = -(x * y) /\ x * (-y) = -(x * y) /\ (-x) * (-y) = x * y
  OBVIOUS

(* The division and remainder identity of BigInt.divide and BigInt.remainder *)
THEOREM TruncatedDivision ==
  ASSUME NEW n \in Int, NEW d \in Int, d # 0
  PROVE  /\ Quot(n, d) \in Int /\ Rem(n, d) \in Int
         /\ n = Quot(n, d) * d + Rem(n, d)
         /\ Abs(Rem(n, d)) < Abs(d)
         /\ Rem(n, d) = 0 \/ (Rem(n, d) < 0 <=> n < 0)
<1> DEFINE m == Abs(n)
           e == Abs(d)
           q == m \div e
           r == m % e
<1>1. m \in Nat /\ e \in Nat /\ e > 0
  BY DEF Abs
<1>2. q \in Nat /\ r \in 0..(e - 1) /\ m = e * q + r
  BY <1>1, Division
<1> HIDE DEF q, r
<1>3. Quot(n, d) = IF (n < 0) = (d < 0) THEN q ELSE -q
  BY DEF Quot, q
<1> DEFINE p == e * q
<1>4. p \in Int /\ m = p + r
  BY <1>1, <1>2
<1>5. Quot(n, d) * d = IF n < 0 THEN -p ELSE p
  <2>1. CASE n < 0 /\ d < 0
    <3>1. Quot(n, d) = q /\ d = -e
      BY <1>3, <2>1 DEF Abs
    <3> QED BY <1>1, <1>2, <2>1, <3>1, SignedProducts
  <2>2. CASE n < 0 /\ ~(d < 0)
    <3>1. Quot(n, d) = -q /\ d = e
      BY <1>3, <2>2 DEF Abs
    <3> QED BY <1>1, <1>2, <2>2, <3>1, SignedProducts
  <2>3. CASE ~(n < 0) /\ d < 0
    <3>1. Quot(n, d) = -q /\ d = -e
      BY <1>3, <2>3 DEF Abs
    <3> QED BY <1>1, <1>2, <2>3, <3>1, SignedProducts
  <2>4. CASE ~(n < 0) /\ ~(d < 0)
    <3>1. Quot(n, d) = q /\ d = e
      BY <1>3, <2>4 DEF Abs
    <3> QED BY <1>1, <1>2, <2>4, <3>1
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>6. Rem(n, d) = IF n < 0 THEN -r ELSE r
  <2> HIDE DEF p
  <2> QED BY <1>1, <1>2, <1>4, <1>5 DEF Rem, Abs
<1>7. Quot(n, d) \in Int
  BY <1>2, <1>3
<1>8. n = Quot(n, d) * d + Rem(n, d)
  <2> DEFINE s == Quot(n, d) * d
  <2>1. s \in Int
    BY <1>7
  <2> HIDE DEF s
  <2> QED BY <2>1 DEF Rem, s
<1> QED BY <1>1, <1>2, <1>6, <1>7, <1>8 DEF Abs

-----------------------------------------------------------------------------
(* Divisibility *)

LEMMA DividesSum ==
  ASSUME NEW d \in Int, NEW m \in Int, NEW n \in Int, NEW q \in Int
  PROVE  /\ Divides(d, m) /\ Divides(d, n) => Divides(d, m + q * n) /\ Divides(d, m - q * n)
         /\ Divides(d, m) => Divides(d, q * m) /\ Divides(d, -m) /\ Divides(d, Abs(m))
         /\ Divides(d, 0) /\ Divides(d, d) /\ Divides(d, Abs(d))
<1>1. ASSUME NEW i \in Int, NEW j \in Int, m = d * i, n = d * j
      PROVE  m + q * n = d * (i + q * j) /\ m - q * n = d * (i - q * j)
  <2>1. q * (d * j) = d * (q * j)
    OBVIOUS
  <2>2. d * (i + q * j) = d * i + d * (q * j) /\ d * (i - q * j) = d * i - d * (q * j)
    OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2
<1>2. ASSUME NEW i \in Int, m = d * i
      PROVE  q * m = d * (q * i) /\ -m = d * (-i)
  BY <1>2
<1>3. Divides(d, m) /\ Divides(d, n) => Divides(d, m + q * n) /\ Divides(d, m - q * n)
  <2> SUFFICES ASSUME NEW i \in Int, NEW j \in Int, m = d * i, n = d * j
               PROVE  Divides(d, m + q * n) /\ Divides(d, m - q * n)
    BY DEF Divides
  <2>1. i + q * j \in Int /\ i - q * j \in Int
    OBVIOUS
  <2> QED BY <1>1, <2>1 DEF Divides
<1>4. Divides(d, m) => Divides(d, q * m) /\ Divides(d, -m)
  <2> SUFFICES ASSUME NEW i \in Int, m = d * i PROVE Divides(d, q * m) /\ Divides(d, -m)
    BY DEF Divides
  <2>1. q * i \in Int /\ -i \in Int
    OBVIOUS
  <2> QED BY <1>2, <2>1 DEF Divides
<1>5. 0 = d * 0 /\ d = d * 1 /\ -d = d * (-1)
  OBVIOUS
<1>6. Divides(d, 0) /\ Divides(d, d) /\ Divides(d, -d)
  BY <1>5 DEF Divides
<1> QED BY <1>3, <1>4, <1>6 DEF Abs

LEMMA DividesMinus ==
  ASSUME NEW d \in Int, NEW n \in Int
  PROVE  /\ Divides(-d, n) <=> Divides(d, n)
         /\ Divides(Abs(d), n) <=> Divides(d, n)
         /\ Divides(d, -n) <=> Divides(d, n)
         /\ Divides(d, Abs(n)) <=> Divides(d, n)
<1>1. ASSUME NEW q \in Int PROVE d * q = (-d) * (-q) /\ (-d) * q = d * (-q) /\ -(d * q) = d * (-q)
  OBVIOUS
<1>2. Divides(-d, n) <=> Divides(d, n)
  <2>1. ASSUME NEW q \in Int, n = d * q PROVE Divides(-d, n)
    BY <1>1, <2>1, -q \in Int DEF Divides
  <2>2. ASSUME NEW q \in Int, n = (-d) * q PROVE Divides(d, n)
    BY <1>1, <2>2, -q \in Int DEF Divides
  <2> QED BY <2>1, <2>2 DEF Divides
<1>3. Divides(d, -n) <=> Divides(d, n)
  <2>1. ASSUME NEW q \in Int, n = d * q PROVE Divides(d, -n)
    BY <1>1, <2>1, -q \in Int DEF Divides
  <2>2. ASSUME NEW q \in Int, -n = d * q PROVE Divides(d, n)
    <3>1. n = -(d * q)
      BY <2>2
    <3> QED BY <1>1, <3>1, -q \in Int DEF Divides
  <2> QED BY <2>1, <2>2 DEF Divides
<1> QED BY <1>2, <1>3 DEF Abs

LEMMA DividesTransitive ==
  ASSUME NEW c \in Int, NEW d \in Int, NEW n \in Int, Divides(c, d), Divides(d, n)
  PROVE  Divides(c, n)
<1>1. PICK i \in Int, j \in Int : d = c * i /\ n = d * j
  BY DEF Divides
<1>2. n = c * (i * j) /\ i * j \in Int
  BY <1>1
<1> QED BY <1>2 DEF Divides

-----------------------------------------------------------------------------
(* The loop *)

Inv ==
  /\ a \in Int /\ b \in Int /\ self \in Int /\ that \in Int
  /\ KeepsDivisors
  /\ IsCombination

LEMMA StepDivisors ==
  ASSUME NEW m \in Int, NEW n \in Int, n # 0, NEW d \in Int
  PROVE  (Divides(d, m) /\ Divides(d, n)) <=> (Divides(d, n) /\ Divides(d, Rem(m, n)))
<1> DEFINE q == Quot(m, n)
           r == Rem(m, n)
<1>1. q \in Int /\ r \in Int /\ m = q * n + r
  BY TruncatedDivision
<1> HIDE DEF q, r
<1>2. r = m - q * n /\ m = r + q * n
  <2> DEFINE p == q * n
  <2>1. p \in Int
    BY <1>1
  <2> HIDE DEF p
  <2>2. r = m - p /\ m = r + p
    BY <1>1, <2>1 DEF p
  <2> QED BY <2>2 DEF p
<1>3. Divides(d, m) /\ Divides(d, n) => Divides(d, r)
  BY <1>1, <1>2, DividesSum
<1>4. Divides(d, r) /\ Divides(d, n) => Divides(d, m)
  BY <1>1, <1>2, DividesSum
<1> QED BY <1>3, <1>4 DEF r

LEMMA CombinationStep ==
  ASSUME NEW m \in Int, NEW n \in Int, NEW q \in Int,
         NEW x \in Int, NEW y \in Int, NEW u \in Int, NEW v \in Int
  PROVE  (m * x + n * y) - q * (m * u + n * v) = m * (x - q * u) + n * (y - q * v)
<1>1. q * (m * u + n * v) = m * (q * u) + n * (q * v)
  OBVIOUS
<1>2. m * (x - q * u) = m * x - m * (q * u) /\ n * (y - q * v) = n * y - n * (q * v)
  OBVIOUS
<1> DEFINE A == m * x  B == n * y  C == m * (q * u)  D == n * (q * v)
<1>3. A \in Int /\ B \in Int /\ C \in Int /\ D \in Int
  OBVIOUS
<1> HIDE DEF A, B, C, D
<1>4. (A + B) - (C + D) = (A - C) + (B - D)
  BY <1>3
<1> QED BY <1>1, <1>2, <1>4 DEF A, B, C, D

LEMMA Invariance == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. a \in Int /\ b \in Int /\ self = a /\ that = b
    BY MagnitudesNat DEF Init, Inputs
  <2>2. a = a * 1 + b * 0 /\ b = a * 0 + b * 1
    BY <2>1
  <2>3. IsCombination
    BY <2>1, <2>2 DEF IsCombination
  <2> QED BY <2>1, <2>3 DEF Inv, KeepsDivisors
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF Inv, vars, KeepsDivisors, IsCombination
  <2>2. CASE Next
    <3>1. /\ a \in Int /\ b \in Int /\ self \in Int /\ that \in Int /\ that # 0
          /\ a' = a /\ b' = b /\ self' = that /\ that' = Rem(self, that)
      BY <2>2 DEF Inv, Next
    <3>2. Quot(self, that) \in Int /\ Rem(self, that) \in Int
      BY <3>1, TruncatedDivision
    <3>3. KeepsDivisors'
      <4>1. \A d \in Int : (Divides(d, self) /\ Divides(d, that)) <=> (Divides(d, that) /\ Divides(d, Rem(self, that)))
        BY <3>1, StepDivisors
      <4> QED BY <3>1, <4>1 DEF Inv, KeepsDivisors
    <3>4. IsCombination'
      <4>1. PICK x \in Int, y \in Int : self = a * x + b * y
        BY DEF Inv, IsCombination
      <4>2. PICK u \in Int, v \in Int : that = a * u + b * v
        BY DEF Inv, IsCombination
      <4> DEFINE q == Quot(self, that)
      <4>3. Rem(self, that) = self - q * that
        BY DEF Rem
      <4>4. Rem(self, that) = a * (x - q * u) + b * (y - q * v)
        BY <3>1, <3>2, <4>1, <4>2, <4>3, CombinationStep
      <4>5. x - q * u \in Int /\ y - q * v \in Int
        BY <3>2
      <4>6. \E i, j \in Int : Rem(self, that) = a * i + b * j
        BY <4>4, <4>5
      <4>7. \E i, j \in Int : that = a * i + b * j
        BY <4>2
      <4> QED BY <3>1, <4>6, <4>7 DEF IsCombination
    <3> QED BY <3>1, <3>2, <3>3, <3>4 DEF Inv
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, PTL DEF Spec

LEMMA AbsType == \A n \in Int : Abs(n) \in Nat /\ (Abs(n) = 0 <=> n = 0)
  BY DEF Abs

(* Two numbers with a combination that divides both of them: its size is the gcd *)
LEMMA CombinationIsGcd ==
  ASSUME NEW m \in Int, NEW n \in Int, NEW s \in Int, NEW x \in Int, NEW y \in Int,
         s = m * x + n * y, Divides(s, m), Divides(s, n)
  PROVE  IsGcd(Abs(s), m, n)
<1>1. ASSUME NEW d \in Int, Divides(d, m), Divides(d, n) PROVE Divides(d, Abs(s))
  <2>1. Divides(d, x * m)
    BY <1>1, DividesSum
  <2>2. Divides(d, x * m + y * n)
    BY <1>1, <2>1, x * m \in Int, DividesSum
  <2>3. s = x * m + y * n
    OBVIOUS
  <2> QED BY <2>2, <2>3, DividesMinus
<1>2. Divides(Abs(s), m) /\ Divides(Abs(s), n)
  BY DividesMinus
<1> QED BY <1>1, <1>2, AbsType DEF IsGcd

THEOREM GcdIsCorrect == Spec => []GivesGcd
<1>1. Inv => GivesGcd
  <2> SUFFICES ASSUME Inv, that = 0 PROVE IsGcd(Result, a, b)
    BY DEF GivesGcd
  <2>1. a \in Int /\ b \in Int /\ self \in Int
    BY DEF Inv
  <2>2. Divides(self, self) /\ Divides(self, 0)
    BY <2>1, DividesSum
  <2>3. Divides(self, a) /\ Divides(self, b)
    BY <2>1, <2>2 DEF Inv, KeepsDivisors
  <2>4. PICK x \in Int, y \in Int : self = a * x + b * y
    BY DEF Inv, IsCombination
  <2> QED BY <2>1, <2>3, <2>4, CombinationIsGcd DEF Result
<1> QED BY <1>1, Invariance, PTL

-----------------------------------------------------------------------------
(* lcm *)

LEMMA Cancel ==
  ASSUME NEW g \in Int, g # 0, NEW x \in Int, NEW y \in Int, g * x = g * y
  PROVE  x = y
  OBVIOUS

LEMMA ExactQuotient ==
  ASSUME NEW g \in Int, g > 0, NEW q \in Int
  PROVE  Quot(g * q, g) = q
<1> DEFINE n == g * q
           p == Quot(n, g)
           r == Rem(n, g)
<1>1. n \in Int /\ p \in Int /\ r \in Int /\ n = p * g + r /\ Abs(r) < g
  BY TruncatedDivision DEF Abs
<1> HIDE DEF p, r
<1>2. r = g * (q - p)
  <2>1. g * (q - p) = g * q - g * p /\ p * g = g * p
    BY <1>1, Products
  <2> DEFINE u == g * q  w == g * p
  <2>2. u \in Int /\ w \in Int /\ u = w + r /\ g * (q - p) = u - w
    BY <1>1, <2>1
  <2> HIDE DEF u, w
  <2> QED BY <1>1, <2>2
<1>3. q - p = 0
  <2> DEFINE k == q - p
  <2>1. k \in Int /\ r = g * k
    BY <1>1, <1>2
  <2> HIDE DEF k
  <2>2. CASE k >= 1
    <3>1. g * k >= g
      BY <2>1, <2>2
    <3> QED BY <1>1, <2>1, <3>1 DEF Abs
  <2>3. CASE k <= -1
    <3>1. g * k <= -g
      <4>1. g * (-k) >= g /\ g * (-k) = -(g * k)
        BY <2>1, <2>3
      <4> QED BY <2>1, <4>1
    <3> QED BY <1>1, <2>1, <3>1 DEF Abs
  <2>4. k = 0
    BY <2>1, <2>2, <2>3 DEF k
  <2> QED BY <2>4 DEF k
<1> QED BY <1>1, <1>3 DEF p

LEMMA GcdNotZero ==
  ASSUME NEW m \in Int, NEW n \in Int, m # 0, NEW g, IsGcd(g, m, n)
  PROVE  g > 0
<1>1. g \in Nat /\ Divides(g, m)
  BY DEF IsGcd
<1>2. PICK q \in Int : m = g * q
  BY <1>1 DEF Divides
<1> QED BY <1>1, <1>2

(* m * n / gcd is the least common multiple.  Bezout: g = m * x + n * y *)
LEMMA LcmIsCorrect ==
  ASSUME NEW m \in Int, NEW n \in Int, m # 0, n # 0, NEW g, IsGcd(g, m, n),
         NEW x \in Int, NEW y \in Int, g = m * x + n * y
  PROVE  IsLcm(Lcm(m, n, g), m, n)
<1>1. g \in Int /\ g > 0
  BY GcdNotZero DEF IsGcd
<1>2. PICK i \in Int, j \in Int : m = g * i /\ n = g * j
  BY DEF IsGcd, Divides
<1> DEFINE l == g * (i * j)
<1>3. l \in Int /\ m * n = g * l
  BY <1>1, <1>2, Products
<1>4. Quot(m * n, g) = l
  BY <1>1, <1>3, ExactQuotient
<1>5. Lcm(m, n, g) = Abs(l)
  BY <1>4 DEF Lcm
<1>6. l = m * j /\ l = n * i
  BY <1>1, <1>2, Products
<1>7. Divides(m, l) /\ Divides(n, l)
  BY <1>6 DEF Divides
<1>8. ASSUME NEW k \in Int, Divides(m, k), Divides(n, k) PROVE Divides(l, k)
  <2>1. PICK s \in Int, t \in Int : k = m * s /\ k = n * t
    BY <1>8 DEF Divides
  <2>2. g * k = g * (l * (t * x + s * y))
    <3>1. g * k = k * (m * x) + k * (n * y)
      <4>1. g * k = (m * x + n * y) * k
        OBVIOUS
      <4> DEFINE A == m * x  B == n * y
      <4>2. A \in Int /\ B \in Int
        OBVIOUS
      <4> HIDE DEF A, B
      <4>3. (A + B) * k = k * A + k * B
        BY <4>2
      <4> QED BY <4>1, <4>3 DEF A, B
    <3>2. k * (m * x) = (m * n) * (t * x)
      BY <2>1
    <3>3. k * (n * y) = (m * n) * (s * y)
      BY <2>1
    <3>4. (m * n) * (t * x) + (m * n) * (s * y) = (m * n) * (t * x + s * y)
      OBVIOUS
    <3>5. (m * n) * (t * x + s * y) = g * (l * (t * x + s * y))
      <4> DEFINE w == t * x + s * y
      <4>1. w \in Int
        OBVIOUS
      <4> HIDE DEF w, l
      <4>2. (g * l) * w = g * (l * w)
        BY <1>1, <1>3, <4>1
      <4> QED BY <1>3, <4>2 DEF w
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5
  <2>3. t * x + s * y \in Int /\ l * (t * x + s * y) \in Int
    BY <1>3
  <2>4. k = l * (t * x + s * y)
    BY <1>1, <2>2, <2>3, Cancel
  <2> QED BY <2>3, <2>4 DEF Divides
<1> HIDE DEF l
<1> QED BY <1>3, <1>5, <1>7, <1>8, DividesMinus, AbsType DEF IsLcm

THEOREM LcmOfLoop == Spec => []GivesLcm
<1>1. Inv /\ GivesGcd => GivesLcm
  <2> SUFFICES ASSUME Inv, GivesGcd, that = 0 PROVE IsLcm(Lcm(a, b, Result), a, b)
    BY DEF GivesLcm
  <2>1. a \in Int /\ b \in Int /\ self \in Int /\ IsGcd(Result, a, b)
    BY DEF Inv, GivesGcd
  <2>2. CASE a = 0 \/ b = 0
    <3>1. Lcm(a, b, Result) = 0
      BY <2>2 DEF Lcm
    <3>2. Divides(a, 0) /\ Divides(b, 0)
      BY <2>1, DividesSum
    <3>3. \A k \in Int : Divides(0, k) <=> k = 0
      BY DEF Divides
    <3>4. \A k \in Int : Divides(a, k) /\ Divides(b, k) => Divides(0, k)
      BY <2>2, <3>3
    <3> QED BY <3>1, <3>2, <3>4 DEF IsLcm
  <2>3. CASE a # 0 /\ b # 0
    <3>1. PICK x \in Int, y \in Int : self = a * x + b * y
      BY DEF Inv, IsCombination
    <3>2. -self = a * (-x) + b * (-y)
      <4> DEFINE A == a * x  B == b * y
      <4>1. a * (-x) = -A /\ b * (-y) = -B /\ A \in Int /\ B \in Int /\ self = A + B
        BY <2>1, <3>1
      <4> HIDE DEF A, B
      <4> QED BY <2>1, <4>1
    <3>3. \E u, v \in Int : Result = a * u + b * v
      <4>1. CASE self < 0
        BY <3>2, <4>1, -x \in Int, -y \in Int DEF Result, Abs
      <4>2. CASE ~(self < 0)
        BY <3>1, <4>2 DEF Result, Abs
      <4> QED BY <4>1, <4>2
    <3>4. PICK u \in Int, v \in Int : Result = a * u + b * v
      BY <3>3
    <3> QED BY <2>1, <2>3, <3>4, LcmIsCorrect
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, Invariance, GcdIsCorrect, PTL

-----------------------------------------------------------------------------
(* The loop ends, as the size of `that` is a natural number that goes down *)

THEOREM Decreases ==
  ASSUME Inv, Next
  PROVE  Abs(that') < Abs(that) /\ Abs(that') \in Nat /\ Abs(that) \in Nat
<1>1. self \in Int /\ that \in Int /\ that # 0 /\ that' = Rem(self, that)
  BY DEF Inv, Next
<1> QED BY <1>1, TruncatedDivision, AbsType
=============================================================================
