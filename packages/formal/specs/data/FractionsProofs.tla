-------------------------- MODULE FractionsProofs --------------------------
EXTENDS Fractions, PowersProofs

LEMMA Arithmetic ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Int
  PROVE  /\ (a + b) * c = a * c + b * c /\ (a - b) * c = a * c - b * c /\ (-a) * c = -(a * c)
         /\ (a * b) * c = a * (b * c) /\ a * b = b * a /\ a * b \in Int
  OBVIOUS

LEMMA Positive ==
  ASSUME NEW a \in Int, NEW b \in Int
  PROVE  /\ a > 0 /\ b > 0 => a * b > 0
         /\ b > 0 /\ a * b > 0 => a > 0
         /\ b > 0 /\ a # 0 => a * b # 0
<1>1. \A i, j \in Nat : i > 0 /\ j > 0 => i * j > 0
  OBVIOUS
<1>2. \A i, j \in Nat : i > 0 /\ j > 0 => (-i) * j < 0
  OBVIOUS
<1>3. a < 0 /\ b > 0 => a * b < 0
  <2>1. a < 0 => -a \in Nat /\ -(-a) = a
    OBVIOUS
  <2> QED BY <1>2, <2>1
<1>4. a = 0 => a * b = 0
  OBVIOUS
<1>5. a * b \in Int
  OBVIOUS
<1> QED BY <1>1, <1>3, <1>4, <1>5

LEMMA Cancel ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Int, c # 0, a * c = b * c
  PROVE  a = b
<1>1. \A g, x, y \in Int : g # 0 /\ g * x = g * y => x = y
  OBVIOUS
<1>2. c * a = c * b
  BY Arithmetic
<1> QED BY <1>1, <1>2

LEMMA DividesMod ==
  ASSUME NEW v \in Int, NEW p \in Nat, p > 0
  PROVE  v % p = 0 <=> \E w \in Int : v = w * p
<1>1. v = (v \div p) * p + (v % p) /\ v \div p \in Int /\ v % p \in 0..(p - 1)
  <2>1. v \div p \in Int /\ v % p \in 0..(p - 1)
    OBVIOUS
  <2>2. v = (v \div p) * p + (v % p)
    OBVIOUS
  <2> QED BY <2>1, <2>2
<1>2. v % p = 0 => v = (v \div p) * p
  <2> DEFINE a == (v \div p) * p
  <2>1. a \in Int /\ v = a + (v % p)
    BY <1>1
  <2> HIDE DEF a
  <2> QED BY <2>1 DEF a
<1>3. ASSUME NEW w \in Int, v = w * p PROVE v % p = 0
  <2> DEFINE q == v \div p  r == v % p
  <2>1. q \in Int /\ r \in 0..(p - 1) /\ w * p = q * p + r
    BY <1>1, <1>3
  <2> HIDE DEF q, r
  <2>2. (w - q) * p = r
    <3>1. (w - q) * p = w * p - q * p /\ w * p \in Int /\ q * p \in Int
      BY <2>1, Arithmetic
    <3> QED BY <2>1, <3>1
  <2>3. \A c \in Int : (c >= 1 => c * p >= p) /\ (c <= -1 => c * p <= -p)
    <3> SUFFICES ASSUME NEW c \in Int PROVE (c >= 1 => c * p >= p) /\ (c <= -1 => c * p <= -p)
      OBVIOUS
    <3>1. (c - 1) * p = c * p - p /\ (-1 - c) * p = -p - c * p
      OBVIOUS
    <3>2. \A d, f \in Nat : d * f >= 0
      OBVIOUS
    <3>3. (c >= 1 => (c - 1) * p >= 0) /\ (c <= -1 => (-1 - c) * p >= 0)
      BY <3>2
    <3> QED BY <3>1, <3>3, c * p \in Int
  <2>4. w - q \in Int /\ ~(w - q >= 1) /\ ~(w - q <= -1)
    BY <2>1, <2>2, <2>3
  <2>5. w - q = 0
    BY <2>4
  <2> QED BY <2>2, <2>5 DEF r
<1> QED BY <1>1, <1>2, <1>3

LEMMA DivMod ==
  ASSUME NEW v \in Int, NEW g \in Nat, g > 0
  PROVE  v = (v \div g) * g + (v % g) /\ v \div g \in Int /\ v % g \in 0..(g - 1)
<1>1. v \div g \in Int /\ v % g \in 0..(g - 1)
  OBVIOUS
<1>2. v = (v \div g) * g + (v % g)
  OBVIOUS
<1> QED BY <1>1, <1>2

(* Division by a divisor, of any sign, is exact *)
LEMMA QuotExact ==
  ASSUME NEW w \in Int, NEW g \in Nat, g > 0
  PROVE  Quot(w * g, g) = w
<1>1. \A v \in Nat : (v * g) \div g = v
  <2> SUFFICES ASSUME NEW v \in Nat PROVE (v * g) \div g = v
    OBVIOUS
  <2> DEFINE m == v * g  q == m \div g  r == m % g
  <2>1. m \in Nat
    BY Arithmetic
  <2>2. m = q * g + r /\ q \in Int /\ r \in 0..(g - 1)
    <3> HIDE DEF m
    <3>1. q \in Int /\ r \in 0..(g - 1)
      BY <2>1
    <3>2. m = q * g + r
      BY <2>1
    <3> QED BY <3>1, <3>2
  <2>3. r = 0
    BY <2>1, DividesMod
  <2>4. v * g = q * g
    <3>1. q * g \in Int
      BY <2>2
    <3> HIDE DEF q, r
    <3> QED BY <2>2, <2>3, <3>1
  <2> HIDE DEF q
  <2> QED BY <2>2, <2>4, Cancel DEF q
<1>2. CASE w >= 0
  <2>1. w * g >= 0 /\ w * g \in Int
    <3>1. \A i, j \in Nat : i * j >= 0
      OBVIOUS
    <3> QED BY <1>2, <3>1
  <2> QED BY <1>1, <1>2, <2>1 DEF Quot
<1>3. CASE w < 0
  <2>1. -w \in Nat /\ -w > 0 /\ -(w * g) = (-w) * g /\ w * g \in Int
    <3>1. -w \in Nat /\ -w > 0
      BY <1>3
    <3> QED BY <3>1, Arithmetic
  <2>2. (-w) * g > 0
    BY <2>1, Positive
  <2>3. w * g < 0
    <3> DEFINE p == w * g
    <3> HIDE DEF p
    <3>1. p \in Int /\ -p > 0
      BY <2>1, <2>2 DEF p
    <3>2. p < 0
      BY <3>1
    <3> QED BY <3>2 DEF p
  <2>4. ((-w) * g) \div g = -w
    BY <1>1, <2>1
  <2>5. Quot(w * g, g) = -((-(w * g)) \div g)
    BY <2>3 DEF Quot
  <2> QED BY <2>1, <2>4, <2>5
<1> QED BY <1>2, <1>3

-----------------------------------------------------------------------------
(* Bezout: the least positive combination of m and n is their greatest common divisor *)

LEMMA CombinationAlgebra ==
  ASSUME NEW m \in Int, NEW n \in Int, NEW x \in Int, NEW y \in Int, NEW q \in Int
  PROVE  /\ m - q * (m * x + n * y) = m * (1 - q * x) + n * (-(q * y))
         /\ n - q * (m * x + n * y) = m * (-(q * x)) + n * (1 - q * y)
<1>1. q * (m * x + n * y) = m * (q * x) + n * (q * y)
  OBVIOUS
<1>2. /\ m * (1 - q * x) = m - m * (q * x) /\ n * (-(q * y)) = -(n * (q * y))
      /\ n * (1 - q * y) = n - n * (q * y) /\ m * (-(q * x)) = -(m * (q * x))
  OBVIOUS
<1> DEFINE A == m * (q * x)  B == n * (q * y)
<1>3. A \in Int /\ B \in Int
  OBVIOUS
<1> HIDE DEF A, B
<1>4. m - (A + B) = (m - A) + (-B) /\ n - (A + B) = -A + (n - B)
  BY <1>3
<1> QED BY <1>1, <1>2, <1>4 DEF A, B

LEMMA BezoutExists ==
  ASSUME NEW m \in Int, NEW n \in Int, n > 0
  PROVE  \E g \in Nat, x, y \in Int : g > 0 /\ g <= n /\ g = m * x + n * y /\ m % g = 0 /\ n % g = 0
<1> DEFINE C(k) == \E x, y \in Int : k = m * x + n * y
           P(k) == k > 0 /\ C(k)
<1>1. P(n)
  <2>1. n = m * 0 + n * 1
    OBVIOUS
  <2> QED BY <2>1
<1> HIDE DEF P
<1>2. PICK g \in Nat : P(g) /\ \A k \in 0..(g - 1) : ~P(k)
  BY <1>1, SmallestNatural, n \in Nat, Isa
<1>3. g > 0 /\ g <= n
  BY <1>1, <1>2 DEF P
<1>4. PICK x \in Int, y \in Int : g = m * x + n * y
  BY <1>2 DEF P
<1>5. ASSUME NEW v \in Int, C(v % g) PROVE v % g = 0
  <2>1. v % g \in 0..(g - 1)
    BY <1>3
  <2>2. ~P(v % g)
    BY <1>2, <2>1
  <2> QED BY <1>5, <2>1, <2>2 DEF P
<1>6. \A v \in Int : v % g = v - (v \div g) * g /\ v \div g \in Int
  <2> SUFFICES ASSUME NEW v \in Int PROVE v % g = v - (v \div g) * g /\ v \div g \in Int
    OBVIOUS
  <2>1. v \div g \in Int /\ v % g \in Int
    BY <1>3
  <2>2. v = (v \div g) * g + (v % g)
    BY <1>3, DivMod
  <2> DEFINE p == (v \div g) * g
  <2>3. p \in Int /\ v = p + (v % g)
    BY <2>1, <2>2
  <2> HIDE DEF p
  <2>4. v % g = v - p
    BY <2>1, <2>3
  <2> QED BY <2>1, <2>4 DEF p
<1>7. C(m % g)
  <2> DEFINE q == m \div g
  <2>1. q \in Int /\ m % g = m - q * g
    BY <1>6
  <2> HIDE DEF q
  <2>2. m % g = m * (1 - q * x) + n * (-(q * y))
    BY <1>4, <2>1, CombinationAlgebra
  <2>3. 1 - q * x \in Int /\ -(q * y) \in Int
    BY <2>1
  <2> QED BY <2>2, <2>3
<1>8. C(n % g)
  <2> DEFINE q == n \div g
  <2>1. q \in Int /\ n % g = n - q * g
    BY <1>6
  <2> HIDE DEF q
  <2>2. n % g = m * (-(q * x)) + n * (1 - q * y)
    BY <1>4, <2>1, CombinationAlgebra
  <2>3. 1 - q * y \in Int /\ -(q * x) \in Int
    BY <2>1
  <2> QED BY <2>2, <2>3
<1>9. m % g = 0 /\ n % g = 0
  <2> HIDE DEF C
  <2> QED BY <1>5, <1>7, <1>8
<1> QED BY <1>3, <1>4, <1>9

LEMMA DividesCombination ==
  ASSUME NEW c \in Nat, c > 0, NEW m \in Int, NEW n \in Int, NEW x \in Int, NEW y \in Int,
         m % c = 0, n % c = 0
  PROVE  (m * x + n * y) % c = 0
<1>1. PICK i \in Int : m = i * c
  BY DividesMod
<1>2. PICK j \in Int : n = j * c
  BY DividesMod
<1>3. m * x + n * y = (i * x + j * y) * c
  <2>1. (i * c) * x + (j * c) * y = (i * x + j * y) * c
    OBVIOUS
  <2> QED BY <1>1, <1>2, <2>1
<1>4. i * x + j * y \in Int /\ m * x + n * y \in Int
  OBVIOUS
<1> QED BY <1>3, <1>4, DividesMod

LEMMA DivisorBound ==
  ASSUME NEW c \in Nat, c > 0, NEW g \in Nat, g > 0, g % c = 0
  PROVE  c <= g
<1>1. PICK k \in Int : g = k * c
  BY DividesMod
<1>2. k > 0
  BY <1>1, Positive
<1>3. (k - 1) * c >= 0 /\ (k - 1) * c = k * c - c
  <2>1. \A i, j \in Nat : i * j >= 0
    OBVIOUS
  <2> QED BY <1>2, <2>1, Arithmetic, k - 1 \in Nat
<1> QED BY <1>1, <1>3

(* What the proofs need of Gcd: it divides both numbers and is a combination of them *)
LEMMA GcdFacts ==
  ASSUME NEW m \in Int, NEW n \in Int, n > 0
  PROVE  LET g == Gcd(m, n) IN
         /\ g \in Nat /\ g > 0 /\ g <= n
         /\ \E x, y \in Int : g = m * x + n * y
         /\ \E i \in Int : m = i * g
         /\ \E j \in Int : n = j * g /\ j > 0
<1>1. PICK b \in Nat, x \in Int, y \in Int :
        b > 0 /\ b <= n /\ b = m * x + n * y /\ m % b = 0 /\ n % b = 0
  BY BezoutExists
<1>2. Abs(m) \in Nat /\ Abs(n) = n
  BY DEF Abs
<1>3. b \in 1..(Abs(m) + Abs(n)) /\ IsGcd(b, m, n)
  <2>1. ASSUME NEW c \in 1..(Abs(m) + Abs(n)), m % c = 0, n % c = 0 PROVE b % c = 0
    <3>1. c \in Nat /\ c > 0
      BY <1>2
    <3> QED BY <1>1, <2>1, <3>1, DividesCombination
  <2> QED BY <1>1, <1>2, <2>1 DEF IsGcd
<1> DEFINE g == Gcd(m, n)
<1>4. g \in 1..(Abs(m) + Abs(n)) /\ IsGcd(g, m, n)
  BY <1>3 DEF Gcd
<1> HIDE DEF g
<1>5. g \in Nat /\ g > 0 /\ m % g = 0 /\ n % g = 0
  BY <1>2, <1>4 DEF IsGcd
<1>6. g % b = 0
  BY <1>1, <1>3, <1>4 DEF IsGcd
<1>7. b % g = 0
  BY <1>1, <1>5, DividesCombination
<1>8. g = b
  <2>1. b <= g /\ g <= b
    BY <1>1, <1>5, <1>6, <1>7, DivisorBound
  <2> QED BY <1>1, <1>5, <2>1
<1>9. PICK i \in Int : m = i * g
  BY <1>5, DividesMod
<1>10. PICK j \in Int : n = j * g
  BY <1>5, DividesMod
<1>11. j > 0
  BY <1>5, <1>10, Positive
<1> QED BY <1>1, <1>5, <1>8, <1>9, <1>10, <1>11 DEF g

-----------------------------------------------------------------------------
(* Numbers without a common factor *)

LEMMA CombineOf ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW x \in Int, NEW y \in Int, a * x + b * y = 1
  PROVE  Combine(a, b)
  BY DEF Combine

LEMMA CombineSwap ==
  ASSUME NEW a \in Int, NEW b \in Int, Combine(a, b)
  PROVE  Combine(b, a) /\ Combine(-a, b)
<1>1. PICK x \in Int, y \in Int : a * x + b * y = 1
  BY DEF Combine
<1>2. b * y + a * x = 1 /\ (-a) * (-x) + b * y = 1
  BY <1>1
<1> QED BY <1>2, CombineOf, -a \in Int, -x \in Int

LEMMA CombineFactor ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Int, Combine(a * b, c)
  PROVE  Combine(a, c) /\ Combine(b, c)
<1>1. PICK x \in Int, y \in Int : (a * b) * x + c * y = 1
  BY DEF Combine
<1>2. (a * b) * x = a * (b * x) /\ (a * b) * x = b * (a * x)
  OBVIOUS
<1>3. a * (b * x) + c * y = 1 /\ b * (a * x) + c * y = 1
  BY <1>1, <1>2
<1> QED BY <1>3, CombineOf, b * x \in Int, a * x \in Int

LEMMA CombineProduct ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Int, Combine(a, c), Combine(b, c)
  PROVE  Combine(a * b, c)
<1>1. PICK x \in Int, y \in Int : a * x + c * y = 1
  BY DEF Combine
<1>2. PICK u \in Int, v \in Int : b * u + c * v = 1
  BY DEF Combine
<1>3. (a * b) * (x * u) + c * (a * (x * v) + y) = 1
  <2>1. (a * x) * (b * u + c * v) = (a * b) * (x * u) + c * (a * (x * v))
    OBVIOUS
  <2>2. (a * x) * 1 = a * x
    OBVIOUS
  <2>3. c * (a * (x * v) + y) = c * (a * (x * v)) + c * y
    OBVIOUS
  <2> DEFINE A == a * x  B == (a * b) * (x * u)  C == c * (a * (x * v))  E == c * y
  <2>4. A \in Int /\ B \in Int /\ C \in Int /\ E \in Int
    OBVIOUS
  <2>5. A = B + C /\ A + E = 1
    BY <1>1, <1>2, <2>1, <2>2
  <2> HIDE DEF A, B, C, E
  <2>6. B + (C + E) = 1
    BY <2>4, <2>5
  <2> QED BY <2>3, <2>6 DEF B, C, E
<1> QED BY <1>3, CombineOf, a * b \in Int, x * u \in Int, a * (x * v) + y \in Int

(* a + k c has the same common factors with c as a *)
LEMMA CombineShift ==
  ASSUME NEW a \in Int, NEW c \in Int, NEW k \in Int, Combine(a, c)
  PROVE  Combine(a + k * c, c)
<1>1. PICK x \in Int, y \in Int : a * x + c * y = 1
  BY DEF Combine
<1>2. (a + k * c) * x + c * (y - k * x) = a * x + c * y
  <2>1. (a + k * c) * x = a * x + c * (k * x) /\ c * (y - k * x) = c * y - c * (k * x)
    OBVIOUS
  <2> DEFINE A == a * x  B == c * (k * x)  E == c * y
  <2>2. A \in Int /\ B \in Int /\ E \in Int
    OBVIOUS
  <2> HIDE DEF A, B, E
  <2>3. (A + B) + (E - B) = A + E
    BY <2>2
  <2> QED BY <2>1, <2>3 DEF A, B, E
<1> QED BY <1>1, <1>2, CombineOf, a + k * c \in Int, y - k * x \in Int

(* The quotients by the greatest common divisor have no common factor *)
LEMMA GcdSplit ==
  ASSUME NEW m \in Int, NEW n \in Int, n > 0
  PROVE  LET g == Gcd(m, n) IN
         /\ g \in Nat /\ g > 0
         /\ Quot(m, g) \in Int /\ Quot(n, g) \in Nat /\ Quot(n, g) > 0
         /\ m = Quot(m, g) * g /\ n = Quot(n, g) * g
         /\ Combine(Quot(m, g), Quot(n, g))
<1> DEFINE g == Gcd(m, n)
<1>1. g \in Nat /\ g > 0
  BY GcdFacts
<1>2. PICK x \in Int, y \in Int : g = m * x + n * y
  BY GcdFacts
<1>3. PICK i \in Int : m = i * g
  BY GcdFacts
<1>4. PICK j \in Int : n = j * g /\ j > 0
  BY GcdFacts
<1> HIDE DEF g
<1>5. Quot(m, g) = i /\ Quot(n, g) = j
  BY <1>1, <1>3, <1>4, QuotExact
<1>6. i * x + j * y = 1
  <2>1. (i * x + j * y) * g = 1 * g
    <3>1. (i * g) * x + (j * g) * y = (i * x + j * y) * g
      BY <1>1
    <3> QED BY <1>1, <1>2, <1>3, <1>4, <3>1
  <2> QED BY <1>1, <2>1, Cancel, i * x + j * y \in Int, 1 \in Int
<1>7. Combine(i, j)
  BY <1>6, CombineOf
<1> QED BY <1>1, <1>3, <1>4, <1>5, <1>7 DEF g

LEMMA GcdIsOne ==
  ASSUME NEW m \in Int, NEW n \in Int, n > 0
  PROVE  Gcd(m, n) = 1 <=> Combine(m, n)
<1>1. ASSUME Gcd(m, n) = 1 PROVE Combine(m, n)
  <2>1. Quot(m, 1) = m /\ Quot(n, 1) = n
    <3>1. m * 1 = m /\ n * 1 = n
      OBVIOUS
    <3> QED BY <3>1, QuotExact, 1 \in Nat, 1 > 0
  <2> QED BY <1>1, <2>1, GcdSplit
<1>2. ASSUME Combine(m, n) PROVE Gcd(m, n) = 1
  <2> DEFINE g == Gcd(m, n)
  <2>1. g \in Nat /\ g > 0
    BY GcdFacts
  <2>2. PICK i \in Int : m = i * g
    BY GcdFacts
  <2>3. PICK j \in Int : n = j * g
    BY GcdFacts
  <2>4. PICK x \in Int, y \in Int : m * x + n * y = 1
    BY <1>2 DEF Combine
  <2> HIDE DEF g
  <2>5. (i * x + j * y) * g = 1
    <3>1. (i * g) * x + (j * g) * y = (i * x + j * y) * g
      BY <2>1
    <3> QED BY <2>2, <2>3, <2>4, <3>1
  <2>6. 1 % g = 0
    BY <2>1, <2>5, DividesMod, i * x + j * y \in Int, 1 \in Int
  <2>7. g <= 1
    BY <2>1, <2>6, DivisorBound, 1 \in Nat
  <2> QED BY <2>1, <2>7 DEF g
<1> QED BY <1>1, <1>2

-----------------------------------------------------------------------------
(* The operations *)

LEMMA Fields == \A n, d : Fraction(n, d).n = n /\ Fraction(n, d).d = d
  BY DEF Fraction

LEMMA LowestOf ==
  ASSUME NEW n \in Int, NEW d \in Int, d > 0, Combine(n, d)
  PROVE  IsLowest(Fraction(n, d))
  BY Fields DEF IsLowest

THEOREM ReduceIsExact ==
  ASSUME NEW n \in Int, NEW d \in Int, d # 0
  PROVE  IsLowest(Reduce(n, d)) /\ Same(Reduce(n, d), n, d)
<1> DEFINE s == IF d < 0 THEN -n ELSE n
           t == IF d < 0 THEN -d ELSE d
           g == Gcd(s, t)
           i == Quot(s, g)
           j == Quot(t, g)
<1>1. s \in Int /\ t \in Int /\ t > 0
  OBVIOUS
<1>2. s * d = n * t
  BY Arithmetic
<1>3. Reduce(n, d) = Fraction(i, j)
  BY DEF Reduce
<1> HIDE DEF s, t
<1>4. g \in Nat /\ g > 0 /\ i \in Int /\ j \in Nat /\ j > 0 /\ s = i * g /\ t = j * g /\ Combine(i, j)
  BY <1>1, GcdSplit
<1> HIDE DEF g, i, j
<1>5. i * d = n * j
  <2>1. (i * d) * g = (n * j) * g
    <3>1. \A a, b, c \in Int : (a * b) * c = (a * c) * b /\ (a * b) * c = a * (b * c)
      OBVIOUS
    <3>2. (i * d) * g = (i * g) * d /\ (n * j) * g = n * (j * g)
      BY <1>4, <3>1
    <3> QED BY <1>2, <1>4, <3>2
  <2> QED BY <1>4, <2>1, Cancel, i * d \in Int, n * j \in Int
<1> QED BY <1>3, <1>4, <1>5, LowestOf, Fields DEF Same

THEOREM MultiplyCoprimeIsExact ==
  ASSUME NEW n1 \in Int, NEW d1 \in Int, d1 > 0, Combine(n1, d1),
         NEW n2 \in Int, NEW d2 \in Int, d2 > 0, Combine(n2, d2)
  PROVE  /\ IsLowest(MultiplyCoprime(n1, d1, n2, d2))
         /\ Same(MultiplyCoprime(n1, d1, n2, d2), n1 * n2, d1 * d2)
<1> DEFINE g == Gcd(n1, d2)
           h == Gcd(n2, d1)
           a == Quot(n1, g)
           b == Quot(d2, g)
           c == Quot(n2, h)
           e == Quot(d1, h)
<1>1. MultiplyCoprime(n1, d1, n2, d2) = Fraction(a * c, e * b)
  BY DEF MultiplyCoprime
<1>2. g \in Nat /\ g > 0 /\ a \in Int /\ b \in Nat /\ b > 0 /\ n1 = a * g /\ d2 = b * g /\ Combine(a, b)
  BY GcdSplit
<1>3. h \in Nat /\ h > 0 /\ c \in Int /\ e \in Nat /\ e > 0 /\ n2 = c * h /\ d1 = e * h /\ Combine(c, e)
  BY GcdSplit
<1> HIDE DEF g, h, a, b, c, e
<1>4. Combine(a, e)
  <2>1. Combine(a, d1)
    BY <1>2, CombineFactor
  <2>2. Combine(e, a)
    BY <1>2, <1>3, <2>1, CombineSwap, CombineFactor
  <2> QED BY <1>2, <1>3, <2>2, CombineSwap
<1>5. Combine(c, b)
  <2>1. Combine(c, d2)
    BY <1>3, CombineFactor
  <2>2. Combine(b, c)
    BY <1>2, <1>3, <2>1, CombineSwap, CombineFactor
  <2> QED BY <1>2, <1>3, <2>2, CombineSwap
<1>6. Combine(a * c, e * b)
  <2>1. Combine(a * c, e) /\ Combine(a * c, b)
    BY <1>2, <1>3, <1>4, <1>5, CombineProduct
  <2>2. Combine(e, a * c) /\ Combine(b, a * c)
    BY <1>2, <1>3, <2>1, CombineSwap, a * c \in Int
  <2>3. Combine(e * b, a * c)
    BY <1>2, <1>3, <2>2, CombineProduct, a * c \in Int
  <2> QED BY <1>2, <1>3, <2>3, CombineSwap, a * c \in Int, e * b \in Int
<1>7. (a * c) * (d1 * d2) = (n1 * n2) * (e * b)
  <2>1. (a * c) * ((e * h) * (b * g)) = ((a * g) * (c * h)) * (e * b)
    BY <1>2, <1>3
  <2> QED BY <1>2, <1>3, <2>1
<1>8. a * c \in Int /\ e * b \in Int /\ e * b > 0
  BY <1>2, <1>3, Positive
<1> QED BY <1>1, <1>6, <1>7, <1>8, LowestOf, Fields DEF Same

(* n1 b + n2 a has no common factor with a b, when a and b have none *)
LEMMA CrossSum ==
  ASSUME NEW n1 \in Int, NEW n2 \in Int, NEW a \in Int, NEW b \in Int,
         Combine(n1, a), Combine(n2, b), Combine(a, b)
  PROVE  Combine(n1 * b + n2 * a, a) /\ Combine(n1 * b + n2 * a, b)
<1>1. Combine(b, a)
  BY CombineSwap
<1>2. Combine(n1 * b, a) /\ Combine(n2 * a, b)
  BY <1>1, CombineProduct
<1>3. Combine(n1 * b + n2 * a, a) /\ Combine(n2 * a + n1 * b, b)
  BY <1>2, CombineShift, n1 * b \in Int, n2 * a \in Int
<1>4. n1 * b + n2 * a = n2 * a + n1 * b
  OBVIOUS
<1> QED BY <1>3, <1>4

THEOREM SumCoprimeIsExact ==
  ASSUME NEW n1 \in Int, NEW d1 \in Int, d1 > 0, Combine(n1, d1),
         NEW n2 \in Int, NEW d2 \in Int, d2 > 0, Combine(n2, d2)
  PROVE  /\ IsLowest(SumCoprime(n1, d1, n2, d2))
         /\ Same(SumCoprime(n1, d1, n2, d2), n1 * d2 + n2 * d1, d1 * d2)
<1> DEFINE g == Gcd(d1, d2)
<1>1. CASE g = 1
  <2>1. SumCoprime(n1, d1, n2, d2) = Fraction(n1 * d2 + n2 * d1, d1 * d2)
    BY <1>1 DEF SumCoprime
  <2>2. Combine(d1, d2)
    BY <1>1, GcdIsOne
  <2> DEFINE t == n1 * d2 + n2 * d1
  <2>3. t \in Int /\ Combine(t, d1) /\ Combine(t, d2)
    BY <2>2, CrossSum
  <2>4. d1 * d2 \in Int /\ d1 * d2 > 0
    BY Positive
  <2>5. Combine(t, d1 * d2)
    <3> HIDE DEF t
    <3> QED BY <2>3, <2>4, CombineSwap, CombineProduct
  <2> QED BY <2>1, <2>3, <2>4, <2>5, LowestOf, Fields DEF Same
<1>2. CASE g # 1
  <2> DEFINE a == Quot(d1, g)
             b == Quot(d2, g)
             t == n1 * b + n2 * a
             e == Gcd(t, g)
             u == Quot(t, e)
             w == Quot(g, e)
  <2>1. SumCoprime(n1, d1, n2, d2) = Fraction(u, a * Quot(d2, e))
    BY <1>2 DEF SumCoprime
  <2>2. g \in Nat /\ g > 0 /\ a \in Int /\ b \in Nat /\ b > 0 /\ d1 = a * g /\ d2 = b * g /\ Combine(a, b)
    BY GcdSplit
  <2> HIDE DEF g, a, b
  <2>3. a > 0
    BY <2>2, Positive
  <2>4. t \in Int
    BY <2>2
  <2>5. Combine(n1, a) /\ Combine(n2, b)
    <3>1. Combine(d1, n1) /\ Combine(d2, n2)
      BY CombineSwap
    <3>2. Combine(a, n1) /\ Combine(b, n2)
      BY <2>2, <3>1, CombineFactor
    <3> QED BY <2>2, <3>2, CombineSwap
  <2>6. Combine(t, a) /\ Combine(t, b)
    BY <2>2, <2>5, CrossSum
  <2>7. t = n1 * b + n2 * a
    OBVIOUS
  <2> HIDE DEF t
  <2>8. e \in Nat /\ e > 0 /\ u \in Int /\ w \in Nat /\ w > 0 /\ t = u * e /\ g = w * e /\ Combine(u, w)
    BY <2>2, <2>4, GcdSplit
  <2> HIDE DEF e, u, w
  <2>9. Quot(d2, e) = b * w
    <3>1. d2 = (b * w) * e
      BY <2>2, <2>8, Arithmetic
    <3> QED BY <2>2, <2>8, <3>1, QuotExact, b * w \in Int
  <2>10. Combine(u, a) /\ Combine(u, b)
    BY <2>2, <2>6, <2>8, CombineFactor
  <2>11. Combine(u, a * (b * w))
    <3>1. Combine(a, u) /\ Combine(b, u) /\ Combine(w, u)
      BY <2>2, <2>8, <2>10, CombineSwap
    <3>2. Combine(b * w, u) /\ b * w \in Int
      BY <2>2, <2>8, <3>1, CombineProduct
    <3>3. Combine(a * (b * w), u) /\ a * (b * w) \in Int
      BY <2>2, <2>8, <3>1, <3>2, CombineProduct
    <3> QED BY <2>8, <3>3, CombineSwap
  <2>12. a * (b * w) \in Int /\ a * (b * w) > 0
    <3>1. b * w \in Int /\ b * w > 0
      BY <2>2, <2>8, Positive
    <3> QED BY <2>2, <2>3, <3>1, Positive
  <2>13. u * (d1 * d2) = (n1 * d2 + n2 * d1) * (a * (b * w))
    <3>1. n1 * (b * g) + n2 * (a * g) = t * g
      <4>1. (n1 * b + n2 * a) * g = n1 * (b * g) + n2 * (a * g)
        BY <2>2
      <4> QED BY <2>7, <4>1
    <3>2. u * ((a * g) * (b * (w * e))) = ((u * e) * g) * (a * (b * w))
      BY <2>2, <2>8
    <3> QED BY <2>2, <2>8, <3>1, <3>2
  <2> QED BY <2>1, <2>8, <2>9, <2>11, <2>12, <2>13, LowestOf, Fields DEF Same
<1> QED BY <1>1, <1>2

-----------------------------------------------------------------------------
(* The laws of the public functions *)

LEMMA Unfold ==
  ASSUME NEW p, IsLowest(p)
  PROVE  p.n \in Int /\ p.d \in Int /\ p.d > 0 /\ Combine(p.n, p.d) /\ p = Fraction(p.n, p.d)
  BY DEF IsLowest

THEOREM Arithmetics ==
  ASSUME NEW p, IsLowest(p), NEW q, IsLowest(q)
  PROVE  /\ IsLowest(Sum(p, q)) /\ Same(Sum(p, q), p.n * q.d + q.n * p.d, p.d * q.d)
         /\ IsLowest(Subtract(p, q)) /\ Same(Subtract(p, q), p.n * q.d - q.n * p.d, p.d * q.d)
         /\ IsLowest(Multiply(p, q)) /\ Same(Multiply(p, q), p.n * q.n, p.d * q.d)
         /\ IsLowest(Negate(p)) /\ Same(Negate(p), -p.n, p.d)
<1>1. IsLowest(Sum(p, q)) /\ Same(Sum(p, q), p.n * q.d + q.n * p.d, p.d * q.d)
  BY Unfold, SumCoprimeIsExact DEF Sum
<1>2. IsLowest(Subtract(p, q)) /\ Same(Subtract(p, q), p.n * q.d - q.n * p.d, p.d * q.d)
  <2>1. -q.n \in Int /\ Combine(-q.n, q.d)
    BY Unfold, CombineSwap
  <2>2. IsLowest(Subtract(p, q)) /\ Same(Subtract(p, q), p.n * q.d + (-q.n) * p.d, p.d * q.d)
    BY <2>1, Unfold, SumCoprimeIsExact DEF Subtract
  <2>3. \A a, b, c, d \in Int : a * b + (-c) * d = a * b - c * d
    OBVIOUS
  <2>4. p.n * q.d + (-q.n) * p.d = p.n * q.d - q.n * p.d
    BY <2>3, Unfold
  <2> QED BY <2>2, <2>4
<1>3. IsLowest(Multiply(p, q)) /\ Same(Multiply(p, q), p.n * q.n, p.d * q.d)
  BY Unfold, MultiplyCoprimeIsExact DEF Multiply
<1>4. IsLowest(Negate(p)) /\ Same(Negate(p), -p.n, p.d)
  BY Unfold, CombineSwap, LowestOf, Fields DEF Negate, Same
<1> QED BY <1>1, <1>2, <1>3, <1>4

THEOREM DivideIsExact ==
  ASSUME NEW p, IsLowest(p), NEW q, IsLowest(q), q.n # 0
  PROVE  /\ IsLowest(Divide(p, q)) /\ Same(Divide(p, q), p.n * q.d, p.d * q.n)
         /\ IsLowest(Multiply(Divide(p, q), q)) /\ Same(Multiply(Divide(p, q), q), p.n, p.d)
<1>1. /\ p.n \in Int /\ p.d \in Int /\ p.d > 0 /\ Combine(p.n, p.d)
      /\ q.n \in Int /\ q.d \in Int /\ q.d > 0 /\ Combine(q.n, q.d) /\ Combine(q.d, q.n)
  BY Unfold, CombineSwap
<1>2. IsLowest(Divide(p, q)) /\ Same(Divide(p, q), p.n * q.d, p.d * q.n)
  <2>1. CASE q.n < 0
    <3>1. -q.n \in Int /\ -q.n > 0 /\ -q.d \in Int /\ Combine(-q.d, -q.n)
      <4>1. Combine(-q.n, q.d)
        BY <1>1, CombineSwap
      <4>2. Combine(q.d, -q.n)
        BY <1>1, <4>1, CombineSwap, -q.n \in Int
      <4> QED BY <1>1, <2>1, <4>2, CombineSwap, -q.n \in Int
    <3>2. /\ IsLowest(Divide(p, q))
          /\ Same(Divide(p, q), p.n * (-q.d), p.d * (-q.n))
      BY <1>1, <2>1, <3>1, MultiplyCoprimeIsExact DEF Divide
    <3> DEFINE r == Divide(p, q)
    <3>3. r.n \in Int /\ r.d \in Int
      BY <3>2, Unfold
    <3>4. \A a, b, c, d, i, j \in Int : i * (c * (-b)) = (a * (-d)) * j => i * (c * b) = (a * d) * j
      <4> SUFFICES ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Int, NEW d \in Int, NEW i \in Int, NEW j \in Int,
                          i * (c * (-b)) = (a * (-d)) * j
                   PROVE  i * (c * b) = (a * d) * j
        OBVIOUS
      <4> DEFINE A == i * (c * b)  B == (a * d) * j
      <4>1. i * (c * (-b)) = -A /\ (a * (-d)) * j = -B /\ A \in Int /\ B \in Int
        OBVIOUS
      <4> HIDE DEF A, B
      <4>2. A = B
        BY <4>1
      <4> QED BY <4>2 DEF A, B
    <3> QED BY <1>1, <3>2, <3>3, <3>4 DEF Same
  <2>2. CASE ~(q.n < 0)
    BY <1>1, <2>2, MultiplyCoprimeIsExact DEF Divide
  <2> QED BY <2>1, <2>2
<1> DEFINE r == Divide(p, q)
           m == Multiply(r, q)
<1>3. IsLowest(m) /\ Same(m, r.n * q.n, r.d * q.d)
  BY <1>2, Arithmetics
<1>4. r.n \in Int /\ r.d \in Int /\ r.d > 0 /\ m.n \in Int /\ m.d \in Int /\ m.d > 0
  BY <1>2, <1>3, Unfold
<1>5. r.n * (p.d * q.n) = (p.n * q.d) * r.d /\ m.n * (r.d * q.d) = (r.n * q.n) * m.d
  BY <1>2, <1>3 DEF Same
<1> HIDE DEF r, m
<1>6. m.n * p.d = p.n * m.d
  <2> DEFINE k == r.d * q.d
  <2>1. k \in Int /\ k > 0
    BY <1>1, <1>4, Positive
  <2>2. (m.n * p.d) * k = (p.n * m.d) * k
    <3>1. (m.n * p.d) * (r.d * q.d) = (m.n * (r.d * q.d)) * p.d
      BY <1>1, <1>4
    <3>2. ((r.n * q.n) * m.d) * p.d = (r.n * (p.d * q.n)) * m.d
      BY <1>1, <1>4
    <3>3. ((p.n * q.d) * r.d) * m.d = (p.n * m.d) * (r.d * q.d)
      BY <1>1, <1>4
    <3> QED BY <1>5, <3>1, <3>2, <3>3
  <2> HIDE DEF k
  <2> QED BY <1>1, <1>4, <2>1, <2>2, Cancel, m.n * p.d \in Int, p.n * m.d \in Int
<1> QED BY <1>2, <1>3, <1>6 DEF Same, r, m

(* Lowest terms are unique, so Equivalence can compare the two integers *)
LEMMA FactorOut ==
  ASSUME NEW n \in Int, NEW d \in Int, NEW i \in Int, NEW j \in Int,
         d > 0, j > 0, Combine(n, d), n * j = i * d
  PROVE  j % d = 0
<1>1. PICK x \in Int, y \in Int : n * x + d * y = 1
  BY DEF Combine
<1>2. j = (i * x + j * y) * d
  <2>1. j * (n * x + d * y) = (n * j) * x + (j * y) * d
    OBVIOUS
  <2>2. (i * d) * x + (j * y) * d = (i * x + j * y) * d
    OBVIOUS
  <2>3. j * 1 = j
    OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2, <2>3
<1> QED BY <1>2, DividesMod, i * x + j * y \in Int, d \in Nat

THEOREM LowestIsUnique ==
  ASSUME NEW p, IsLowest(p), NEW q, IsLowest(q), Same(p, q.n, q.d)
  PROVE  p = q
<1>1. /\ p.n \in Int /\ p.d \in Int /\ p.d > 0 /\ Combine(p.n, p.d)
      /\ q.n \in Int /\ q.d \in Int /\ q.d > 0 /\ Combine(q.n, q.d)
      /\ p.n * q.d = q.n * p.d /\ q.n * p.d = p.n * q.d
  BY Unfold DEF Same
<1>2. q.d % p.d = 0 /\ p.d % q.d = 0
  BY <1>1, FactorOut
<1>3. p.d = q.d
  <2>1. p.d <= q.d /\ q.d <= p.d
    BY <1>1, <1>2, DivisorBound
  <2> QED BY <1>1, <2>1
<1>4. p.n = q.n
  BY <1>1, <1>3, Cancel
<1> QED BY <1>3, <1>4, Unfold

THEOREM CompareIsTotalOrder ==
  ASSUME NEW p, IsLowest(p), NEW q, IsLowest(q), NEW r, IsLowest(r)
  PROVE  /\ Compare(p, q) \in {-1, 0, 1} /\ Compare(p, q) = -Compare(q, p)
         /\ Compare(p, q) = 0 <=> p = q
         /\ Compare(p, q) <= 0 /\ Compare(q, r) <= 0 => Compare(p, r) <= 0
<1>1. /\ p.n \in Int /\ p.d \in Int /\ p.d > 0
      /\ q.n \in Int /\ q.d \in Int /\ q.d > 0
      /\ r.n \in Int /\ r.d \in Int /\ r.d > 0
  BY Unfold
<1>2. /\ p.n * q.d \in Int /\ q.n * p.d \in Int /\ q.n * r.d \in Int /\ r.n * q.d \in Int
      /\ p.n * r.d \in Int /\ r.n * p.d \in Int
  BY <1>1
<1>3. Compare(p, q) \in {-1, 0, 1} /\ Compare(p, q) = -Compare(q, p)
  BY <1>2 DEF Compare
<1>4. Compare(p, q) = 0 <=> p = q
  <2>1. Compare(p, q) = 0 <=> p.n * q.d = q.n * p.d
    BY <1>2 DEF Compare
  <2> QED BY <2>1, LowestIsUnique DEF Same
<1>5. ASSUME Compare(p, q) <= 0, Compare(q, r) <= 0 PROVE Compare(p, r) <= 0
  <2>1. p.n * q.d <= q.n * p.d /\ q.n * r.d <= r.n * q.d
    BY <1>2, <1>5 DEF Compare
  <2>2. \A i, j, k \in Int : i <= j /\ k > 0 => i * k <= j * k
    <3> SUFFICES ASSUME NEW i \in Int, NEW j \in Int, NEW k \in Int, i <= j, k > 0 PROVE i * k <= j * k
      OBVIOUS
    <3>1. (j - i) * k = j * k - i * k /\ j * k \in Int /\ i * k \in Int
      BY Arithmetic
    <3>2. \A u, v \in Nat : u * v >= 0
      OBVIOUS
    <3>3. (j - i) * k >= 0
      BY <3>2, j - i \in Nat, k \in Nat
    <3> QED BY <3>1, <3>3
  <2>3. (p.n * q.d) * r.d <= (q.n * p.d) * r.d /\ (q.n * r.d) * p.d <= (r.n * q.d) * p.d
    BY <1>1, <1>2, <2>1, <2>2
  <2>4. /\ (p.n * q.d) * r.d = (p.n * r.d) * q.d /\ (q.n * p.d) * r.d = (q.n * r.d) * p.d
        /\ (r.n * q.d) * p.d = (r.n * p.d) * q.d
    BY <1>1
  <2> DEFINE A == p.n * r.d  B == r.n * p.d  M == (q.n * r.d) * p.d
  <2>5. A \in Int /\ B \in Int /\ M \in Int /\ A * q.d <= M /\ M <= B * q.d
    BY <1>1, <2>3, <2>4
  <2> HIDE DEF A, B, M
  <2>6. ~(B + 1 <= A)
    <3>1. ASSUME B + 1 <= A PROVE FALSE
      <4>1. (B + 1) * q.d <= A * q.d
        BY <1>1, <2>2, <2>5, <3>1, B + 1 \in Int
      <4>2. (B + 1) * q.d = B * q.d + q.d /\ B * q.d \in Int /\ A * q.d \in Int
        BY <1>1, <2>5
      <4> QED BY <1>1, <2>5, <4>1, <4>2
    <3> QED BY <3>1
  <2>7. A <= B
    BY <2>5, <2>6
  <2> QED BY <1>2, <2>7 DEF Compare, A, B
<1> QED BY <1>3, <1>4, <1>5

-----------------------------------------------------------------------------
(* Laws of a field: both sides are in lowest terms and the same number *)

THEOREM Commutative ==
  ASSUME NEW p, IsLowest(p), NEW q, IsLowest(q)
  PROVE  Sum(p, q) = Sum(q, p) /\ Multiply(p, q) = Multiply(q, p)
<1>1. /\ p.n \in Int /\ p.d \in Int /\ p.d > 0
      /\ q.n \in Int /\ q.d \in Int /\ q.d > 0
  BY Unfold
<1>2. ASSUME NEW u, NEW v, IsLowest(u), IsLowest(v), NEW n \in Int, NEW d \in Int, d > 0,
             Same(u, n, d), Same(v, n, d)
      PROVE  u = v
  <2>1. u.n \in Int /\ u.d \in Int /\ v.n \in Int /\ v.d \in Int
    BY <1>2, Unfold
  <2>2. (u.n * v.d) * d = (v.n * u.d) * d
    <3>1. u.n * d = n * u.d /\ v.n * d = n * v.d
      BY <1>2 DEF Same
    <3>2. (u.n * v.d) * d = (u.n * d) * v.d /\ (v.n * u.d) * d = (v.n * d) * u.d /\ (n * u.d) * v.d = (n * v.d) * u.d
      BY <2>1
    <3> QED BY <3>1, <3>2
  <2>3. u.n * v.d = v.n * u.d
    <3> DEFINE A == u.n * v.d  B == v.n * u.d
    <3>1. A \in Int /\ B \in Int /\ d \in Int /\ d # 0 /\ A * d = B * d
      BY <1>2, <2>1, <2>2
    <3> HIDE DEF A, B
    <3>2. A = B
      BY <3>1, Cancel
    <3> QED BY <3>2 DEF A, B
  <2> QED BY <1>2, <2>3, LowestIsUnique DEF Same
<1>3. /\ q.n * p.d + p.n * q.d = p.n * q.d + q.n * p.d /\ q.d * p.d = p.d * q.d /\ q.n * p.n = p.n * q.n
      /\ p.n * q.d + q.n * p.d \in Int /\ p.n * q.n \in Int
  BY <1>1
<1>4. p.d * q.d \in Int /\ p.d * q.d > 0
  BY <1>1, Positive
<1>5. /\ Same(Sum(p, q), p.n * q.d + q.n * p.d, p.d * q.d) /\ Same(Sum(q, p), p.n * q.d + q.n * p.d, p.d * q.d)
      /\ Same(Multiply(p, q), p.n * q.n, p.d * q.d) /\ Same(Multiply(q, p), p.n * q.n, p.d * q.d)
  BY <1>3, Arithmetics
<1>6. IsLowest(Sum(p, q)) /\ IsLowest(Sum(q, p)) /\ IsLowest(Multiply(p, q)) /\ IsLowest(Multiply(q, p))
  BY Arithmetics
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6

-----------------------------------------------------------------------------
(* Powers *)

THEOREM PowerIsLowest ==
  ASSUME NEW p, IsLowest(p), NEW e \in Nat
  PROVE  IsLowest(PowerOf(p, e)) /\ (p.n # 0 => IsLowest(InversePowerOf(p, e)))
<1>1. p.n \in Int /\ p.d \in Int /\ p.d > 0 /\ Combine(p.n, p.d)
  BY Unfold
<1> DEFINE P(i) == /\ Pow(p.n, i) \in Int /\ Pow(p.d, i) \in Int /\ Pow(p.d, i) > 0
                   /\ Combine(Pow(p.n, i), Pow(p.d, i))
                   /\ (p.n # 0 => Pow(p.n, i) # 0)
<1>2. P(0)
  <2>1. Pow(p.n, 0) = 1 /\ Pow(p.d, 0) = 1
    BY <1>1, PowStep
  <2>2. 1 * 1 + 1 * 0 = 1
    OBVIOUS
  <2> QED BY <2>1, <2>2, CombineOf
<1>3. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
  <2> DEFINE a == Pow(p.n, i)  b == Pow(p.d, i)
  <2>1. Pow(p.n, i + 1) = a * p.n /\ Pow(p.d, i + 1) = b * p.d
    BY <1>1, PowStep
  <2>2. a \in Int /\ b \in Int /\ b > 0 /\ Combine(a, b) /\ (p.n # 0 => a # 0)
    BY <1>3
  <2> HIDE DEF a, b
  <2>3. b * p.d \in Int /\ b * p.d > 0 /\ a * p.n \in Int
    BY <1>1, <2>2, Positive
  <2>4. Combine(a, p.d) /\ Combine(b, p.n)
    <3> DEFINE Q(k) == Combine(Pow(p.n, k), p.d) /\ Combine(Pow(p.d, k), p.n)
    <3>1. Q(0)
      <4>1. Pow(p.n, 0) = 1 /\ Pow(p.d, 0) = 1
        BY <1>1, PowStep
      <4>2. 1 * 1 + p.d * 0 = 1 /\ 1 * 1 + p.n * 0 = 1
        BY <1>1
      <4> QED BY <1>1, <4>1, <4>2, CombineOf
    <3>2. ASSUME NEW k \in Nat, Q(k) PROVE Q(k + 1)
      <4>1. Pow(p.n, k + 1) = Pow(p.n, k) * p.n /\ Pow(p.d, k + 1) = Pow(p.d, k) * p.d
        BY <1>1, PowStep
      <4>2. Pow(p.n, k) \in Int /\ Pow(p.d, k) \in Int
        BY <1>1, PowType
      <4>3. Combine(p.d, p.n)
        BY <1>1, CombineSwap
      <4> QED BY <1>1, <3>2, <4>1, <4>2, <4>3, CombineProduct
    <3> HIDE DEF Q
    <3>3. \A k \in Nat : Q(k)
      BY <3>1, <3>2, NatInduction, Isa
    <3> QED BY <3>3 DEF Q, a, b
  <2>5. Combine(a * p.n, b * p.d)
    <3>1. Combine(p.n, b)
      BY <1>1, <2>2, <2>4, CombineSwap
    <3>2. Combine(a * p.n, b) /\ Combine(a * p.n, p.d)
      BY <1>1, <2>2, <2>4, <3>1, CombineProduct
    <3>3. Combine(b, a * p.n) /\ Combine(p.d, a * p.n)
      BY <1>1, <2>2, <2>3, <3>2, CombineSwap
    <3>4. Combine(b * p.d, a * p.n)
      BY <1>1, <2>2, <2>3, <3>3, CombineProduct
    <3> QED BY <2>3, <3>4, CombineSwap
  <2>6. p.n # 0 => a * p.n # 0
    <3>1. \A i1, j1 \in Int : i1 # 0 /\ j1 # 0 => i1 * j1 # 0
      OBVIOUS
    <3> QED BY <1>1, <2>2, <3>1
  <2> QED BY <2>1, <2>3, <2>5, <2>6
<1> HIDE DEF P
<1>4. \A i \in Nat : P(i)
  BY <1>2, <1>3, NatInduction, Isa
<1> DEFINE n == Pow(p.n, e)  d == Pow(p.d, e)
<1>5. n \in Int /\ d \in Int /\ d > 0 /\ Combine(n, d) /\ (p.n # 0 => n # 0)
  BY <1>4 DEF P
<1>6. IsLowest(PowerOf(p, e))
  BY <1>5, LowestOf DEF PowerOf
<1>7. ASSUME p.n # 0 PROVE IsLowest(InversePowerOf(p, e))
  <2> HIDE DEF n, d
  <2>1. Combine(d, n)
    BY <1>5, CombineSwap
  <2>2. CASE n < 0
    <3>1. Combine(-n, d)
      BY <1>5, CombineSwap
    <3>2. Combine(d, -n)
      BY <1>5, <3>1, CombineSwap, -n \in Int
    <3>3. Combine(-d, -n)
      BY <1>5, <3>2, CombineSwap, -n \in Int
    <3>4. InversePowerOf(p, e) = Fraction(-d, -n)
      BY <2>2 DEF InversePowerOf, n, d
    <3> QED BY <1>5, <2>2, <3>3, <3>4, LowestOf, -n \in Int, -d \in Int, -n > 0
  <2>3. CASE ~(n < 0)
    <3>1. InversePowerOf(p, e) = Fraction(d, n)
      BY <2>3 DEF InversePowerOf, n, d
    <3> QED BY <1>5, <1>7, <2>1, <2>3, <3>1, LowestOf
  <2> QED BY <2>2, <2>3
<1> QED BY <1>6, <1>7

-----------------------------------------------------------------------------

Lowest ==
  /\ "fraction" \in DOMAIN answer => IsLowest(answer.fraction)
  /\ SumIsExact /\ MultiplyIsExact

THEOREM Safe == Spec => []Lowest
<1> DEFINE Made == call \in Calls /\ answer = Answer(call)
           Inv == (call = NoCall /\ answer = [none |-> TRUE]) \/ Made
<1>1. \A p \in Operands : IsLowest(p)
  <2> SUFFICES ASSUME NEW p \in Operands PROVE IsLowest(p)
    OBVIOUS
  <2>1. p \in [n : Integer, d : Magnitudes \ {0}] /\ Gcd(p.n, p.d) = 1
    BY DEF Operands
  <2>2. p.n \in Int /\ p.d \in Int /\ p.d > 0 /\ p = [n |-> p.n, d |-> p.d]
    BY <2>1, ConstantsNat DEF Integer
  <2> QED BY <2>1, <2>2, GcdIsOne DEF IsLowest, Fraction
<1>2. Made => Lowest
  <2> SUFFICES ASSUME Made PROVE Lowest
    OBVIOUS
  <2>1. CASE call.op = "make"
    <3>1. call.numerator \in Int /\ call.denominator \in Int /\ call.denominator # 0
      BY <2>1, ConstantsNat DEF Calls, Integer
    <3>2. answer = [fraction |-> Reduce(call.numerator, call.denominator)]
      BY <2>1 DEF Answer
    <3> QED BY <2>1, <3>1, <3>2, ReduceIsExact DEF Lowest, SumIsExact, MultiplyIsExact
  <2>2. CASE call.op \in {"sum", "subtract", "multiply", "divide", "compare"}
    <3>1. IsLowest(call.self) /\ IsLowest(call.that)
      BY <1>1, <2>2 DEF Calls
    <3>2. CASE call.op = "sum"
      BY <3>1, <3>2, Arithmetics DEF Lowest, SumIsExact, MultiplyIsExact, Answer
    <3>3. CASE call.op = "subtract"
      BY <3>1, <3>3, Arithmetics DEF Lowest, SumIsExact, MultiplyIsExact, Answer
    <3>4. CASE call.op = "multiply"
      BY <3>1, <3>4, Arithmetics DEF Lowest, SumIsExact, MultiplyIsExact, Answer
    <3>5. CASE call.op = "divide"
      BY <3>1, <3>5, DivideIsExact DEF Lowest, SumIsExact, MultiplyIsExact, Answer
    <3>6. CASE call.op = "compare"
      BY <3>6 DEF Lowest, SumIsExact, MultiplyIsExact, Answer
    <3> QED BY <2>2, <3>2, <3>3, <3>4, <3>5, <3>6
  <2>3. CASE call.op \in {"power", "inverse"}
    <3>1. IsLowest(call.self) /\ call.exponent \in Nat
      BY <1>1, <2>3, ConstantsNat DEF Calls
    <3>2. CASE call.op = "power"
      BY <3>1, <3>2, PowerIsLowest DEF Lowest, SumIsExact, MultiplyIsExact, Answer
    <3>3. CASE call.op = "inverse"
      BY <3>1, <3>3, PowerIsLowest DEF Lowest, SumIsExact, MultiplyIsExact, Answer
    <3> QED BY <2>3, <3>2, <3>3
  <2>4. CASE call.op = "negate"
    <3>1. IsLowest(call.self)
      BY <1>1, <2>4 DEF Calls
    <3> QED BY <2>4, <3>1, Arithmetics DEF Lowest, SumIsExact, MultiplyIsExact, Answer
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Calls
<1>3. Inv => Lowest
  BY <1>2 DEF NoCall, Lowest, SumIsExact, MultiplyIsExact
<1>4. Init => Inv
  BY DEF Init
<1>5. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Next
<1> QED BY <1>3, <1>4, <1>5, PTL DEF Spec
=============================================================================
