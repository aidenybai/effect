--------------------------- MODULE ToDoubleProofs ---------------------------
EXTENDS ToDouble, PowersProofs

LEMMA Twos ==
  \A e \in Nat : /\ Pow(2, e) \in Nat /\ Pow(2, e) > 0
                 /\ Pow(2, 0) = 1 /\ Pow(2, e + 1) = Pow(2, e) * 2
  BY PowType, PowStep, 2 \in Nat, 2 > 0

LEMMA PowerAbove ==
  \A i \in Nat : i < Pow(2, i)
<1> DEFINE P(i) == i < Pow(2, i)
<1>1. P(0)
  BY Twos
<1>2. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
  BY <1>2, Twos
<1> HIDE DEF P
<1>3. \A i \in Nat : P(i)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

LEMMA BitLengthOf ==
  ASSUME NEW v \in Nat, v > 0
  PROVE  IsBitLength(BitLength(v), v)
<1> DEFINE Q(e) == v < Pow(2, e)
<1>1. Q(v)
  BY PowerAbove
<1> HIDE DEF Q
<1>2. PICK e \in Nat : Q(e) /\ \A k \in 0..(e - 1) : ~Q(k)
  BY <1>1, SmallestNatural, Isa
<1>3. e <= v
  BY <1>1, <1>2
<1>4. e # 0
  BY <1>2, Twos DEF Q
<1>5. ~Q(e - 1) /\ e - 1 \in Nat
  BY <1>2, <1>4
<1>6. e \in 1..(v + 1) /\ IsBitLength(e, v)
  <2>1. Pow(2, e - 1) \in Nat
    BY <1>5, Twos
  <2> QED BY <1>2, <1>3, <1>4, <1>5, <2>1 DEF Q, IsBitLength
<1> QED BY <1>6 DEF BitLength

LEMMA DivMod ==
  ASSUME NEW v \in Int, NEW g \in Nat, g > 0
  PROVE  v = (v \div g) * g + (v % g) /\ v \div g \in Int /\ v % g \in 0..(g - 1) /\ (v >= 0 => v \div g >= 0)
<1>1. v \div g \in Int /\ v % g \in 0..(g - 1) /\ (v >= 0 => v \div g >= 0)
  OBVIOUS
<1>2. v = (v \div g) * g + (v % g)
  OBVIOUS
<1> QED BY <1>1, <1>2

LEMMA Monotone ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Nat, a <= b
  PROVE  a * c <= b * c /\ a * c \in Int /\ b * c \in Int
<1>1. (b - a) * c = b * c - a * c /\ a * c \in Int /\ b * c \in Int
  OBVIOUS
<1>2. \A i, j \in Nat : i * j >= 0
  OBVIOUS
<1>3. (b - a) * c >= 0
  BY <1>2, b - a \in Nat
<1> QED BY <1>1, <1>3

LEMMA MonotoneBack ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Nat, a * c < b * c
  PROVE  a < b
<1>1. ASSUME b <= a PROVE FALSE
  BY <1>1, Monotone
<1> QED BY <1>1

-----------------------------------------------------------------------------
(* The last bit of the quotient is enough to round as if no digit was dropped *)

THEOREM StickyBitRounds ==
  ASSUME NEW x \in Nat, NEW y \in Nat, y > 0, NEW h \in Nat, h > 0
  PROVE  NearestEven(x, y, 4 * h, RoundEven(Sticky(x, y), 4 * h))
<1> DEFINE q == x \div y
           s == x % y
           w == Sticky(x, y)
           m == 4 * h
           r == w \div m
           t == w % m
           a == t - (w - q)
           H == h * y
<1>1. q \in Int /\ q >= 0 /\ s \in 0..(y - 1) /\ x = q * y + s
  BY DivMod
<1>2. /\ w \in Nat /\ (w = q \/ w = q + 1) /\ (w = q + 1 => s # 0)
      /\ (s # 0 => w % 2 = 1)
  <2> HIDE DEF q, s
  <2>1. w = IF s # 0 /\ q % 2 = 0 THEN q + 1 ELSE q
    BY DEF Sticky, q, s
  <2> HIDE DEF w
  <2> QED BY <1>1, <2>1
<1> HIDE DEF q, s, w
<1>3. m \in Nat /\ m > 0 /\ m \div 2 = 2 * h
  OBVIOUS
<1>4. r \in Int /\ r >= 0 /\ t \in 0..(m - 1) /\ w = r * m + t
  BY <1>2, <1>3, DivMod
<1>5. RoundEven(w, m) = IF t > 2 * h \/ (t = 2 * h /\ r % 2 = 1) THEN r + 1 ELSE r
  BY <1>3 DEF RoundEven
<1>6. t = 2 * h => w % 2 = 0
  <2>1. ASSUME t = 2 * h PROVE w = 2 * (2 * (r * h) + h)
    <3>1. r * (4 * h) = 4 * (r * h) /\ r * h \in Int
      BY <1>4
    <3> QED BY <1>4, <2>1, <3>1
  <2>2. \A k \in Int : (2 * k) % 2 = 0
    OBVIOUS
  <2> QED BY <1>4, <2>1, <2>2, 2 * (r * h) + h \in Int
<1> HIDE DEF r, t
<1>7. H \in Int /\ y <= H /\ m * y = 4 * H
  <2>1. 1 * y <= h * y /\ 1 * y = y
    BY Monotone
  <2>2. (4 * h) * y = 4 * (h * y)
    OBVIOUS
  <2> QED BY <2>1, <2>2
<1>8. x - r * (m * y) = a * y + s
  <2>1. q = r * m + a /\ r * m \in Int /\ a \in Int
    BY <1>1, <1>2, <1>3, <1>4
  <2> HIDE DEF a, m
  <2>2. \A i, j, k, l \in Int : (i * j + l) * k = i * (j * k) + l * k
    OBVIOUS
  <2>3. q * y = r * (m * y) + a * y
    BY <1>3, <1>4, <2>1, <2>2
  <2> DEFINE A == r * (m * y)  B == a * y
  <2>4. A \in Int /\ B \in Int /\ x = (A + B) + s
    BY <1>1, <1>3, <1>4, <2>1, <2>3
  <2> HIDE DEF A, B
  <2>5. x - A = B + s
    BY <1>1, <2>4
  <2> QED BY <2>5 DEF A, B
<1>9. (r + 1) * (m * y) = r * (m * y) + m * y /\ r * (m * y) \in Int /\ m * y \in Int
  BY <1>3, <1>4
<1> DEFINE X == x - r * (m * y)
           B == a * y
<1>10. a \in Int /\ a >= -1 /\ B \in Int /\ X = B + s
  BY <1>1, <1>2, <1>3, <1>4, <1>8
<1>11. /\ a >= 2 * h => B >= 2 * H
       /\ a + 1 <= 2 * h => B + y <= 2 * H
       /\ B >= -y
       /\ a <= 4 * h - 1 => B + y <= 4 * H
  <2>1. (2 * h) * y = 2 * (h * y) /\ (-1) * y = -y /\ (4 * h) * y = 4 * (h * y)
    OBVIOUS
  <2>2. (a + 1) * y = a * y + y
    BY <1>10
  <2>3. a >= 2 * h => a * y >= (2 * h) * y
    BY <1>10, Monotone
  <2>4. a + 1 <= 2 * h => (a + 1) * y <= (2 * h) * y
    BY <1>10, Monotone
  <2>5. a * y >= (-1) * y
    BY <1>10, Monotone
  <2>6. a + 1 <= 4 * h => (a + 1) * y <= (4 * h) * y
    BY <1>10, Monotone
  <2> QED BY <1>10, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6
<1>12. a = t \/ (a = t - 1 /\ s # 0)
  BY <1>1, <1>2, <1>4
<1>13. X \in Int /\ x \in Int
  BY <1>1, <1>10
<1> HIDE DEF X, B, a, H, m
<1>14. CASE t > 2 * h
  <2>1. RoundEven(w, m) = r + 1
    BY <1>5, <1>14
  <2>2. a >= 2 * h /\ a <= 4 * h - 1 /\ (a = 2 * h => s # 0)
    BY <1>4, <1>12, <1>14 DEF m
  <2>3. 2 * X > 4 * H /\ X < 4 * H
    <3>1. CASE a = 2 * h
      BY <1>1, <1>7, <1>10, <1>11, <2>2, <3>1
    <3>2. CASE a # 2 * h
      <4>1. a - 1 \in Int /\ a - 1 >= 2 * h /\ (a - 1) * y = B - y
        BY <1>10, <2>2, <3>2 DEF B
      <4>2. (a - 1) * y >= (2 * h) * y /\ (2 * h) * y = 2 * H
        BY <4>1, Monotone DEF H
      <4> QED BY <1>1, <1>7, <1>10, <1>11, <2>2, <4>1, <4>2
    <3> QED BY <3>1, <3>2
  <2>4. x - (r + 1) * (m * y) = X - 4 * H /\ (r + 1) * (m * y) - x = 4 * H - X
    BY <1>7, <1>9, <1>13 DEF X
  <2> QED BY <1>7, <1>13, <2>1, <2>3, <2>4 DEF NearestEven, w, m
<1>15. CASE t < 2 * h
  <2>1. RoundEven(w, m) = r
    BY <1>4, <1>5, <1>15
  <2>2. a + 1 <= 2 * h
    BY <1>4, <1>12, <1>15
  <2>3. 2 * X < 4 * H /\ -(2 * X) < 4 * H
    BY <1>1, <1>7, <1>10, <1>11, <2>2
  <2>4. r * (m * y) - x = -X
    BY <1>9, <1>13 DEF X
  <2> QED BY <1>7, <1>13, <2>1, <2>3, <2>4 DEF NearestEven, w, m, X
<1>16. CASE t = 2 * h
  <2>1. s = 0 /\ a = 2 * h
    BY <1>1, <1>2, <1>6, <1>12, <1>16
  <2>2. X = 2 * H
    <3>1. B = 2 * H
      <4>1. (2 * h) * y = 2 * (h * y)
        OBVIOUS
      <4> QED BY <2>1, <4>1 DEF B, H
    <3> QED BY <1>10, <2>1, <3>1
  <2>3. x - (r + 1) * (m * y) = X - 4 * H /\ (r + 1) * (m * y) - x = 4 * H - X /\ r * (m * y) - x = -X
    BY <1>7, <1>9, <1>13 DEF X
  <2>4. RoundEven(w, m) = IF r % 2 = 1 THEN r + 1 ELSE r
    BY <1>5, <1>16
  <2>5. (r % 2 = 1 => (r + 1) % 2 = 0) /\ (r % 2 # 1 => r % 2 = 0)
    BY <1>4
  <2>6. CASE r % 2 = 1
    BY <1>7, <1>13, <2>2, <2>3, <2>4, <2>5, <2>6 DEF NearestEven, w, m
  <2>7. CASE r % 2 # 1
    <3>1. RoundEven(w, m) = r /\ r % 2 = 0
      BY <2>4, <2>5, <2>7
    <3> QED BY <1>7, <1>13, <2>2, <2>3, <3>1 DEF NearestEven, w, m, X
  <2> QED BY <2>6, <2>7
<1> QED BY <1>4, <1>14, <1>15, <1>16

-----------------------------------------------------------------------------
(* The quotient is long enough, so at least two bits are dropped *)

LEMMA Lengths ==
  ASSUME n \in Nat, n > 0, d \in Nat, d > 0
  PROVE  /\ Shift \in Int /\ ScaledN \in Nat /\ ScaledD \in Nat /\ ScaledD > 0
         /\ Pow(2, QuotientBits - 1) * ScaledD <= ScaledN
<1> DEFINE i == BitLength(n)  j == BitLength(d)
<1>1. /\ i \in Nat /\ i > 0 /\ Pow(2, i - 1) <= n
      /\ j \in Nat /\ j > 0 /\ d < Pow(2, j)
  BY BitLengthOf DEF IsBitLength
<1>2. Shift = QuotientBits + j - i /\ QuotientBits \in Nat /\ QuotientBits - 1 \in Nat
  BY ConstantsType DEF Shift
<1> HIDE DEF i, j
<1>3. Shift \in Int
  BY <1>1, <1>2
<1> DEFINE Q == Pow(2, QuotientBits - 1)
<1>4. Q \in Nat /\ Q > 0
  BY <1>2, Twos
<1>5. CASE Shift > 0
  <2> DEFINE p == Pow(2, Shift)
  <2>1. Shift \in Nat /\ p \in Nat /\ p > 0
    BY <1>3, <1>5, Twos
  <2>2. ScaledN = n * p /\ ScaledD = d
    BY <1>3, <1>5 DEF ScaledN, ScaledD
  <2>3. Pow(2, i - 1) * p = Q * Pow(2, j)
    <3>1. Pow(2, i - 1) * p = Pow(2, (i - 1) + Shift)
      BY <1>1, <2>1, PowSum, i - 1 \in Nat
    <3>2. Q * Pow(2, j) = Pow(2, (QuotientBits - 1) + j)
      BY <1>1, <1>2, PowSum
    <3>3. (i - 1) + Shift = (QuotientBits - 1) + j
      BY <1>1, <1>2
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. Pow(2, i - 1) \in Nat /\ Pow(2, j) \in Nat
    BY <1>1, Twos
  <2> HIDE DEF p, Q
  <2>5. Pow(2, i - 1) * p <= n * p
    BY <1>1, <2>1, <2>4, Monotone
  <2>6. d * Q <= Pow(2, j) * Q /\ d * Q = Q * d /\ Pow(2, j) * Q = Q * Pow(2, j)
    <3>1. d * Q <= Pow(2, j) * Q
      BY <1>1, <1>4, <2>4, Monotone
    <3>2. \A u, v \in Int : u * v = v * u
      OBVIOUS
    <3> QED BY <1>4, <2>4, <3>1, <3>2
  <2>7. Q * d <= n * p
    <3>1. Q * d \in Int /\ n * p \in Int /\ Q * Pow(2, j) \in Int
      BY <1>4, <2>1, <2>4
    <3> QED BY <2>3, <2>5, <2>6, <3>1
  <2>8. n * p \in Nat
    BY <2>1
  <2> QED BY <1>3, <2>2, <2>7, <2>8 DEF Q
<1>6. CASE ~(Shift > 0)
  <2> DEFINE k == -Shift  p == Pow(2, k)
  <2>1. k \in Nat /\ p \in Nat /\ p > 0
    BY <1>3, <1>6, Twos
  <2>2. ScaledN = n /\ ScaledD = d * p
    <3>1. CASE Shift < 0
      BY <1>3, <1>6, <3>1 DEF ScaledN, ScaledD
    <3>2. CASE Shift = 0
      <4>1. d * 1 = d
        OBVIOUS
      <4> QED BY <3>2, <4>1, Twos DEF ScaledN, ScaledD
    <3> QED BY <1>3, <1>6, <3>1, <3>2
  <2>3. Pow(2, i - 1) = Q * (Pow(2, j) * p)
    <3>1. Pow(2, j) * p = Pow(2, j + k)
      BY <1>1, <2>1, PowSum
    <3>2. Q * Pow(2, j + k) = Pow(2, (QuotientBits - 1) + (j + k))
      BY <1>1, <1>2, <2>1, PowSum, j + k \in Nat
    <3>3. i - 1 = (QuotientBits - 1) + (j + k)
      BY <1>1, <1>2
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. Pow(2, j) \in Nat
    BY <1>1, Twos
  <2> HIDE DEF k, p, Q
  <2>5. d * p <= Pow(2, j) * p /\ d * p \in Int /\ Pow(2, j) * p \in Int
    BY <1>1, <2>1, <2>4, Monotone
  <2>6. (d * p) * Q <= (Pow(2, j) * p) * Q
    BY <1>4, <2>5, Monotone
  <2>7. Q * (d * p) <= n
    <3>1. \A u, v \in Int : u * v = v * u
      OBVIOUS
    <3>2. (d * p) * Q = Q * (d * p) /\ (Pow(2, j) * p) * Q = Q * (Pow(2, j) * p)
      BY <1>4, <2>5, <3>1
    <3>3. Q * (d * p) <= Pow(2, i - 1)
      BY <2>3, <2>6, <3>2
    <3>4. Q * (d * p) \in Int /\ Pow(2, i - 1) \in Int
      BY <1>1, <1>4, <2>5, Twos
    <3> QED BY <1>1, <3>3, <3>4
  <2>8. d * p > 0
    <3>1. \A u, v \in Nat : u > 0 /\ v > 0 => u * v > 0
      OBVIOUS
    <3> QED BY <2>1, <3>1
  <2> QED BY <1>3, <2>2, <2>5, <2>7, <2>8 DEF Q
<1> QED BY <1>5, <1>6

LEMMA StickyBound ==
  ASSUME NEW x \in Nat, NEW y \in Nat, y > 0, NEW Q \in Nat, Q * y <= x
  PROVE  Sticky(x, y) \in Nat /\ Sticky(x, y) >= Q
<1> DEFINE q == x \div y  s == x % y
<1>1. q \in Int /\ q >= 0 /\ s \in 0..(y - 1) /\ x = q * y + s
  BY DivMod
<1> HIDE DEF q, s
<1>2. Q * y < (q + 1) * y
  <2>1. (q + 1) * y = q * y + y /\ q * y \in Int /\ Q * y \in Int
    BY <1>1
  <2> QED BY <1>1, <2>1
<1>3. Q < q + 1
  BY <1>1, <1>2, MonotoneBack, q + 1 \in Int
<1>4. Sticky(x, y) = q \/ Sticky(x, y) = q + 1
  BY DEF Sticky, q
<1> QED BY <1>1, <1>3, <1>4

LEMMA LengthMonotone ==
  ASSUME NEW v \in Nat, NEW b, IsBitLength(b, v), NEW k \in Nat, Pow(2, k) <= v
  PROVE  b >= k + 1
<1>1. b \in Nat /\ v < Pow(2, b)
  BY DEF IsBitLength
<1>2. ASSUME b <= k PROVE FALSE
  <2>1. Pow(2, b) <= Pow(2, k) /\ Pow(2, b) \in Nat /\ Pow(2, k) \in Nat
    BY <1>1, <1>2, PowMonotone, Twos
  <2> QED BY <1>1, <2>1
<1> QED BY <1>1, <1>2

THEOREM RoundsOnce ==
  ASSUME n \in Nat, n > 0, d \in Nat, d > 0
  PROVE  IsRounded /\ IsDouble
<1> DEFINE l == BitLength(Quotient)
<1>1. /\ Shift \in Int /\ ScaledN \in Nat /\ ScaledD \in Nat /\ ScaledD > 0
      /\ Pow(2, QuotientBits - 1) * ScaledD <= ScaledN
  BY Lengths
<1>2. /\ QuotientBits \in Nat /\ MantissaBits \in Nat /\ MantissaBits > 0 /\ QuotientBits - 1 \in Nat
      /\ QuotientBits >= MantissaBits + 2 /\ MinExponent \in Int
  BY ConstantsType DEF MinExponent
<1>3. Quotient \in Nat /\ Quotient >= Pow(2, QuotientBits - 1) /\ Pow(2, QuotientBits - 1) \in Nat /\ Pow(2, QuotientBits - 1) > 0
  BY <1>1, <1>2, StickyBound, Twos DEF Quotient
<1>4. IsBitLength(l, Quotient)
  BY <1>3, BitLengthOf
<1> HIDE DEF l
<1>5. l \in Nat /\ l >= QuotientBits
  <2>1. l >= (QuotientBits - 1) + 1
    BY <1>2, <1>3, <1>4, LengthMonotone
  <2> QED BY <1>2, <1>4, <2>1 DEF IsBitLength
<1>6. /\ Exponent \in Int /\ Exponent >= MinExponent /\ Drop \in Int /\ Drop >= l - MantissaBits
      /\ (Exponent > MinExponent => Drop = l - MantissaBits)
  BY <1>1, <1>2, <1>5 DEF Exponent, Drop, Max, l
<1>7. Drop \in Nat /\ Drop - 2 \in Nat
  BY <1>2, <1>5, <1>6
<1> DEFINE h == Pow(2, Drop - 2)
           m == Pow(2, Drop)
<1>8. h \in Nat /\ h > 0 /\ m = 4 * h
  <2>1. h \in Nat /\ h > 0 /\ Pow(2, (Drop - 2) + 1) = h * 2
    BY <1>7, Twos
  <2>2. (Drop - 2) + 1 \in Nat /\ ((Drop - 2) + 1) + 1 = Drop
    BY <1>7
  <2>3. m = Pow(2, (Drop - 2) + 1) * 2
    BY <2>2, Twos
  <2> HIDE DEF h, m
  <2> QED BY <2>1, <2>3
<1>9. IsRounded
  BY <1>1, <1>8, StickyBitRounds DEF IsRounded, Mantissa, Quotient
<1> DEFINE r == Quotient \div m  t == Quotient % m
<1> HIDE DEF h, m
<1>10. m \in Nat /\ m > 0
  BY <1>8
<1>11. r \in Int /\ r >= 0 /\ t \in 0..(m - 1) /\ Quotient = r * m + t
  BY <1>3, <1>10, DivMod
<1>12. Mantissa = r \/ Mantissa = r + 1
  BY DEF Mantissa, RoundEven, m
<1> HIDE DEF r, t
<1>13. Quotient < Pow(2, l) /\ Pow(2, l - 1) <= Quotient /\ l - 1 \in Nat
  BY <1>4, <1>5 DEF IsBitLength
<1>14. Mantissa <= Pow(2, MantissaBits)
  <2> DEFINE M == Pow(2, MantissaBits)
  <2>1. M \in Nat
    BY <1>2, Twos
  <2>2. Pow(2, l) <= M * m
    <3>1. M * m = Pow(2, MantissaBits + Drop)
      BY <1>2, <1>7, PowSum DEF m
    <3>2. l <= MantissaBits + Drop
      BY <1>2, <1>5, <1>6
    <3> QED BY <1>2, <1>5, <1>7, <3>1, <3>2, PowMonotone, MantissaBits + Drop \in Nat
  <2>3. r * m < M * m
    <3>1. r * m \in Int /\ M * m \in Int /\ Pow(2, l) \in Int
      BY <1>5, <1>10, <1>11, <2>1, Twos
    <3> DEFINE A == r * m  B == M * m  C == Pow(2, l)
    <3>2. A \in Int /\ B \in Int /\ C \in Int /\ C <= B /\ Quotient = A + t /\ Quotient < C
      BY <1>11, <1>13, <2>2, <3>1
    <3> HIDE DEF A, B, C
    <3>3. A < B
      BY <1>3, <1>10, <1>11, <3>2
    <3> QED BY <3>3 DEF A, B
  <2> HIDE DEF M
  <2>4. r < M
    BY <1>10, <1>11, <2>1, <2>3, MonotoneBack
  <2> QED BY <1>11, <1>12, <2>1, <2>4 DEF M
<1>15. ASSUME Exponent > MinExponent PROVE Mantissa >= Pow(2, MantissaBits - 1)
  <2> DEFINE M == Pow(2, MantissaBits - 1)
  <2>1. M \in Nat /\ MantissaBits - 1 \in Nat
    BY <1>2, Twos
  <2>2. M * m = Pow(2, l - 1)
    <3>1. M * m = Pow(2, (MantissaBits - 1) + Drop)
      BY <1>7, <2>1, PowSum DEF m
    <3>2. (MantissaBits - 1) + Drop = l - 1
      BY <1>2, <1>5, <1>6, <1>15
    <3> QED BY <3>1, <3>2
  <2>3. M * m < (r + 1) * m
    <3>1. (r + 1) * m = r * m + m /\ r * m \in Int /\ M * m \in Int
      BY <1>10, <1>11, <2>1
    <3> DEFINE A == r * m  B == M * m  C == (r + 1) * m
    <3>2. A \in Int /\ B \in Int /\ C = A + m /\ B <= Quotient /\ Quotient = A + t
      BY <1>11, <1>13, <2>2, <3>1
    <3> HIDE DEF A, B, C
    <3>3. B < C
      BY <1>3, <1>10, <1>11, <3>2
    <3> QED BY <3>3 DEF B, C
  <2> HIDE DEF M
  <2>4. M < r + 1
    BY <1>10, <1>11, <2>1, <2>3, MonotoneBack, r + 1 \in Int
  <2> QED BY <1>11, <1>12, <2>1, <2>4 DEF M
<1> QED BY <1>6, <1>9, <1>14, <1>15 DEF IsDouble

THEOREM Safe == Spec => [](IsRounded /\ IsDouble)
<1> DEFINE Inv == n \in Nat /\ n > 0 /\ d \in Nat /\ d > 0
<1>1. Init => Inv
  BY ConstantsType DEF Init
<1>2. Inv /\ [Next]_<<n, d>> => Inv'
  BY DEF Next
<1>3. Inv => IsRounded /\ IsDouble
  BY RoundsOnce
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
=============================================================================
