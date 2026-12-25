--------------------------- MODULE DecimalsProofs ---------------------------
EXTENDS Decimals, PowersProofs

LEMMA Tens ==
  ASSUME NEW e \in Nat
  PROVE  Pow(10, e) \in Nat /\ Pow(10, e) > 0 /\ Pow(10, e + 1) = Pow(10, e) * 10 /\ Pow(10, 0) = 1
  BY PowType, PowStep

LEMMA MakeFields == \A v, s : Make(v, s).value = v /\ Make(v, s).scale = s
  BY DEF Make

LEMMA MakeType == \A v, s \in Int : Make(v, s) \in Decimal
  BY DEF Make, Decimal

LEMMA MaxType ==
  ASSUME NEW a \in Int, NEW b \in Int
  PROVE  Max(a, b) \in Int /\ a <= Max(a, b) /\ b <= Max(a, b) /\ (Max(a, b) = a \/ Max(a, b) = b)
  BY DEF Max

LEMMA Arithmetic ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Int
  PROVE  /\ (a + b) * c = a * c + b * c /\ (a - b) * c = a * c - b * c /\ (-a) * c = -(a * c)
         /\ (a * b) * c = a * (b * c) /\ a * b = b * a /\ a * b \in Int
  OBVIOUS

LEMMA AtType ==
  ASSUME NEW x \in Decimal, NEW s \in Int, x.scale <= s
  PROVE  At(x, s) \in Int /\ x.value \in Int /\ x.scale \in Int
<1>1. x.value \in Int /\ x.scale \in Int
  BY DEF Decimal
<1>2. s - x.scale \in Nat
  BY <1>1
<1> QED BY <1>1, <1>2, Tens, Arithmetic DEF At

(* A finer unit multiplies the count by a power of ten *)
LEMMA Refine ==
  ASSUME NEW x \in Decimal, NEW s \in Int, NEW t \in Int, x.scale <= s, s <= t
  PROVE  At(x, t) = At(x, s) * Pow(10, t - s)
<1>1. x.value \in Int /\ x.scale \in Int
  BY DEF Decimal
<1>2. s - x.scale \in Nat /\ t - s \in Nat /\ t - x.scale = (s - x.scale) + (t - s)
  BY <1>1
<1>3. Pow(10, t - x.scale) = Pow(10, s - x.scale) * Pow(10, t - s)
  BY <1>2, PowSum
<1>4. Pow(10, s - x.scale) \in Int /\ Pow(10, t - s) \in Int
  BY <1>2, Tens
<1>5. x.value * (Pow(10, s - x.scale) * Pow(10, t - s)) = (x.value * Pow(10, s - x.scale)) * Pow(10, t - s)
  BY <1>1, <1>4, Arithmetic
<1> QED BY <1>3, <1>5 DEF At

LEMMA AtOwnScale ==
  ASSUME NEW x \in Decimal
  PROVE  At(x, x.scale) = x.value
<1>1. x.value \in Int /\ x.scale \in Int /\ x.scale - x.scale = 0
  BY DEF Decimal
<1> QED BY <1>1, PowStep DEF At

LEMMA ScaleUp ==
  ASSUME NEW x \in Decimal, NEW s \in Int, x.scale <= s
  PROVE  Scale(x, s) \in Decimal /\ Scale(x, s).scale = s /\ Scale(x, s).value = At(x, s)
<1>1. At(x, s) \in Int /\ x.scale \in Int
  BY AtType
<1>2. CASE x.scale < s
  BY <1>1, <1>2, MakeFields, MakeType DEF Scale, At
<1>3. CASE x.scale = s
  BY <1>1, <1>3, AtOwnScale DEF Scale
<1> QED BY <1>1, <1>2, <1>3

(* Scaling up keeps the number *)
THEOREM ScaleUpIsExact ==
  ASSUME NEW x \in Decimal, NEW s \in Int, NEW t \in Int, x.scale <= s, s <= t
  PROVE  At(Scale(x, s), t) = At(x, t)
  BY ScaleUp, Refine DEF At

-----------------------------------------------------------------------------
(* sum, subtract, negate and multiply are the ones of the numbers *)

LEMMA AtZero ==
  ASSUME NEW x \in Decimal, x.value = 0, NEW s \in Int, x.scale <= s
  PROVE  At(x, s) = 0
<1>1. s - x.scale \in Nat
  BY DEF Decimal
<1> QED BY <1>1, Tens DEF At

LEMMA ExactAtOne ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW z \in Decimal, NEW s \in Int, NEW t \in Int,
         x.scale <= s, y.scale <= s, z.scale <= s, s <= t
  PROVE  /\ At(z, s) = At(x, s) + At(y, s) => At(z, t) = At(x, t) + At(y, t)
         /\ At(z, s) = At(x, s) - At(y, s) => At(z, t) = At(x, t) - At(y, t)
<1>1. At(x, s) \in Int /\ At(y, s) \in Int /\ At(z, s) \in Int
  BY AtType
<1>2. /\ At(x, t) = At(x, s) * Pow(10, t - s) /\ At(y, t) = At(y, s) * Pow(10, t - s)
      /\ At(z, t) = At(z, s) * Pow(10, t - s)
  BY Refine
<1>3. Pow(10, t - s) \in Int
  BY Tens, t - s \in Nat
<1>4. \A a, b, c, d \in Int : (a = b + c => a * d = b * d + c * d) /\ (a = b - c => a * d = b * d - c * d)
  <2> SUFFICES ASSUME NEW a \in Int, NEW b \in Int, NEW c \in Int, NEW d \in Int
               PROVE  (a = b + c => a * d = b * d + c * d) /\ (a = b - c => a * d = b * d - c * d)
    OBVIOUS
  <2>1. (b + c) * d = b * d + c * d /\ (b - c) * d = b * d - c * d
    OBVIOUS
  <2> QED BY <2>1
<1> QED BY <1>1, <1>2, <1>3, <1>4

THEOREM SumExact ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW t \in Int, x.scale <= t, y.scale <= t
  PROVE  /\ Sum(x, y) \in Decimal /\ Sum(x, y).scale <= Max(x.scale, y.scale)
         /\ At(Sum(x, y), t) = At(x, t) + At(y, t)
<1> DEFINE m == Max(x.scale, y.scale)
<1>1. /\ x.scale \in Int /\ y.scale \in Int /\ x.value \in Int /\ y.value \in Int
      /\ m \in Int /\ x.scale <= m /\ y.scale <= m /\ m <= t
  BY MaxType DEF Decimal
<1>2. At(x, t) \in Int /\ At(y, t) \in Int /\ At(x, m) \in Int /\ At(y, m) \in Int
  BY <1>1, AtType
<1>3. CASE y.value = 0
  <2>1. At(y, t) = 0 /\ Sum(x, y) = x
    BY <1>3, AtZero DEF Sum
  <2> QED BY <1>1, <1>2, <2>1
<1>4. CASE y.value # 0 /\ x.value = 0
  <2>1. At(x, t) = 0 /\ Sum(x, y) = y
    BY <1>4, AtZero DEF Sum
  <2> QED BY <1>1, <1>2, <2>1
<1>5. CASE y.value # 0 /\ x.value # 0
  <2>1. Sum(x, y) = Make(At(x, m) + At(y, m), m)
    <3>1. CASE x.scale > y.scale
      <4>1. m = x.scale /\ Scale(y, m).value = At(y, m) /\ At(x, m) = x.value
        BY <1>1, <3>1, ScaleUp, AtOwnScale DEF Max
      <4> HIDE DEF m
      <4>2. Sum(x, y) = Make(At(y, m) + At(x, m), m)
        BY <1>5, <3>1, <4>1 DEF Sum
      <4> QED BY <1>2, <4>2
    <3>2. CASE x.scale < y.scale
      <4>1. m = y.scale /\ Scale(x, m).value = At(x, m) /\ At(y, m) = y.value
        BY <1>1, <3>2, ScaleUp, AtOwnScale DEF Max
      <4> HIDE DEF m
      <4>2. ~(x.scale > y.scale)
        BY <1>1, <3>2
      <4> QED BY <1>5, <3>2, <4>1, <4>2 DEF Sum
    <3>3. CASE x.scale = y.scale
      <4>1. m = x.scale /\ m = y.scale /\ At(x, m) = x.value /\ At(y, m) = y.value
        BY <1>1, <3>3, AtOwnScale DEF Max
      <4> HIDE DEF m
      <4>2. ~(x.scale > y.scale) /\ ~(x.scale < y.scale)
        BY <1>1, <3>3
      <4> QED BY <1>5, <4>1, <4>2 DEF Sum
    <3> QED BY <1>1, <3>1, <3>2, <3>3
  <2> HIDE DEF m
  <2> DEFINE z == Make(At(x, m) + At(y, m), m)
  <2>2. z \in Decimal /\ z.scale = m /\ z.value = At(x, m) + At(y, m)
    BY <1>1, <1>2, MakeType, MakeFields
  <2>3. At(z, m) = At(x, m) + At(y, m)
    BY <2>2, AtOwnScale
  <2>4. At(z, t) = At(x, t) + At(y, t)
    BY <1>1, <2>2, <2>3, ExactAtOne
  <2> QED BY <1>1, <2>1, <2>2, <2>4 DEF m
<1> QED BY <1>3, <1>4, <1>5

THEOREM NegateExact ==
  ASSUME NEW x \in Decimal, NEW t \in Int, x.scale <= t
  PROVE  Negate(x) \in Decimal /\ Negate(x).scale = x.scale /\ At(Negate(x), t) = -At(x, t)
<1>1. x.value \in Int /\ x.scale \in Int /\ t - x.scale \in Nat
  BY DEF Decimal
<1>2. Pow(10, t - x.scale) \in Int
  BY <1>1, Tens
<1>3. (-x.value) * Pow(10, t - x.scale) = -(x.value * Pow(10, t - x.scale))
  BY <1>1, <1>2, Arithmetic
<1> QED BY <1>1, <1>3, MakeFields, MakeType DEF Negate, At

(* subtract is written on its own in the source, and is the sum with the negation *)
THEOREM SubtractExact ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW t \in Int, x.scale <= t, y.scale <= t
  PROVE  /\ Subtract(x, y) \in Decimal /\ Subtract(x, y).scale <= Max(x.scale, y.scale)
         /\ At(Subtract(x, y), t) = At(x, t) - At(y, t)
         /\ Subtract(x, y) = Sum(x, Negate(y))
<1> DEFINE n == Negate(y)
<1>1. n \in Decimal /\ n.scale = y.scale /\ At(n, t) = -At(y, t) /\ n.value = -y.value
  BY NegateExact, MakeFields DEF Negate
<1>2. /\ x.scale \in Int /\ y.scale \in Int /\ x.value \in Int /\ y.value \in Int
      /\ At(x, t) \in Int /\ At(y, t) \in Int
  BY AtType DEF Decimal
<1>3. Subtract(x, y) = Sum(x, n)
  <2>1. n.value = 0 <=> y.value = 0
    BY <1>1, <1>2
  <2>2. CASE y.value = 0
    BY <2>1, <2>2 DEF Subtract, Sum
  <2>3. CASE y.value # 0 /\ x.value = 0
    BY <2>1, <2>3 DEF Subtract, Sum, Negate
  <2>4. CASE y.value # 0 /\ x.value # 0
    <3>1. CASE x.scale > y.scale
      <4>1. Scale(y, x.scale).value = At(y, x.scale) /\ Scale(n, x.scale).value = At(n, x.scale)
        BY <1>1, <1>2, <3>1, ScaleUp
      <4>2. At(n, x.scale) = -At(y, x.scale) /\ At(y, x.scale) \in Int
        BY <1>2, <3>1, NegateExact, AtType
      <4> HIDE DEF n
      <4>3. x.value - At(y, x.scale) = -At(y, x.scale) + x.value
        BY <1>2, <4>2
      <4> QED BY <1>1, <2>1, <2>4, <3>1, <4>1, <4>2, <4>3 DEF Subtract, Sum
    <3>2. CASE x.scale < y.scale
      <4>1. ~(x.scale > y.scale) /\ Scale(x, y.scale).value = At(x, y.scale) /\ At(x, y.scale) \in Int
        BY <1>2, <3>2, ScaleUp, AtType
      <4> HIDE DEF n
      <4>2. At(x, y.scale) - y.value = At(x, y.scale) + (-y.value)
        BY <1>2, <4>1
      <4> QED BY <1>1, <2>1, <2>4, <3>2, <4>1, <4>2 DEF Subtract, Sum
    <3>3. CASE x.scale = y.scale
      <4> HIDE DEF n
      <4>1. ~(x.scale > y.scale) /\ ~(x.scale < y.scale) /\ x.value - y.value = x.value + (-y.value)
        BY <1>2, <3>3
      <4> QED BY <1>1, <2>1, <2>4, <4>1 DEF Subtract, Sum
    <3> QED BY <1>2, <3>1, <3>2, <3>3
  <2> QED BY <2>2, <2>3, <2>4
<1>4. Sum(x, n) \in Decimal /\ Sum(x, n).scale <= Max(x.scale, y.scale) /\ At(Sum(x, n), t) = At(x, t) + At(n, t)
  <2> HIDE DEF n
  <2> QED BY <1>1, SumExact
<1> HIDE DEF n
<1>5. At(x, t) + At(n, t) = At(x, t) - At(y, t)
  BY <1>1, <1>2
<1> QED BY <1>3, <1>4, <1>5 DEF n

THEOREM MultiplyExact ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW s \in Int, NEW t \in Int, x.scale <= s, y.scale <= t
  PROVE  /\ Multiply(x, y) \in Decimal
         /\ Multiply(x, y).scale = IF x.value = 0 \/ y.value = 0 THEN 0 ELSE x.scale + y.scale
         /\ x.value # 0 /\ y.value # 0 => At(Multiply(x, y), s + t) = At(x, s) * At(y, t)
         /\ x.value = 0 \/ y.value = 0 => Multiply(x, y).value = 0 /\ At(x, s) * At(y, t) = 0
<1>1. x.value \in Int /\ y.value \in Int /\ x.scale \in Int /\ y.scale \in Int
  BY DEF Decimal
<1>2. CASE x.value = 0 \/ y.value = 0
  <2>1. At(x, s) = 0 \/ At(y, t) = 0
    BY <1>2, AtZero
  <2>2. At(x, s) \in Int /\ At(y, t) \in Int
    BY AtType
  <2>3. \A a \in Int : a * 0 = 0 /\ 0 * a = 0
    OBVIOUS
  <2> QED BY <1>2, <2>1, <2>2, <2>3, MakeFields, MakeType DEF Multiply, Zero
<1>3. CASE x.value # 0 /\ y.value # 0
  <2>1. s - x.scale \in Nat /\ t - y.scale \in Nat
    BY <1>1
  <2>2. (s + t) - (x.scale + y.scale) = (s - x.scale) + (t - y.scale)
    BY <1>1
  <2>3. Pow(10, (s + t) - (x.scale + y.scale)) = Pow(10, s - x.scale) * Pow(10, t - y.scale)
    BY <2>1, <2>2, PowSum
  <2>4. Pow(10, s - x.scale) \in Int /\ Pow(10, t - y.scale) \in Int
    BY <2>1, Tens
  <2>5. \A a, b, p, q \in Int : (a * b) * (p * q) = (a * p) * (b * q)
    OBVIOUS
  <2>6. Multiply(x, y) = Make(x.value * y.value, x.scale + y.scale)
    BY <1>3 DEF Multiply
  <2>7. x.value * y.value \in Int /\ x.scale + y.scale \in Int
    BY <1>1
  <2>8. At(Multiply(x, y), s + t) = (x.value * y.value) * Pow(10, (s + t) - (x.scale + y.scale))
    BY <2>6, MakeFields DEF At
  <2>9. At(Multiply(x, y), s + t) = At(x, s) * At(y, t)
    BY <1>1, <2>3, <2>4, <2>5, <2>8 DEF At
  <2> QED BY <1>3, <2>6, <2>7, <2>9, MakeFields, MakeType
<1> QED BY <1>2, <1>3

-----------------------------------------------------------------------------
(* The order *)

LEMMA CmpScaled ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW p \in Int, p > 0
  PROVE  Cmp(a * p, b * p) = Cmp(a, b)
<1>1. a < b => a * p < b * p
  <2>1. (b - a) * p = b * p - a * p
    OBVIOUS
  <2>2. a < b => (b - a) * p > 0
    <3>1. \A c \in Int : c > 0 => c * p > 0
      OBVIOUS
    <3> QED BY <3>1, b - a \in Int
  <2> QED BY <2>1, <2>2
<1>2. b < a => b * p < a * p
  <2>1. (a - b) * p = a * p - b * p
    OBVIOUS
  <2>2. b < a => (a - b) * p > 0
    <3>1. \A c \in Int : c > 0 => c * p > 0
      OBVIOUS
    <3> QED BY <3>1, a - b \in Int
  <2> QED BY <2>1, <2>2
<1>3. a * p \in Int /\ b * p \in Int
  OBVIOUS
<1> QED BY <1>1, <1>2, <1>3 DEF Cmp

LEMMA CmpAtRefined ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW s \in Int, NEW t \in Int,
         x.scale <= s, y.scale <= s, s <= t
  PROVE  Cmp(At(x, t), At(y, t)) = Cmp(At(x, s), At(y, s))
<1>1. At(x, t) = At(x, s) * Pow(10, t - s) /\ At(y, t) = At(y, s) * Pow(10, t - s)
  BY Refine
<1>2. Pow(10, t - s) \in Int /\ Pow(10, t - s) > 0
  BY Tens, t - s \in Nat
<1> QED BY <1>1, <1>2, AtType, CmpScaled

LEMMA SignOfNumber ==
  ASSUME NEW x \in Decimal, NEW t \in Int, x.scale <= t
  PROVE  Sign(x) = Cmp(At(x, t), 0)
<1>1. x.value \in Int /\ t - x.scale \in Nat
  BY DEF Decimal
<1>2. Pow(10, t - x.scale) \in Int /\ Pow(10, t - x.scale) > 0
  BY <1>1, Tens
<1>3. Cmp(x.value * Pow(10, t - x.scale), 0 * Pow(10, t - x.scale)) = Cmp(x.value, 0)
  BY <1>1, <1>2, CmpScaled
<1> QED BY <1>2, <1>3 DEF Sign, At

LEMMA CmpBySign ==
  ASSUME NEW a \in Int, NEW b \in Int
  PROVE  /\ Cmp(a, 0) # Cmp(b, 0) => Cmp(a, b) = IF Cmp(a, 0) < Cmp(b, 0) THEN -1 ELSE 1
         /\ Cmp(a, 0) = 0 /\ Cmp(b, 0) = 0 => Cmp(a, b) = 0
  BY DEF Cmp

THEOREM CompareNumeric ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW t \in Int, x.scale <= t, y.scale <= t
  PROVE  Compare(x, y) = Cmp(At(x, t), At(y, t))
<1> DEFINE m == Max(x.scale, y.scale)
<1>1. /\ x.scale \in Int /\ y.scale \in Int /\ x.value \in Int /\ y.value \in Int
      /\ m \in Int /\ x.scale <= m /\ y.scale <= m /\ m <= t
  BY MaxType DEF Decimal
<1>2. Cmp(At(x, t), At(y, t)) = Cmp(At(x, m), At(y, m))
  BY <1>1, CmpAtRefined
<1>3. At(x, t) \in Int /\ At(y, t) \in Int /\ Sign(x) = Cmp(At(x, t), 0) /\ Sign(y) = Cmp(At(y, t), 0)
  BY AtType, SignOfNumber
<1>4. CASE x.scale = y.scale
  <2>1. m = x.scale /\ m = y.scale
    BY <1>1, <1>4 DEF Max
  <2>2. At(x, m) = x.value /\ At(y, m) = y.value
    BY <2>1, AtOwnScale
  <2> HIDE DEF m
  <2> QED BY <1>2, <1>4, <2>2 DEF Compare
<1>5. CASE x.scale # y.scale /\ Sign(x) # Sign(y)
  BY <1>3, <1>5, CmpBySign DEF Compare
<1>6. CASE x.scale # y.scale /\ Sign(x) = Sign(y) /\ Sign(x) = 0
  BY <1>3, <1>6, CmpBySign DEF Compare
<1>7. CASE x.scale # y.scale /\ Sign(x) = Sign(y) /\ Sign(x) # 0
  <2>1. CASE x.scale > y.scale
    <3>1. m = x.scale
      BY <1>1, <2>1 DEF Max
    <3>2. At(x, m) = x.value /\ At(y, m) = y.value * Pow(10, x.scale - y.scale)
      BY <3>1, AtOwnScale DEF At
    <3> HIDE DEF m
    <3> QED BY <1>2, <1>7, <2>1, <3>2 DEF Compare
  <2>2. CASE x.scale < y.scale
    <3>1. m = y.scale /\ ~(x.scale > y.scale)
      BY <1>1, <2>2 DEF Max
    <3>2. At(y, m) = y.value /\ At(x, m) = x.value * Pow(10, y.scale - x.scale)
      BY <3>1, AtOwnScale DEF At
    <3> HIDE DEF m
    <3> QED BY <1>2, <1>7, <2>2, <3>1, <3>2 DEF Compare
  <2> QED BY <1>1, <1>7, <2>1, <2>2
<1> QED BY <1>4, <1>5, <1>6, <1>7

THEOREM CompareIsTotalOrder ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW z \in Decimal
  PROVE  /\ Compare(x, y) \in {-1, 0, 1}
         /\ Compare(x, x) = 0
         /\ Compare(y, x) = -Compare(x, y)
         /\ Compare(x, y) <= 0 /\ Compare(y, z) <= 0 => Compare(x, z) <= 0
         /\ Compare(x, y) = 0 /\ Compare(y, z) = 0 => Compare(x, z) = 0
<1> DEFINE t == Max(Max(x.scale, y.scale), z.scale)
<1>1. x.scale \in Int /\ y.scale \in Int /\ z.scale \in Int
  BY DEF Decimal
<1>2. t \in Int /\ x.scale <= t /\ y.scale <= t /\ z.scale <= t
  BY <1>1 DEF Max
<1> HIDE DEF t
<1>3. At(x, t) \in Int /\ At(y, t) \in Int /\ At(z, t) \in Int
  BY <1>2, AtType
<1>4. /\ Compare(x, y) = Cmp(At(x, t), At(y, t)) /\ Compare(y, x) = Cmp(At(y, t), At(x, t))
      /\ Compare(y, z) = Cmp(At(y, t), At(z, t)) /\ Compare(x, z) = Cmp(At(x, t), At(z, t))
      /\ Compare(x, x) = Cmp(At(x, t), At(x, t))
  BY <1>2, CompareNumeric
<1> QED BY <1>3, <1>4 DEF Cmp

(* The order fits the sum and the negation *)
THEOREM CompareFits ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW z \in Decimal
  PROVE  /\ Compare(Sum(x, z), Sum(y, z)) = Compare(x, y)
         /\ Compare(Negate(x), Negate(y)) = Compare(y, x)
         /\ Compare(Sum(x, y), Sum(y, x)) = 0
         /\ Compare(Sum(Sum(x, y), z), Sum(x, Sum(y, z))) = 0
         /\ Compare(Sum(x, Negate(x)), Zero) = 0
<1> DEFINE t == Max(Max(Max(x.scale, y.scale), z.scale), 0)
<1>1. x.scale \in Int /\ y.scale \in Int /\ z.scale \in Int
  BY DEF Decimal
<1>2. t \in Int /\ x.scale <= t /\ y.scale <= t /\ z.scale <= t /\ 0 <= t
  BY <1>1 DEF Max
<1> HIDE DEF t
<1>3. At(x, t) \in Int /\ At(y, t) \in Int /\ At(z, t) \in Int
  BY <1>2, AtType
<1>4. \A u, v \in Decimal : u.scale <= t /\ v.scale <= t =>
        /\ Sum(u, v) \in Decimal /\ Sum(u, v).scale <= t
        /\ At(Sum(u, v), t) = At(u, t) + At(v, t)
  <2> SUFFICES ASSUME NEW u \in Decimal, NEW v \in Decimal, u.scale <= t, v.scale <= t
               PROVE  /\ Sum(u, v) \in Decimal /\ Sum(u, v).scale <= t
                      /\ At(Sum(u, v), t) = At(u, t) + At(v, t)
    OBVIOUS
  <2>1. /\ Sum(u, v) \in Decimal /\ Sum(u, v).scale <= Max(u.scale, v.scale)
        /\ At(Sum(u, v), t) = At(u, t) + At(v, t)
    BY <1>2, SumExact
  <2>2. Sum(u, v).scale \in Int /\ u.scale \in Int /\ v.scale \in Int
    BY <2>1 DEF Decimal
  <2>3. Max(u.scale, v.scale) <= t /\ Max(u.scale, v.scale) \in Int
    BY <2>2 DEF Max
  <2> QED BY <1>2, <2>1, <2>2, <2>3
<1>5. \A u \in Decimal : u.scale <= t => Negate(u) \in Decimal /\ Negate(u).scale <= t /\ At(Negate(u), t) = -At(u, t)
  BY <1>2, NegateExact
<1>6. \A u, v \in Decimal : u.scale <= t /\ v.scale <= t => Compare(u, v) = Cmp(At(u, t), At(v, t))
  BY <1>2, CompareNumeric
<1>7. Zero \in Decimal /\ Zero.scale <= t /\ At(Zero, t) = 0
  <2>1. Zero \in Decimal /\ Zero.scale = 0 /\ Zero.value = 0
    BY MakeType, MakeFields DEF Zero
  <2> QED BY <1>2, <2>1, AtZero
<1>8. Compare(Sum(x, z), Sum(y, z)) = Compare(x, y)
  <2>1. Compare(Sum(x, z), Sum(y, z)) = Cmp(At(x, t) + At(z, t), At(y, t) + At(z, t))
    BY <1>2, <1>4, <1>6
  <2>2. Compare(x, y) = Cmp(At(x, t), At(y, t))
    BY <1>2, <1>6
  <2> QED BY <1>3, <2>1, <2>2 DEF Cmp
<1>9. Compare(Negate(x), Negate(y)) = Compare(y, x)
  <2>1. Compare(Negate(x), Negate(y)) = Cmp(-At(x, t), -At(y, t)) /\ Compare(y, x) = Cmp(At(y, t), At(x, t))
    BY <1>2, <1>5, <1>6
  <2> QED BY <1>3, <2>1 DEF Cmp
<1>10. Compare(Sum(x, y), Sum(y, x)) = 0
  <2>1. Compare(Sum(x, y), Sum(y, x)) = Cmp(At(x, t) + At(y, t), At(y, t) + At(x, t))
    BY <1>2, <1>4, <1>6
  <2> QED BY <1>3, <2>1 DEF Cmp
<1>11. Compare(Sum(Sum(x, y), z), Sum(x, Sum(y, z))) = 0
  <2>1. Compare(Sum(Sum(x, y), z), Sum(x, Sum(y, z)))
          = Cmp((At(x, t) + At(y, t)) + At(z, t), At(x, t) + (At(y, t) + At(z, t)))
    BY <1>2, <1>4, <1>6
  <2> QED BY <1>3, <2>1 DEF Cmp
<1>12. Compare(Sum(x, Negate(x)), Zero) = 0
  <2>1. Compare(Sum(x, Negate(x)), Zero) = Cmp(At(x, t) + (-At(x, t)), 0)
    BY <1>2, <1>4, <1>5, <1>6, <1>7
  <2> QED BY <1>3, <2>1 DEF Cmp
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12

(* multiply commutes, is associative, and distributes over sum, as numbers *)
THEOREM MultiplyRing ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW z \in Decimal
  PROVE  /\ Multiply(x, y) = Multiply(y, x)
         /\ Multiply(Multiply(x, y), z) = Multiply(x, Multiply(y, z))
         /\ Multiply(x, Make(1, 0)) = IF x.value = 0 THEN Zero ELSE x
<1>1. /\ x.value \in Int /\ y.value \in Int /\ z.value \in Int
      /\ x.scale \in Int /\ y.scale \in Int /\ z.scale \in Int
  BY DEF Decimal
<1>2. /\ x.value * y.value = y.value * x.value /\ x.scale + y.scale = y.scale + x.scale
      /\ (x.value * y.value) * z.value = x.value * (y.value * z.value)
      /\ (x.scale + y.scale) + z.scale = x.scale + (y.scale + z.scale)
      /\ x.value * 1 = x.value /\ x.scale + 0 = x.scale
  BY <1>1
<1>3. /\ x.value # 0 /\ y.value # 0 => x.value * y.value # 0
      /\ y.value # 0 /\ z.value # 0 => y.value * z.value # 0
  <2>1. \A a, b \in Int : a # 0 /\ b # 0 => a * b # 0
    OBVIOUS
  <2> QED BY <1>1, <2>1
<1>4. x = Make(x.value, x.scale)
  BY DEF Decimal, Make
<1>5. Zero.value = 0
  BY MakeFields DEF Zero
<1>6. Multiply(x, y) = Multiply(y, x)
  BY <1>2 DEF Multiply
<1>7. Multiply(Multiply(x, y), z) = Multiply(x, Multiply(y, z))
  <2>1. CASE x.value = 0 \/ y.value = 0 \/ z.value = 0
    BY <1>5, <2>1 DEF Multiply
  <2>2. CASE x.value # 0 /\ y.value # 0 /\ z.value # 0
    <3>1. Multiply(x, y) = Make(x.value * y.value, x.scale + y.scale)
      BY <2>2 DEF Multiply
    <3>2. Multiply(y, z) = Make(y.value * z.value, y.scale + z.scale)
      BY <2>2 DEF Multiply
    <3>3. Multiply(Make(x.value * y.value, x.scale + y.scale), z)
            = Make((x.value * y.value) * z.value, (x.scale + y.scale) + z.scale)
      BY <1>3, <2>2, MakeFields DEF Multiply
    <3>4. Multiply(x, Make(y.value * z.value, y.scale + z.scale))
            = Make(x.value * (y.value * z.value), x.scale + (y.scale + z.scale))
      BY <1>3, <2>2, MakeFields DEF Multiply
    <3> QED BY <1>2, <3>1, <3>2, <3>3, <3>4
  <2> QED BY <2>1, <2>2
<1>8. Multiply(x, Make(1, 0)) = IF x.value = 0 THEN Zero ELSE x
  BY <1>2, <1>4, MakeFields DEF Multiply
<1> QED BY <1>6, <1>7, <1>8

THEOREM MultiplyDistributes ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW z \in Decimal
  PROVE  Compare(Multiply(x, Sum(y, z)), Sum(Multiply(x, y), Multiply(x, z))) = 0
<1> DEFINE s == Max(x.scale, 0)
           t == Max(Max(y.scale, z.scale), 0)
<1>1. x.scale \in Int /\ y.scale \in Int /\ z.scale \in Int
  BY DEF Decimal
<1>2. /\ s \in Int /\ t \in Int /\ x.scale <= s /\ y.scale <= t /\ z.scale <= t
      /\ 0 <= s /\ 0 <= t /\ Max(y.scale, z.scale) <= t
  BY <1>1 DEF Max
<1> HIDE DEF s, t
<1>3. \A v \in Decimal : v.scale <= t =>
        /\ Multiply(x, v) \in Decimal /\ Multiply(x, v).scale <= s + t
        /\ At(Multiply(x, v), s + t) = At(x, s) * At(v, t)
  <2> SUFFICES ASSUME NEW v \in Decimal, v.scale <= t
               PROVE  /\ Multiply(x, v) \in Decimal /\ Multiply(x, v).scale <= s + t
                      /\ At(Multiply(x, v), s + t) = At(x, s) * At(v, t)
    OBVIOUS
  <2>1. v.scale \in Int
    BY DEF Decimal
  <2>2. /\ Multiply(x, v) \in Decimal
        /\ Multiply(x, v).scale = IF x.value = 0 \/ v.value = 0 THEN 0 ELSE x.scale + v.scale
        /\ x.value # 0 /\ v.value # 0 => At(Multiply(x, v), s + t) = At(x, s) * At(v, t)
        /\ x.value = 0 \/ v.value = 0 => Multiply(x, v).value = 0 /\ At(x, s) * At(v, t) = 0
    BY <1>2, MultiplyExact
  <2>3. Multiply(x, v).scale <= s + t
    BY <1>1, <1>2, <2>1, <2>2
  <2>4. x.value = 0 \/ v.value = 0 => At(Multiply(x, v), s + t) = 0
    BY <1>2, <2>2, <2>3, AtZero, s + t \in Int
  <2> QED BY <2>2, <2>3, <2>4
<1>4. /\ Sum(y, z) \in Decimal /\ Sum(y, z).scale <= t /\ At(Sum(y, z), t) = At(y, t) + At(z, t)
  <2>1. /\ Sum(y, z) \in Decimal /\ Sum(y, z).scale <= Max(y.scale, z.scale)
        /\ At(Sum(y, z), t) = At(y, t) + At(z, t)
    BY <1>2, SumExact
  <2>2. Sum(y, z).scale \in Int /\ Max(y.scale, z.scale) \in Int
    BY <1>1, <2>1, MaxType DEF Decimal
  <2> QED BY <1>2, <2>1, <2>2
<1> DEFINE p == Multiply(x, y)  q == Multiply(x, z)  l == Multiply(x, Sum(y, z))  u == s + t
<1>5. u \in Int /\ p \in Decimal /\ q \in Decimal /\ l \in Decimal /\ p.scale <= u /\ q.scale <= u /\ l.scale <= u
  BY <1>2, <1>3, <1>4
<1>6. At(l, u) = At(x, s) * (At(y, t) + At(z, t)) /\ At(p, u) = At(x, s) * At(y, t) /\ At(q, u) = At(x, s) * At(z, t)
  BY <1>2, <1>3, <1>4
<1>7. At(l, u) = At(p, u) + At(q, u)
  <2>1. At(x, s) \in Int /\ At(y, t) \in Int /\ At(z, t) \in Int
    BY <1>2, AtType
  <2>2. \A a, b, c \in Int : a * (b + c) = a * b + a * c
    OBVIOUS
  <2> HIDE DEF p, q, l, u
  <2> QED BY <1>6, <2>1, <2>2
<1> HIDE DEF p, q, l, u
<1>8. Sum(p, q) \in Decimal /\ Sum(p, q).scale <= u /\ At(Sum(p, q), u) = At(p, u) + At(q, u)
  <2>1. /\ Sum(p, q) \in Decimal /\ Sum(p, q).scale <= Max(p.scale, q.scale)
        /\ At(Sum(p, q), u) = At(p, u) + At(q, u)
    BY <1>5, SumExact
  <2>2. Sum(p, q).scale \in Int /\ p.scale \in Int /\ q.scale \in Int
    BY <1>5, <2>1 DEF Decimal
  <2> QED BY <1>5, <2>1, <2>2 DEF Max
<1>9. Compare(l, Sum(p, q)) = Cmp(At(l, u), At(Sum(p, q), u))
  BY <1>5, <1>8, CompareNumeric
<1>10. Compare(l, Sum(p, q)) = 0
  BY <1>7, <1>8, <1>9 DEF Cmp
<1> QED BY <1>10 DEF l, p, q

-----------------------------------------------------------------------------
(* Scales that are far apart: the comparison of exponents and digits agrees *)

LEMMA AbsScaled ==
  ASSUME NEW v \in Int, NEW p \in Nat
  PROVE  Abs(v) \in Nat /\ Abs(v * p) = Abs(v) * p
<1>1. CASE v < 0
  <2>1. (-v) * p = -(v * p) /\ (-v) * p >= 0
    <3>1. \A c \in Nat : c * p >= 0
      OBVIOUS
    <3> QED BY <1>1, <3>1, Arithmetic, -v \in Nat
  <2> QED BY <1>1, <2>1 DEF Abs
<1>2. CASE v >= 0
  <2>1. v * p >= 0
    BY <1>2
  <2> QED BY <1>2, <2>1 DEF Abs
<1> QED BY <1>1, <1>2

(* A number with more digits before the point is larger *)
LEMMA MoreDigits ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW dx, NEW dy, NEW t \in Int,
         IsLength(dx, x.value), IsLength(dy, y.value), x.scale <= t, y.scale <= t,
         dx - x.scale > dy - y.scale
  PROVE  Abs(At(x, t)) > Abs(At(y, t))
<1>1. /\ x.value \in Int /\ y.value \in Int /\ x.scale \in Int /\ y.scale \in Int
      /\ dx \in Nat /\ dx > 0 /\ dy \in Nat /\ dy > 0
      /\ Pow(10, dx - 1) <= Abs(x.value) /\ Abs(y.value) < Pow(10, dy)
  BY DEF Decimal, IsLength
<1> DEFINE p == Pow(10, t - x.scale)
           q == Pow(10, t - y.scale)
<1>2. t - x.scale \in Nat /\ t - y.scale \in Nat /\ dx - 1 \in Nat
  BY <1>1
<1>3. p \in Nat /\ p > 0 /\ q \in Nat /\ q > 0
  BY <1>2, Tens
<1>4. /\ Abs(At(x, t)) = Abs(x.value) * p /\ Abs(At(y, t)) = Abs(y.value) * q
      /\ Abs(x.value) \in Nat /\ Abs(y.value) \in Nat
  BY <1>1, <1>3, AbsScaled DEF At
<1>5. Pow(10, dx - 1) * p = Pow(10, (dx - 1) + (t - x.scale)) /\ Pow(10, dy) * q = Pow(10, dy + (t - y.scale))
  BY <1>1, <1>2, PowSum
<1>6. Pow(10, dy + (t - y.scale)) <= Pow(10, (dx - 1) + (t - x.scale))
  BY <1>1, <1>2, PowMonotone
<1>7. Pow(10, dx - 1) \in Nat /\ Pow(10, dy) \in Nat
  BY <1>1, <1>2, Tens
<1> HIDE DEF p, q
<1>8. \A a, b, c \in Nat : /\ a <= b => a * c <= b * c
                          /\ a < b /\ c > 0 => a * c < b * c
  <2> SUFFICES ASSUME NEW a \in Nat, NEW b \in Nat, NEW c \in Nat
               PROVE  (a <= b => a * c <= b * c) /\ (a < b /\ c > 0 => a * c < b * c)
    OBVIOUS
  <2>1. (b - a) * c = b * c - a * c /\ a * c \in Int /\ b * c \in Int
    OBVIOUS
  <2>2. a <= b => (b - a) * c >= 0
    <3>1. \A d, e \in Nat : d * e >= 0
      OBVIOUS
    <3> QED BY <3>1
  <2>3. a < b /\ c > 0 => (b - a) * c > 0
    <3>1. \A d, e \in Nat : d > 0 /\ e > 0 => d * e > 0
      OBVIOUS
    <3> QED BY <3>1
  <2> QED BY <2>1, <2>2, <2>3
<1>9. Pow(10, dx - 1) * p <= Abs(x.value) * p
  BY <1>1, <1>3, <1>4, <1>7, <1>8
<1>10. Abs(y.value) * q < Pow(10, dy) * q
  BY <1>1, <1>3, <1>4, <1>7, <1>8
<1>11. /\ Abs(x.value) * p \in Int /\ Abs(y.value) * q \in Int
       /\ Pow(10, dx - 1) * p \in Int /\ Pow(10, dy) * q \in Int
  BY <1>3, <1>4, <1>7
<1> QED BY <1>4, <1>5, <1>6, <1>9, <1>10, <1>11

LEMMA CmpAbs ==
  ASSUME NEW a \in Int, NEW b \in Int
  PROVE  /\ Abs(a) > Abs(b) => Cmp(Abs(a), Abs(b)) = 1 /\ Cmp(Abs(b), Abs(a)) = -1
  BY DEF Cmp, Abs

THEOREM CompareMagnitudeNumeric ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, NEW dx, NEW dy, NEW t \in Int,
         IsLength(dx, x.value), IsLength(dy, y.value), x.scale <= t, y.scale <= t
  PROVE  CompareMagnitude(x, y, dx, dy) = Cmp(Abs(At(x, t)), Abs(At(y, t)))
<1> DEFINE difference == (dx - dy) - x.scale + y.scale
           length == Max(dx, dy)
<1>1. /\ x.value \in Int /\ y.value \in Int /\ x.scale \in Int /\ y.scale \in Int
      /\ dx \in Nat /\ dy \in Nat
  BY DEF Decimal, IsLength
<1>2. At(x, t) \in Int /\ At(y, t) \in Int
  BY AtType
<1>3. CASE difference < 0
  <2>1. dy - y.scale > dx - x.scale
    BY <1>1, <1>3
  <2>2. Abs(At(y, t)) > Abs(At(x, t))
    BY <2>1, MoreDigits
  <2>3. CompareMagnitude(x, y, dx, dy) = -1
    BY <1>1, <1>3 DEF CompareMagnitude
  <2> QED BY <1>2, <2>2, <2>3, CmpAbs
<1>4. CASE difference > 0
  <2>1. dx - x.scale > dy - y.scale
    BY <1>1, <1>4
  <2>2. Abs(At(x, t)) > Abs(At(y, t))
    BY <2>1, MoreDigits
  <2>3. CompareMagnitude(x, y, dx, dy) = 1
    BY <1>1, <1>4 DEF CompareMagnitude
  <2> QED BY <1>2, <2>2, <2>3, CmpAbs
<1>5. CASE difference = 0
  <2> DEFINE a == Abs(x.value) * Pow(10, length - dx)
             b == Abs(y.value) * Pow(10, length - dy)
  <2>1. CompareMagnitude(x, y, dx, dy) = Cmp(a, b)
    BY <1>5 DEF CompareMagnitude
  <2>2. /\ length \in Nat /\ length - dx \in Nat /\ length - dy \in Nat
        /\ t - x.scale \in Nat /\ t - y.scale \in Nat
    BY <1>1 DEF Max
  <2> DEFINE e == (t - x.scale) - (length - dx)
             A == Abs(At(x, t))
             B == Abs(At(y, t))
  <2>3. e \in Int /\ t - y.scale = (length - dy) + e /\ t - x.scale = (length - dx) + e
    BY <1>1, <1>5, <2>2
  <2>4. /\ A = Abs(x.value) * Pow(10, t - x.scale) /\ B = Abs(y.value) * Pow(10, t - y.scale)
        /\ Abs(x.value) \in Nat /\ Abs(y.value) \in Nat
    BY <1>1, <2>2, Tens, AbsScaled DEF At
  <2>5. /\ Pow(10, length - dx) \in Nat /\ Pow(10, length - dy) \in Nat
        /\ Pow(10, t - x.scale) \in Nat /\ Pow(10, t - y.scale) \in Nat
    BY <2>2, Tens
  <2> HIDE DEF length, e
  <2>6. CASE e >= 0
    <3>1. e \in Nat /\ Pow(10, e) \in Nat /\ Pow(10, e) > 0
      BY <2>3, <2>6, Tens
    <3>2. /\ Pow(10, t - x.scale) = Pow(10, length - dx) * Pow(10, e)
          /\ Pow(10, t - y.scale) = Pow(10, length - dy) * Pow(10, e)
      BY <2>2, <2>3, <3>1, PowSum
    <3>3. A = a * Pow(10, e) /\ B = b * Pow(10, e) /\ a \in Int /\ b \in Int
      BY <2>4, <2>5, <3>1, <3>2, Arithmetic
    <3> HIDE DEF A, B, a, b
    <3>4. Cmp(A, B) = Cmp(a, b)
      BY <3>1, <3>3, CmpScaled
    <3> QED BY <2>1, <3>4 DEF A, B
  <2>7. CASE e < 0
    <3>1. -e \in Nat /\ Pow(10, -e) \in Nat /\ Pow(10, -e) > 0
      BY <2>3, <2>7, Tens
    <3>2. length - dx = (t - x.scale) + (-e) /\ length - dy = (t - y.scale) + (-e)
      BY <1>1, <2>2, <2>3
    <3>3. /\ Pow(10, length - dx) = Pow(10, t - x.scale) * Pow(10, -e)
          /\ Pow(10, length - dy) = Pow(10, t - y.scale) * Pow(10, -e)
      BY <2>2, <3>1, <3>2, PowSum
    <3>4. a = A * Pow(10, -e) /\ b = B * Pow(10, -e) /\ A \in Int /\ B \in Int
      BY <2>4, <2>5, <3>1, <3>3, Arithmetic
    <3> HIDE DEF A, B, a, b
    <3>5. Cmp(a, b) = Cmp(A, B)
      BY <3>1, <3>4, CmpScaled
    <3> QED BY <2>1, <3>5 DEF A, B
  <2> QED BY <2>3, <2>6, <2>7
<1>6. difference \in Int
  BY <1>1
<1> QED BY <1>3, <1>4, <1>5, <1>6

-----------------------------------------------------------------------------
(* normalize keeps the number, and equal numbers have one normal form.  The *)
(* hash is the one of the normal form, so equal decimals have equal hashes. *)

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

LEMMA PowerAbove ==
  \A i \in Nat : i < Pow(10, i)
<1> DEFINE P(i) == i < Pow(10, i)
<1>1. P(0)
  BY Tens
<1>2. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
  BY <1>2, Tens
<1> HIDE DEF P
<1>3. \A i \in Nat : P(i)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

LEMMA ZerosExist ==
  ASSUME NEW v \in Int, v # 0
  PROVE  /\ Zeros(v) \in Nat
         /\ v % Pow(10, Zeros(v)) = 0
         /\ v % Pow(10, Zeros(v) + 1) # 0
<1> DEFINE Q(z) == v % Pow(10, z + 1) # 0
           a == Abs(v)
<1>1. a \in Nat /\ a > 0
  BY DEF Abs
<1>2. Q(a)
  <2>1. Pow(10, a + 1) \in Nat /\ Pow(10, a + 1) > a /\ Pow(10, a + 1) > 0
    BY <1>1, PowerAbove, Tens
  <2>2. ASSUME NEW w \in Int, v = w * Pow(10, a + 1) PROVE FALSE
    <3> DEFINE p == Pow(10, a + 1)
    <3>1. p \in Nat /\ p > a /\ v = w * p
      BY <2>1, <2>2
    <3> HIDE DEF p
    <3>2. Abs(v) = Abs(w) * p /\ Abs(w) \in Nat
      BY <3>1, AbsScaled
    <3>3. Abs(w) # 0
      BY <1>1, <3>1, <3>2
    <3>4. Abs(w) * p >= p
      <4>1. \A c \in Nat : c # 0 => c * p >= p
        <5> SUFFICES ASSUME NEW c \in Nat, c # 0 PROVE c * p >= p
          OBVIOUS
        <5>1. (c - 1) * p = c * p - p /\ c - 1 \in Nat
          BY <3>1
        <5>2. \A d \in Nat : d * p >= 0
          BY <3>1
        <5>3. (c - 1) * p >= 0 /\ c * p \in Int
          BY <3>1, <5>1, <5>2
        <5> QED BY <3>1, <5>1, <5>3
      <4> QED BY <3>2, <3>3, <4>1
    <3> QED BY <1>1, <3>1, <3>2, <3>4
  <2> QED BY <2>1, <2>2, DividesMod
<1> HIDE DEF Q
<1>3. PICK z \in Nat : Q(z) /\ \A k \in 0..(z - 1) : ~Q(k)
  BY <1>1, <1>2, SmallestNatural, Isa
<1>4. z <= a
  BY <1>1, <1>2, <1>3
<1>5. v % Pow(10, z) = 0
  <2>1. CASE z = 0
    <3>1. v % 1 = 0
      OBVIOUS
    <3> QED BY <2>1, <3>1, Tens
  <2>2. CASE z # 0
    <3>1. z - 1 \in 0..(z - 1) /\ (z - 1) + 1 = z
      BY <2>2
    <3>2. ~Q(z - 1)
      BY <1>3, <3>1
    <3> QED BY <3>1, <3>2 DEF Q
  <2> QED BY <2>1, <2>2
<1>6. \E u \in 0..Abs(v) : v % Pow(10, u) = 0 /\ v % Pow(10, u + 1) # 0
  <2>1. z \in 0..Abs(v)
    BY <1>1, <1>4
  <2> QED BY <1>3, <1>5, <2>1 DEF Q
<1>7. Zeros(v) \in 0..Abs(v) /\ v % Pow(10, Zeros(v)) = 0 /\ v % Pow(10, Zeros(v) + 1) # 0
  <2> HIDE DEF a
  <2> QED BY <1>6 DEF Zeros
<1> QED BY <1>1, <1>7

IsNormal(x) == x = Zero \/ (x.value # 0 /\ x.value % 10 # 0)

THEOREM NormalizeKeeps ==
  ASSUME NEW x \in Decimal
  PROVE  /\ Normalize(x) \in Decimal /\ IsNormal(Normalize(x))
         /\ Compare(Normalize(x), x) = 0
<1>1. x.value \in Int /\ x.scale \in Int
  BY DEF Decimal
<1>2. CASE x.value = 0
  <2>1. Normalize(x) = Zero /\ Zero \in Decimal /\ Zero.value = 0 /\ Zero.scale = 0
    BY <1>2, MakeType, MakeFields DEF Normalize, Zero
  <2> DEFINE t == Max(x.scale, 0)
  <2>2. t \in Int /\ x.scale <= t /\ 0 <= t
    BY <1>1 DEF Max
  <2> HIDE DEF t
  <2>3. At(x, t) = 0 /\ At(Zero, t) = 0
    BY <1>2, <2>1, <2>2, AtZero
  <2>4. Compare(Zero, x) = Cmp(At(Zero, t), At(x, t))
    BY <2>1, <2>2, CompareNumeric
  <2> QED BY <2>1, <2>3, <2>4 DEF IsNormal, Cmp
<1>3. CASE x.value # 0
  <2> DEFINE z == Zeros(x.value)
             p == Pow(10, z)
             w == x.value \div p
  <2>1. z \in Nat /\ x.value % p = 0 /\ x.value % Pow(10, z + 1) # 0
    BY <1>1, <1>3, ZerosExist
  <2>2. p \in Nat /\ p > 0 /\ Pow(10, z + 1) = p * 10
    BY <2>1, Tens
  <2>3. w \in Int /\ x.value = w * p
    <3>1. x.value = (x.value \div p) * p + (x.value % p) /\ x.value \div p \in Int
      BY <1>1, <2>2
    <3>2. (x.value \div p) * p \in Int
      BY <2>2, <3>1
    <3> QED BY <2>1, <3>1, <3>2
  <2>4. Normalize(x) = Make(w, x.scale - z)
    BY <1>3 DEF Normalize
  <2> HIDE DEF z, p, w
  <2>5. w # 0
    BY <1>3, <2>2, <2>3
  <2>6. w % 10 # 0
    <3>1. ASSUME w % 10 = 0 PROVE FALSE
      <4>1. PICK u \in Int : w = u * 10
        BY <2>3, <3>1, DividesMod
      <4>2. x.value = u * (p * 10)
        <5>1. (u * 10) * p = u * (p * 10)
          BY <2>2
        <5> QED BY <2>3, <4>1, <5>1
      <4>3. x.value % (p * 10) = 0
        BY <1>1, <2>2, <4>2, DividesMod, p * 10 \in Nat, p * 10 > 0
      <4> QED BY <2>1, <2>2, <4>3
    <3> QED BY <3>1
  <2> DEFINE n == Make(w, x.scale - z)
  <2>7. n \in Decimal /\ n.value = w /\ n.scale = x.scale - z /\ n.scale <= x.scale
    BY <1>1, <2>1, <2>3, MakeType, MakeFields
  <2>8. At(n, x.scale) = x.value /\ At(x, x.scale) = x.value
    <3>1. x.scale - (x.scale - z) = z
      BY <1>1, <2>1
    <3> QED BY <2>3, <2>7, <3>1, AtOwnScale DEF At, p
  <2>9. Compare(n, x) = Cmp(x.value, x.value)
    <3> HIDE DEF n
    <3>1. Compare(n, x) = Cmp(At(n, x.scale), At(x, x.scale))
      BY <1>1, <2>7, CompareNumeric
    <3> QED BY <2>8, <3>1
  <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>9 DEF IsNormal, Cmp
<1> QED BY <1>2, <1>3

LEMMA NormalFormsOfDifferentScales ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, x.scale < y.scale,
         At(x, y.scale) = y.value
  PROVE  y.value % 10 = 0
<1>1. x.value \in Int /\ x.scale \in Int /\ y.value \in Int /\ y.scale \in Int
  BY DEF Decimal
<1> DEFINE e == (y.scale - x.scale) - 1
<1>2. e \in Nat /\ y.scale - x.scale = e + 1
  BY <1>1
<1> HIDE DEF e
<1>3. Pow(10, y.scale - x.scale) = Pow(10, e) * 10 /\ Pow(10, e) \in Int
  BY <1>2, Tens
<1>4. y.value = (x.value * Pow(10, e)) * 10
  BY <1>1, <1>3, Arithmetic DEF At
<1>5. x.value * Pow(10, e) \in Int
  BY <1>1, <1>3
<1> QED BY <1>1, <1>4, <1>5, DividesMod

THEOREM NormalFormIsUnique ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, Compare(x, y) = 0
  PROVE  Normalize(x) = Normalize(y)
<1> DEFINE a == Normalize(x)  b == Normalize(y)
<1>1. a \in Decimal /\ b \in Decimal /\ IsNormal(a) /\ IsNormal(b)
  BY NormalizeKeeps
<1>2. Compare(a, b) = 0
  <2>1. Compare(a, x) = 0 /\ Compare(b, y) = 0
    BY NormalizeKeeps
  <2> HIDE DEF a, b
  <2>2. Compare(a, y) = 0
    BY <1>1, <2>1, CompareIsTotalOrder
  <2>3. Compare(y, b) = 0
    <3>1. Compare(y, b) = -Compare(b, y)
      BY <1>1, CompareIsTotalOrder
    <3> QED BY <2>1, <3>1
  <2> QED BY <1>1, <2>2, <2>3, CompareIsTotalOrder
<1> HIDE DEF a, b
<1>3. \A u, v \in Decimal : Compare(u, v) = 0 => \A t \in Int : u.scale <= t /\ v.scale <= t => At(u, t) = At(v, t)
  <2> SUFFICES ASSUME NEW u \in Decimal, NEW v \in Decimal, Compare(u, v) = 0,
                      NEW t \in Int, u.scale <= t, v.scale <= t
               PROVE  At(u, t) = At(v, t)
    OBVIOUS
  <2>1. Cmp(At(u, t), At(v, t)) = 0
    BY CompareNumeric
  <2>2. At(u, t) \in Int /\ At(v, t) \in Int
    BY AtType
  <2> QED BY <2>1, <2>2 DEF Cmp
<1>4. a.scale \in Int /\ b.scale \in Int /\ a.value \in Int /\ b.value \in Int
  BY <1>1 DEF Decimal
<1>5. a.value = 0 <=> b.value = 0
  <2>1. Sign(a) = Cmp(At(a, Max(a.scale, b.scale)), 0) /\ Sign(b) = Cmp(At(b, Max(a.scale, b.scale)), 0)
    BY <1>1, <1>4, MaxType, SignOfNumber
  <2>2. At(a, Max(a.scale, b.scale)) = At(b, Max(a.scale, b.scale))
    BY <1>1, <1>2, <1>3, <1>4, MaxType
  <2> QED BY <1>4, <2>1, <2>2 DEF Sign, Cmp
<1>6. Zero.value = 0
  BY MakeFields DEF Zero
<1>7. CASE a.value = 0
  BY <1>1, <1>5, <1>6, <1>7 DEF IsNormal, a, b
<1>8. CASE a.value # 0
  <2>1. a.value % 10 # 0 /\ b.value % 10 # 0
    BY <1>1, <1>5, <1>6, <1>8 DEF IsNormal
  <2>2. ~(a.scale < b.scale)
    <3>1. ASSUME a.scale < b.scale PROVE FALSE
      <4>1. At(a, b.scale) = b.value
        BY <1>1, <1>2, <1>3, <1>4, <3>1, AtOwnScale
      <4> QED BY <1>1, <2>1, <3>1, <4>1, NormalFormsOfDifferentScales
    <3> QED BY <3>1
  <2>3. ~(b.scale < a.scale)
    <3>1. ASSUME b.scale < a.scale PROVE FALSE
      <4>1. At(b, a.scale) = a.value
        BY <1>1, <1>2, <1>3, <1>4, <3>1, AtOwnScale
      <4> QED BY <1>1, <2>1, <3>1, <4>1, NormalFormsOfDifferentScales
    <3> QED BY <3>1
  <2>4. a.scale = b.scale
    BY <1>4, <2>2, <2>3
  <2>5. a.value = b.value
    BY <1>1, <1>2, <1>3, <1>4, <2>4, AtOwnScale
  <2>6. a = b
    <3>1. a = [value |-> a.value, scale |-> a.scale] /\ b = [value |-> b.value, scale |-> b.scale]
      BY <1>1 DEF Decimal
    <3> QED BY <2>4, <2>5, <3>1
  <2> QED BY <2>6 DEF a, b
<1> QED BY <1>7, <1>8

-----------------------------------------------------------------------------
(* remainder: x = q y + r, with |r| < |y| and the sign of x *)

LEMMA TruncatedDivision ==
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
<1>2. q \in Nat /\ r \in 0..(e - 1) /\ m = q * e + r
  BY <1>1
<1> HIDE DEF q, r
<1>3. Quot(n, d) = IF (n < 0) = (d < 0) THEN q ELSE -q
  BY DEF Quot, q
<1> DEFINE p == q * e
<1>4. p \in Int /\ m = p + r /\ q \in Int /\ e \in Int
  BY <1>1, <1>2
<1>5. (-q) * e = -p /\ q * (-e) = -p /\ (-q) * (-e) = p
  BY <1>4
<1>6. /\ d = IF d < 0 THEN -e ELSE e
      /\ n = IF n < 0 THEN -m ELSE m
  BY DEF Abs
<1>7. Quot(n, d) * d = IF n < 0 THEN -p ELSE p
  <2> HIDE DEF e, m
  <2>1. CASE d < 0
    <3>1. d = -e
      BY <1>6, <2>1
    <3>2. Quot(n, d) = IF n < 0 THEN q ELSE -q
      BY <1>3, <2>1
    <3> QED BY <1>5, <3>1, <3>2
  <2>2. CASE ~(d < 0)
    <3>1. d = e
      BY <1>6, <2>2
    <3>2. Quot(n, d) = IF n < 0 THEN -q ELSE q
      BY <1>3, <2>2
    <3> QED BY <1>5, <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1> HIDE DEF p
<1>8. Rem(n, d) = IF n < 0 THEN -r ELSE r
  BY <1>2, <1>4, <1>6, <1>7 DEF Rem
<1>9. Quot(n, d) \in Int /\ n = Quot(n, d) * d + Rem(n, d)
  <2>1. Quot(n, d) \in Int
    BY <1>3, <1>4
  <2>2. Quot(n, d) * d \in Int
    BY <2>1
  <2> QED BY <2>1, <2>2 DEF Rem
<1> QED BY <1>1, <1>2, <1>8, <1>9 DEF Abs

THEOREM RemainderExact ==
  ASSUME NEW x \in Decimal, NEW y \in Decimal, y.value # 0
  PROVE  LET m == Max(x.scale, y.scale)
             r == Remainder(x, y)
         IN  /\ r \in Decimal /\ r.scale = m
             /\ \E q \in Int : At(x, m) = q * At(y, m) + r.value
             /\ Abs(r.value) < Abs(At(y, m))
             /\ r.value = 0 \/ (r.value < 0 <=> x.value < 0)
<1> DEFINE m == Max(x.scale, y.scale)
<1>1. /\ x.scale \in Int /\ y.scale \in Int /\ x.value \in Int /\ y.value \in Int
      /\ m \in Int /\ x.scale <= m /\ y.scale <= m
  BY MaxType DEF Decimal
<1>2. Scale(x, m).value = At(x, m) /\ Scale(y, m).value = At(y, m)
  BY <1>1, ScaleUp
<1>3. Remainder(x, y) = Make(Rem(At(x, m), At(y, m)), m)
  BY <1>2 DEF Remainder
<1> HIDE DEF m
<1>4. At(x, m) \in Int /\ At(y, m) \in Int
  BY <1>1, AtType
<1>5. At(y, m) # 0 /\ (At(x, m) < 0 <=> x.value < 0)
  BY <1>1, <1>4, SignOfNumber DEF Sign, Cmp
<1>6. /\ Quot(At(x, m), At(y, m)) \in Int /\ Rem(At(x, m), At(y, m)) \in Int
      /\ At(x, m) = Quot(At(x, m), At(y, m)) * At(y, m) + Rem(At(x, m), At(y, m))
      /\ Abs(Rem(At(x, m), At(y, m))) < Abs(At(y, m))
      /\ Rem(At(x, m), At(y, m)) = 0 \/ (Rem(At(x, m), At(y, m)) < 0 <=> At(x, m) < 0)
  BY <1>4, <1>5, TruncatedDivision
<1>7. Remainder(x, y) \in Decimal /\ Remainder(x, y).scale = m /\ Remainder(x, y).value = Rem(At(x, m), At(y, m))
  BY <1>1, <1>3, <1>6, MakeType, MakeFields
<1> QED BY <1>5, <1>6, <1>7 DEF m

-----------------------------------------------------------------------------

THEOREM Safe == Spec => [](SumIsExact /\ SubtractIsExact /\ CompareIsNumeric)
<1> DEFINE Made == call \in Calls /\ answer = Answer(call)
           Inv == call = NoCall \/ Made
<1>1. \A v \in Operands : v \in Decimal
  BY MagnitudesNat DEF Operands, Values, Scales, Decimal
<1>2. ASSUME Made, call.op \in {"sum", "subtract", "compare"}
      PROVE  SumIsExact /\ SubtractIsExact /\ CompareIsNumeric
  <2>1. call.self \in Decimal /\ call.that \in Decimal
    BY <1>1, <1>2 DEF Calls
  <2>2. Common \in Int /\ call.self.scale <= Common /\ call.that.scale <= Common
    BY <2>1, MaxType DEF Common, Decimal
  <2>3. CASE call.op = "sum"
    <3>1. answer = [decimal |-> Sum(call.self, call.that)]
      BY <1>2, <2>3 DEF Answer
    <3>2. At(Sum(call.self, call.that), Common) = At(call.self, Common) + At(call.that, Common)
      BY <2>1, <2>2, SumExact
    <3> QED BY <2>3, <3>1, <3>2 DEF SumIsExact, SubtractIsExact, CompareIsNumeric, Called
  <2>4. CASE call.op = "subtract"
    <3>1. answer = [decimal |-> Subtract(call.self, call.that)]
      BY <1>2, <2>4 DEF Answer
    <3>2. At(Subtract(call.self, call.that), Common) = At(call.self, Common) - At(call.that, Common)
      BY <2>1, <2>2, SubtractExact
    <3> QED BY <2>4, <3>1, <3>2 DEF SumIsExact, SubtractIsExact, CompareIsNumeric, Called
  <2>5. CASE call.op = "compare"
    <3>1. answer = [order |-> Compare(call.self, call.that)]
      BY <1>2, <2>5 DEF Answer
    <3>2. Compare(call.self, call.that) = Cmp(At(call.self, Common), At(call.that, Common))
      BY <2>1, <2>2, CompareNumeric
    <3> QED BY <2>5, <3>1, <3>2 DEF SumIsExact, SubtractIsExact, CompareIsNumeric, Called
  <2> QED BY <1>2, <2>3, <2>4, <2>5
<1>3. Inv => SumIsExact /\ SubtractIsExact /\ CompareIsNumeric
  BY <1>2 DEF NoCall, SumIsExact, SubtractIsExact, CompareIsNumeric, Called
<1>4. Init => Inv
  BY DEF Init
<1>5. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Next
<1> QED BY <1>3, <1>4, <1>5, PTL DEF Spec
=============================================================================
