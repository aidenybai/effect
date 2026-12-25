---------------------------- MODULE SizesProofs ----------------------------
EXTENDS Sizes, PowersProofs, DivisionProofs

LEMMA RoundedIsNearest ==
  ASSUME NEW v \in Nat, NEW f \in Nat, f > 0, NEW s \in Nat
  PROVE  Rounded(v, f, s) \in Nat /\ Nearest(v, f, s, Rounded(v, f, s))
<1> DEFINE n == v * s  r == Rounded(v, f, s)  z == r * f
<1>1. n \in Nat
  BY \A x, y \in Nat : x * y \in Nat
<1>2. r = (n * 2 + f) \div (f * 2) /\ f * 2 \in Nat /\ f * 2 > 0 /\ n * 2 + f \in Nat
  BY <1>1 DEF Rounded
<1> HIDE DEF n, r
<1>3. r \in Int /\ r >= 0 /\ n * 2 + f = r * (f * 2) + ((n * 2 + f) % (f * 2)) /\ (n * 2 + f) % (f * 2) \in 0..(f * 2 - 1)
  BY <1>1, <1>2, DivMod
<1>4. r * (f * 2) = 2 * z /\ z \in Int
  BY <1>3
<1> DEFINE t == (n * 2 + f) % (f * 2)
<1>5. t \in Int /\ 0 <= t /\ t < 2 * f /\ n * 2 + f = 2 * z + t
  BY <1>3, <1>4
<1> HIDE DEF t, z
<1>6. 2 * (z - n) <= f /\ 2 * (n - z) < f
  BY <1>1, <1>4, <1>5
<1> QED BY <1>3, <1>6 DEF Nearest, n, r, z

(* The number that is nearest, from both sides *)
LEMMA NumberBounds ==
  ASSUME NEW v \in Nat, NEW f \in Nat, f > 0, NEW s \in Nat, NEW k \in Nat
  PROVE  /\ k * f <= v * s => k <= Rounded(v, f, s)
         /\ 2 * (k * f) <= 2 * (v * s) + f => k <= Rounded(v, f, s)
         /\ 2 * (v * s) + f < 2 * (k * f + f) => Rounded(v, f, s) <= k
<1> DEFINE r == Rounded(v, f, s)  n == v * s  z == r * f  w == k * f
<1>1. r \in Nat /\ 2 * (z - n) <= f /\ 2 * (n - z) < f
  BY RoundedIsNearest DEF Nearest
<1>2. n \in Nat /\ z \in Nat /\ w \in Nat
  BY <1>1, \A x, y \in Nat : x * y \in Nat
<1> HIDE DEF r
<1>3. (k >= r + 1 => w >= z + f) /\ (r >= k + 1 => z >= w + f)
  <2>1. \A a, b \in Nat : a >= b + 1 => a * f >= b * f + f
    <3> SUFFICES ASSUME NEW a \in Nat, NEW b \in Nat, a >= b + 1 PROVE a * f >= b * f + f
      OBVIOUS
    <3>1. (a - b - 1) * f \in Nat
      BY a - b - 1 \in Nat, \A x, y \in Nat : x * y \in Nat
    <3>2. (a - b - 1) * f = a * f - b * f - f /\ a * f \in Int /\ b * f \in Int
      OBVIOUS
    <3> QED BY <3>1, <3>2
  <2> QED BY <1>1, <2>1
<1> HIDE DEF n, z, w
<1>4. (w <= n => k <= r) /\ (2 * w <= 2 * n + f => k <= r) /\ (2 * n + f < 2 * (w + f) => r <= k)
  <2>1. f \in Int /\ n \in Int /\ z \in Int /\ w \in Int /\ r \in Int /\ k \in Int
    BY <1>1, <1>2
  <2>2. ASSUME k >= r + 1 PROVE ~(w <= n) /\ ~(2 * w <= 2 * n + f)
    <3>1. w >= z + f
      BY <1>3, <2>2
    <3> QED BY <1>1, <2>1, <3>1
  <2>3. ASSUME r >= k + 1 PROVE ~(2 * n + f < 2 * (w + f))
    <3>1. z >= w + f
      BY <1>3, <2>3
    <3> QED BY <1>1, <2>1, <3>1
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>4 DEF n, w, r

LEMMA PowPositive == \A b \in Nat, e \in Nat : b > 0 => Pow(b, e) \in Nat /\ Pow(b, e) > 0
  BY PowType

(* Every size has a unit *)
LEMMA UnitExists ==
  ASSUME NEW base \in Nat, base > 0, NEW v \in Nat, v > 0, NEW top \in Nat
  PROVE  \E i \in 0..top : Pow(base, i) <= v /\ (i = top \/ v < Pow(base, i + 1))
<1> DEFINE P(t) == \E i \in 0..t : Pow(base, i) <= v /\ (i = t \/ v < Pow(base, i + 1))
<1>1. P(0)
  BY PowStep, 0 \in 0..0
<1>2. ASSUME NEW t \in Nat, P(t) PROVE P(t + 1)
  <2>1. PICK i \in 0..t : Pow(base, i) <= v /\ (i = t \/ v < Pow(base, i + 1))
    BY <1>2
  <2>2. CASE v < Pow(base, i + 1)
    BY <2>1, <2>2, i \in 0..(t + 1)
  <2>3. CASE ~(v < Pow(base, i + 1))
    <3>1. i = t /\ t + 1 \in 0..(t + 1) /\ Pow(base, t + 1) \in Nat
      BY <2>1, <2>3, PowPositive, t + 1 \in Nat
    <3>2. Pow(base, t + 1) <= v
      BY <2>3, <3>1
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3
<1> HIDE DEF P
<1>3. \A t \in Nat : P(t)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

THEOREM FormatIsRight ==
  ASSUME NEW v \in Nat, v > 0, NEW base \in Nat, base > 1, NEW top \in Nat, NEW s \in Nat, s > 0
  PROVE  Formats(v, base, top, s, Format(v, base, top, s))
<1> DEFINE i == UnitOf(v, base, top)  F == Pow(base, i)  G == Pow(base, i + 1)
           r == Rounded(v, F, s)  q == Rounded(v, G, s)  n == v * s
<1>1. i \in 0..top /\ F <= v /\ (i = top \/ v < G)
  BY UnitExists DEF UnitOf
<1> HIDE DEF i
<1>2. F \in Nat /\ F > 0 /\ G \in Nat /\ G > 0 /\ G = F * base
  <2>1. i \in Nat /\ i + 1 \in Nat /\ base > 0
    BY <1>1
  <2>2. Pow(base, i + 1) = Pow(base, i) * base
    BY <2>1, PowStep
  <2> QED BY <2>1, <2>2, PowPositive
<1> HIDE DEF F, G
<1>3. n \in Nat /\ s * F <= n /\ (i < top => n + s <= s * G)
  <2>1. \A x, y \in Nat : x * y \in Nat
    OBVIOUS
  <2>2. (v - F) * s \in Nat /\ (v - F) * s = n - s * F /\ s * F \in Nat /\ n \in Nat
    BY <1>1, <1>2, <2>1, v - F \in Nat
  <2>3. ASSUME i < top PROVE n + s <= s * G
    <3>1. G - v - 1 \in Nat
      BY <1>1, <1>2, <2>3
    <3>2. (G - v - 1) * s \in Nat /\ (G - v - 1) * s = s * G - n - s /\ s * G \in Nat
      BY <1>2, <2>1, <3>1
    <3> QED BY <2>2, <3>2
  <2> HIDE DEF n
  <2> QED BY <2>2, <2>3
<1>4. r \in Nat /\ Nearest(v, F, s, r) /\ q \in Nat /\ Nearest(v, G, s, q)
  BY <1>2, RoundedIsNearest
<1>5. s <= r
  BY <1>2, <1>3, NumberBounds
<1>6. Format(v, base, top, s) = IF i < top /\ r >= base * s THEN [unit |-> i + 1, number |-> q] ELSE [unit |-> i, number |-> r]
  BY DEF Format, i, F, G
<1>7. CASE ~(i < top /\ r >= base * s)
  <2>1. base * s \in Nat
    BY \A x, y \in Nat : x * y \in Nat
  <2>2. Format(v, base, top, s) = [unit |-> i, number |-> r]
    BY <1>6, <1>7
  <2>3. i < top => r < base * s
    BY <1>4, <1>7, <2>1
  <2> HIDE DEF r
  <2> QED BY <1>1, <1>4, <1>5, <2>2, <2>3 DEF Formats, F
<1>8. CASE i < top /\ r >= base * s
  <2>1. base * s \in Nat /\ s * G \in Nat /\ (base * s) * F = s * G
    BY <1>2, \A x, y \in Nat : x * y \in Nat
  <2>2. 2 * (s * G) <= 2 * n + F
    <3> DEFINE z == r * F  m == s * G
    <3>1. 2 * (z - n) <= F /\ z \in Nat /\ m \in Nat
      BY <1>2, <1>4, <2>1, \A x, y \in Nat : x * y \in Nat DEF Nearest
    <3>2. m <= z
      <4>1. (r - base * s) * F \in Nat
        BY <1>2, <1>4, <1>8, <2>1, r - base * s \in Nat, \A x, y \in Nat : x * y \in Nat
      <4>2. (r - base * s) * F = r * F - (base * s) * F /\ r * F \in Int /\ (base * s) * F \in Int
        BY <1>2, <1>4, <2>1
      <4> QED BY <2>1, <4>1, <4>2
    <3> HIDE DEF z, m, n
    <3>3. 2 * m <= 2 * n + F
      BY <1>2, <1>3, <3>1, <3>2
    <3> QED BY <3>3 DEF m
  <2>3. F <= G
    <3>1. F * (base - 1) \in Nat /\ F * (base - 1) = G - F
      BY <1>2, base - 1 \in Nat, \A x, y \in Nat : x * y \in Nat
    <3> QED BY <1>2, <3>1
  <2>4. s <= q /\ q <= s
    <3> HIDE DEF n
    <3>1. 2 * (s * G) <= 2 * n + G /\ 2 * n + G < 2 * (s * G + G)
      BY <1>2, <1>3, <1>8, <2>1, <2>2, <2>3
    <3> QED BY <1>2, <3>1, NumberBounds DEF n
  <2>5. q < base * s
    <3>1. (base - 1) * s > 0 /\ (base - 1) * s = base * s - s
      BY base - 1 \in Nat, \A x, y \in Nat : x > 0 /\ y > 0 => x * y > 0
    <3> QED BY <1>4, <2>1, <2>4, <3>1
  <2>6. Format(v, base, top, s) = [unit |-> i + 1, number |-> q] /\ i + 1 \in 0..top
    BY <1>1, <1>6, <1>8
  <2> HIDE DEF q
  <2> QED BY <1>4, <2>4, <2>5, <2>6 DEF Formats, G
<1> QED BY <1>7, <1>8

THEOREM ScaleIsRight ==
  ASSUME NEW n \in Nat, NEW k \in Nat, NEW f \in Nat
  PROVE  Scales(n, k, f, Scale(n, k, f))
<1> DEFINE m == n * f  d == Pow(10, k)
<1>1. m \in Nat /\ d \in Nat /\ d > 0
  BY PowPositive, \A x, y \in Nat : x * y \in Nat
<1>2. Scale(n, k, f) = IF m % d = 0 THEN [size |-> m \div d] ELSE [none |-> TRUE]
  BY DEF Scale
<1> HIDE DEF m, d
<1>3. m = (m \div d) * d + (m % d) /\ m \div d \in Nat /\ m % d \in 0..(d - 1)
  BY <1>1, DivMod
<1>4. CASE m % d = 0
  <2>1. (m \div d) * d = m
    BY <1>1, <1>3, <1>4
  <2> QED BY <1>2, <1>3, <1>4, <2>1 DEF Scales, m, d
<1>5. CASE m % d # 0
  <2>1. ASSUME NEW x \in Nat, x * d = m PROVE FALSE
    <3>1. x * d + 0 = (m \div d) * d + (m % d) /\ 0 \in 0..(d - 1)
      BY <1>1, <1>3, <2>1
    <3> QED BY <1>1, <1>3, <1>5, <3>1, DivModUnique
  <2> QED BY <1>2, <1>5, <2>1 DEF Scales, m, d
<1> QED BY <1>4, <1>5

-----------------------------------------------------------------------------
Made == call \in Calls /\ answer = Answer(call)
Inv == call = NoCall \/ Made

THEOREM Safe == Spec => [](FormatIsNearest /\ ScaleIsExact)
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Inv, Made, Next, Answer
<1>3. ASSUME Made, call.op = "format" PROVE FormatIsNearest
  <2>1. call.size \in Nat /\ call.size > 0 /\ call.base \in Nat /\ call.base > 1 /\ call.precision \in Nat
    BY <1>3, ConstantsNat DEF Made, Calls, Bases
  <2>2. answer = Format(call.size, call.base, LastUnit, Pow(10, call.precision))
    BY <1>3 DEF Made, Answer
  <2> QED BY <2>1, <2>2, FormatIsRight, PowPositive, ConstantsNat DEF FormatIsNearest
<1>4. ASSUME Made, call.op = "scale" PROVE ScaleIsExact
  <2>1. call.digits \in Nat /\ call.places \in Nat /\ call.base \in Nat /\ call.base > 0 /\ call.unit \in Nat
    BY <1>4, ConstantsNat DEF Made, Calls, Bases
  <2>2. answer = Scale(call.digits, call.places, Pow(call.base, call.unit)) /\ Pow(call.base, call.unit) \in Nat
    BY <1>4, <2>1, PowPositive DEF Made, Answer
  <2>3. Scales(call.digits, call.places, Pow(call.base, call.unit), answer)
    BY <2>1, <2>2, ScaleIsRight
  <2> QED BY <2>3 DEF ScaleIsExact, Scales
<1>5. Inv => FormatIsNearest /\ ScaleIsExact
  <2>1. call = NoCall => call.op = "none"
    BY DEF NoCall
  <2> QED BY <2>1, <1>3, <1>4 DEF Inv, FormatIsNearest, ScaleIsExact
<1> QED BY <1>1, <1>2, <1>5, PTL DEF Spec
=============================================================================
