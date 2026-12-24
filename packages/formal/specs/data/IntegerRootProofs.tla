------------------------- MODULE IntegerRootProofs -------------------------
EXTENDS IntegerRoot, PowersProofs

(* The inequality of the arithmetic and the geometric mean, for the numbers *)
(* x (d - 1 times) and r^d / x^(d - 1), multiplied by x^(d - 1)             *)
Mean(d, u, r) == d * (r * Pow(u, d - 1)) <= (d - 1) * (Pow(u, d - 1) * u) + Pow(r, d)

LEMMA MeanStep ==
  ASSUME NEW d \in Nat, d >= 1, NEW u \in Nat, NEW r \in Nat, NEW P \in Nat, NEW R \in Nat,
         d * (r * P) <= (d - 1) * (P * u) + R
  PROVE  (d + 1) * (r * (P * u)) <= d * ((P * u) * u) + R * r
<1> DEFINE A == P * (u * u)  B == P * (u * r)  C == P * (r * r)
<1>1. A \in Int /\ B \in Int /\ C \in Int /\ R * r \in Int
  OBVIOUS
<1>2. r * (P * u) = B /\ (P * u) * u = A /\ (r * P) * r = C /\ (P * u) * r = B
  OBVIOUS
<1>3. (d * (r * P)) * r <= ((d - 1) * (P * u) + R) * r
  <2> DEFINE v == d * (r * P)  w == (d - 1) * (P * u) + R
  <2>1. v \in Int /\ w \in Int /\ v <= w
    OBVIOUS
  <2> HIDE DEF v, w
  <2>2. v * r <= w * r
    BY <2>1
  <2> QED BY <2>2 DEF v, w
<1>4. (d * (r * P)) * r = d * C
  <2>1. \A s \in Int : (d * s) * r = d * (s * r)
    OBVIOUS
  <2> QED BY <1>2, <2>1, r * P \in Int
<1>5. ((d - 1) * (P * u) + R) * r = (d - 1) * B + R * r
  <2>1. \A s \in Int : ((d - 1) * s + R) * r = (d - 1) * (s * r) + R * r
    OBVIOUS
  <2> QED BY <1>2, <2>1, P * u \in Int
<1>6. 0 <= A - 2 * B + C
  <2>1. (u - r) * (u - r) >= 0
    OBVIOUS
  <2>2. (u - r) * (u - r) = u * u - 2 * (u * r) + r * r
    OBVIOUS
  <2>3. \A s \in Int : s >= 0 => P * s >= 0
    OBVIOUS
  <2>4. P * (u * u - 2 * (u * r) + r * r) = A - 2 * B + C
    <3>1. \A f, g, h \in Int : P * (f - 2 * g + h) = P * f - 2 * (P * g) + P * h
      OBVIOUS
    <3> QED BY <3>1, u * u \in Int, u * r \in Int, r * r \in Int
  <2> QED BY <2>1, <2>2, <2>3, <2>4, (u - r) * (u - r) \in Int
<1> HIDE DEF A, B, C
<1>7. 0 <= d * A - 2 * (d * B) + d * C
  <2>1. 0 <= d * (A - 2 * B + C)
    BY <1>1, <1>6
  <2>2. d * (A - 2 * B + C) = d * A - 2 * (d * B) + d * C
    BY <1>1
  <2> QED BY <2>1, <2>2
<1>8. d * C <= (d - 1) * B + R * r
  BY <1>3, <1>4, <1>5
<1>9. (d - 1) * B = d * B - B /\ (d + 1) * B = d * B + B
  BY <1>1
<1>10. (d + 1) * B <= d * A + R * r
  <2> DEFINE dA == d * A  dB == d * B  dC == d * C  S == R * r
  <2>1. dA \in Int /\ dB \in Int /\ dC \in Int /\ S \in Int
    BY <1>1
  <2>2. 0 <= dA - 2 * dB + dC /\ dC <= dB - B + S
    BY <1>7, <1>8, <1>9
  <2> HIDE DEF dA, dB, dC, S
  <2>3. dB + B <= dA + S
    BY <1>1, <2>1, <2>2
  <2> QED BY <1>9, <2>3 DEF dA, dB, dC, S
<1> QED BY <1>2, <1>10

THEOREM MeanInequality ==
  ASSUME NEW u \in Nat, NEW r \in Nat
  PROVE  \A d \in Nat \ {0} : Mean(d, u, r)
<1> DEFINE Q(i) == Mean(i + 1, u, r)
<1>1. Q(0)
  <2>1. 0 + 1 = 1 /\ 1 - 1 = 0
    OBVIOUS
  <2>2. Pow(u, 0) = 1 /\ Pow(r, 0 + 1) = Pow(r, 0) * r /\ Pow(r, 0) = 1
    BY PowStep
  <2>3. Pow(r, 1) = r
    BY <2>1, <2>2
  <2> QED BY <2>1, <2>2, <2>3 DEF Mean
<1>2. ASSUME NEW i \in Nat, Q(i) PROVE Q(i + 1)
  <2>1. i + 1 \in Nat /\ i + 1 >= 1 /\ (i + 1) - 1 = i /\ ((i + 1) + 1) - 1 = i + 1
    OBVIOUS
  <2>2. Pow(u, i) \in Nat /\ Pow(r, i + 1) \in Nat
    BY <2>1, PowType
  <2>3. Pow(u, i + 1) = Pow(u, i) * u /\ Pow(r, (i + 1) + 1) = Pow(r, i + 1) * r
    BY <2>1, PowStep
  <2>4. (i + 1) * (r * Pow(u, i)) <= ((i + 1) - 1) * (Pow(u, i) * u) + Pow(r, i + 1)
    BY <1>2, <2>1 DEF Mean
  <2>5. ((i + 1) + 1) * (r * (Pow(u, i) * u)) <= (i + 1) * ((Pow(u, i) * u) * u) + Pow(r, i + 1) * r
    BY <2>1, <2>2, <2>4, MeanStep
  <2> QED BY <2>1, <2>3, <2>5 DEF Mean
<1> HIDE DEF Q
<1>3. \A i \in Nat : Q(i)
  BY <1>1, <1>2, NatInduction, Isa
<1>4. ASSUME NEW d \in Nat \ {0} PROVE Mean(d, u, r)
  <2>1. d - 1 \in Nat /\ (d - 1) + 1 = d
    OBVIOUS
  <2> QED BY <1>3, <2>1 DEF Q
<1> QED BY <1>4

-----------------------------------------------------------------------------

LEMMA DivideBounds ==
  ASSUME NEW m \in Nat, NEW d \in Nat, d > 0
  PROVE  /\ m \div d \in Nat /\ (m \div d) * d <= m
         /\ \A q \in Int : q * d <= m => q <= m \div d
<1>1. m \div d \in Nat /\ (m \div d) * d <= m /\ m < (m \div d) * d + d
  OBVIOUS
<1>2. ASSUME NEW q \in Int, q * d <= m PROVE q <= m \div d
  <2> DEFINE p == m \div d
  <2>1. p \in Int /\ m < p * d + d /\ p * d + d = (p + 1) * d
    BY <1>1
  <2> HIDE DEF p
  <2>2. q * d < (p + 1) * d
    BY <1>2, <2>1
  <2>3. ASSUME q > p PROVE FALSE
    <3>1. q - (p + 1) \in Nat /\ (q - (p + 1)) * d >= 0
      <4>1. q - (p + 1) \in Nat
        BY <2>1, <2>3
      <4>2. \A s \in Nat : s * d >= 0
        OBVIOUS
      <4> QED BY <4>1, <4>2
    <3>2. (q - (p + 1)) * d = q * d - (p + 1) * d
      BY <2>1
    <3> QED BY <2>1, <2>2, <3>1, <3>2
  <2> QED BY <2>1, <2>3 DEF p
<1> QED BY <1>1, <1>2

(* A step never goes below the root, whatever the number it starts from *)
LEMMA StepAboveRoot ==
  ASSUME NEW m \in Nat, m > 0, NEW d \in Nat, d >= 2, NEW u \in Nat, u > 0
  PROVE  /\ Step(m, d, u) \in Nat /\ Step(m, d, u) > 0
         /\ \A r \in Nat : Pow(r, d) <= m => r <= Step(m, d, u)
<1> DEFINE P == Pow(u, d - 1)
           q == m \div P
<1>1. d - 1 \in Nat /\ P \in Nat /\ P > 0
  BY PowType
<1>2. q \in Nat /\ \A t \in Int : t * P <= m => t <= q
  BY <1>1, DivideBounds
<1>3. Step(m, d, u) = ((d - 1) * u + q) \div d
  BY DEF Step
<1>4. (d - 1) * u + q \in Nat
  BY <1>1, <1>2
<1>5. Step(m, d, u) \in Nat
  BY <1>3, <1>4, DivideBounds
<1>6. ASSUME NEW r \in Nat, Pow(r, d) <= m PROVE r <= Step(m, d, u)
  <2>1. d * (r * P) <= (d - 1) * (P * u) + Pow(r, d) /\ Pow(r, d) \in Int
    BY MeanInequality, PowType DEF Mean
  <2> DEFINE t == d * r - (d - 1) * u
  <2>2. t \in Int /\ t * P = d * (r * P) - (d - 1) * (P * u)
    <3> HIDE DEF P
    <3> QED BY <1>1
  <2>3. t * P <= m
    BY <1>1, <1>6, <2>1, <2>2
  <2>4. t <= q
    BY <1>2, <2>2, <2>3
  <2>5. r * d <= (d - 1) * u + q
    <3> HIDE DEF q
    <3> DEFINE v == (d - 1) * u
    <3>1. v \in Int /\ d * r \in Int /\ d * r = r * d /\ t = d * r - v
      BY <1>1
    <3> HIDE DEF v, t
    <3>2. d * r <= v + q
      BY <1>2, <2>2, <2>4, <3>1
    <3> QED BY <3>1, <3>2 DEF v
  <2> HIDE DEF q
  <2> DEFINE w == (d - 1) * u + q
  <2>6. w \in Nat /\ r * d <= w
    BY <1>4, <2>5
  <2> HIDE DEF w
  <2>7. r <= w \div d
    <3>1. \A s \in Int : s * d <= w => s <= w \div d
      <4>1. \A c \in Nat : c > 0 => \A s \in Int : s * c <= w => s <= w \div c
        BY <2>6, DivideBounds
      <4>2. d > 0
        OBVIOUS
      <4> QED BY <4>1, <4>2, Zenon
    <3> QED BY <2>6, <3>1
  <2> QED BY <1>3, <2>7 DEF w
<1>7. Pow(1, d) <= m
  BY PowOfOne
<1>8. 1 <= Step(m, d, u)
  BY <1>6, <1>7
<1> QED BY <1>5, <1>6, <1>8

(* A step that doesn't go down starts at or below the root *)
LEMMA StepNotBelow ==
  ASSUME NEW m \in Nat, m > 0, NEW d \in Nat, d >= 2, NEW u \in Nat, u > 0, Step(m, d, u) >= u
  PROVE  Pow(u, d) <= m
<1> DEFINE P == Pow(u, d - 1)
           q == m \div P
<1>1. d - 1 \in Nat /\ P \in Nat /\ P > 0 /\ (d - 1) + 1 = d
  BY PowType
<1>2. Pow(u, d) = P * u
  BY <1>1, PowStep
<1>3. q \in Nat /\ q * P <= m
  BY <1>1, DivideBounds
<1> DEFINE v == (d - 1) * u + q
<1>4. v \in Nat /\ Step(m, d, u) = v \div d
  BY <1>1, <1>3 DEF Step
<1>5. (v \div d) * d <= v /\ v \div d \in Nat
  BY <1>4, DivideBounds
<1>6. u * d <= v
  <2> DEFINE s == v \div d
  <2>1. s \in Nat /\ s >= u /\ s * d <= v
    BY <1>4, <1>5
  <2> HIDE DEF s, v
  <2>2. u * d <= s * d
    <3>1. (s - u) * d >= 0 /\ (s - u) * d = s * d - u * d
      BY <2>1
    <3> QED BY <2>1, <3>1
  <2> QED BY <1>4, <2>1, <2>2
<1>7. u <= q
  <2> HIDE DEF q
  <2>1. (d - 1) * u = u * d - u
    OBVIOUS
  <2> DEFINE w == u * d
  <2>2. w \in Int /\ w <= (w - u) + q
    BY <1>6, <2>1
  <2> HIDE DEF w
  <2> QED BY <1>3, <2>2
<1>8. P * u <= q * P
  <2> HIDE DEF P, q
  <2>1. (q - u) * P >= 0 /\ (q - u) * P = q * P - P * u
    BY <1>1, <1>3, <1>7
  <2> QED BY <1>1, <1>3, <2>1
<1> HIDE DEF P, q
<1> QED BY <1>1, <1>2, <1>3, <1>8

-----------------------------------------------------------------------------

Inv ==
  /\ n \in Nat /\ n > 0 /\ k \in Nat /\ k >= 2
  /\ x \in Nat /\ x > 0
  /\ y = Step(n, k, x)
  /\ \A r \in Nat : Pow(r, k) <= n => r <= x

LEMMA Invariance == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. n \in Nat /\ n > 0 /\ k \in Nat /\ k >= 2
    BY RadicandsPositive, DegreesType DEF Init
  <2>2. PICK start \in Starts : x = Step(n, k, start)
    BY DEF Init
  <2>3. start \in Nat /\ start > 0
    BY StartsPositive
  <2> QED BY <2>1, <2>2, <2>3, StepAboveRoot DEF Init, Inv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF vars, Inv
  <2>2. CASE Next
    <3>1. /\ y \in Nat /\ y > 0
          /\ \A r \in Nat : Pow(r, k) <= n => r <= y
      BY StepAboveRoot DEF Inv
    <3>2. n' = n /\ k' = k /\ x' = y /\ y' = Step(n, k, y)
      BY <2>2 DEF Next
    <3> QED BY <3>1, <3>2 DEF Inv
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM RootIsCorrect == Spec => [](GivesRoot /\ NeverDividesByZero)
<1>1. Inv => GivesRoot /\ NeverDividesByZero
  <2> SUFFICES ASSUME Inv PROVE GivesRoot /\ NeverDividesByZero
    OBVIOUS
  <2>1. ASSUME y >= x PROVE IsRoot(x, n, k)
    <3>1. Pow(x, k) <= n
      BY <2>1, StepNotBelow DEF Inv
    <3>2. x + 1 \in Nat /\ ~(x + 1 <= x) /\ Pow(x + 1, k) \in Int /\ n \in Int
      BY PowType DEF Inv
    <3>3. ~(Pow(x + 1, k) <= n)
      BY <3>2 DEF Inv
    <3> QED BY <3>1, <3>2, <3>3 DEF IsRoot
  <2> QED BY <2>1 DEF GivesRoot, NeverDividesByZero, Inv
<1> QED BY <1>1, Invariance, PTL

(* The loop ends, as x is a natural number that goes down *)
THEOREM Decreases ==
  ASSUME Inv, Next
  PROVE  x' < x /\ x' \in Nat
<1>1. y \in Nat
  BY StepAboveRoot DEF Inv
<1> QED BY <1>1 DEF Next

(* There is one root, and it is 1 when the radicand has at most `degree` bits *)
THEOREM RootOfFewBits ==
  ASSUME NEW m \in Nat, m > 0, NEW d \in Nat, NEW bits \in Nat, m < Pow(2, bits), bits <= d
  PROVE  IsRoot(1, m, d)
<1>1. Pow(2, bits) <= Pow(2, d) /\ Pow(2, bits) \in Int /\ Pow(2, d) \in Int
  BY PowMonotone, PowType
<1>2. Pow(1, d) = 1 /\ 1 + 1 = 2
  BY PowOfOne
<1> QED BY <1>1, <1>2 DEF IsRoot
=============================================================================
