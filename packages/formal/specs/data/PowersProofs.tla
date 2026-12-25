---------------------------- MODULE PowersProofs ----------------------------
EXTENDS Powers, NaturalsInduction, TLAPS

LEMMA PowDef ==
  ASSUME NEW b, NEW f, NatInductiveDefHypothesis(f, 1, LAMBDA v, i : v * b)
  PROVE  NatInductiveDefConclusion(f, 1, LAMBDA v, i : v * b)
  BY NatInductiveDef

LEMMA PowStep ==
  ASSUME NEW b
  PROVE  Pow(b, 0) = 1 /\ \A e \in Nat : Pow(b, e + 1) = Pow(b, e) * b
<1> DEFINE f == CHOOSE p : p = [i \in Nat |-> IF i = 0 THEN 1 ELSE p[i - 1] * b]
<1>1. NatInductiveDefHypothesis(f, 1, LAMBDA v, i : v * b)
  BY DEF NatInductiveDefHypothesis
<1>2. \A e : Pow(b, e) = f[e]
  BY DEF Pow
<1> HIDE DEF f
<1>3. NatInductiveDefConclusion(f, 1, LAMBDA v, i : v * b)
  BY <1>1, PowDef
<1>4. f = [i \in Nat |-> IF i = 0 THEN 1 ELSE f[i - 1] * b]
  BY <1>3 DEF NatInductiveDefConclusion
<1>5. f[0] = 1
  BY <1>4
<1>6. ASSUME NEW e \in Nat PROVE f[e + 1] = f[e] * b
  <2>1. e + 1 \in Nat /\ e + 1 # 0 /\ (e + 1) - 1 = e
    OBVIOUS
  <2> QED BY <1>4, <2>1
<1> QED BY <1>2, <1>5, <1>6

LEMMA PowType ==
  ASSUME NEW b \in Int, NEW e \in Nat
  PROVE  /\ Pow(b, e) \in Int
         /\ b >= 0 => Pow(b, e) >= 0
         /\ b > 0 => Pow(b, e) > 0
<1> DEFINE P(i) == Pow(b, i) \in Int /\ (b >= 0 => Pow(b, i) >= 0) /\ (b > 0 => Pow(b, i) > 0)
<1>1. P(0)
  BY PowStep
<1>2. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
  <2>1. Pow(b, i + 1) = Pow(b, i) * b
    BY PowStep
  <2>2. \A u, v \in Int : /\ u * v \in Int /\ (u >= 0 /\ v >= 0 => u * v >= 0)
                          /\ (u > 0 /\ v > 0 => u * v > 0)
    OBVIOUS
  <2> QED BY <1>2, <2>1, <2>2
<1> HIDE DEF P
<1>3. \A i \in Nat : P(i)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

LEMMA PowSum ==
  ASSUME NEW b \in Int, NEW d \in Nat, NEW e \in Nat
  PROVE  Pow(b, d + e) = Pow(b, d) * Pow(b, e)
<1> DEFINE P(i) == Pow(b, d + i) = Pow(b, d) * Pow(b, i)
<1>1. P(0)
  BY PowStep, PowType
<1>2. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
  <2>1. d + (i + 1) = (d + i) + 1 /\ d + i \in Nat
    OBVIOUS
  <2>2. Pow(b, (d + i) + 1) = Pow(b, d + i) * b /\ Pow(b, i + 1) = Pow(b, i) * b
    BY <2>1, PowStep
  <2>3. Pow(b, d) \in Int /\ Pow(b, i) \in Int
    BY PowType
  <2>4. \A u, v \in Int : (u * v) * b = u * (v * b)
    OBVIOUS
  <2> QED BY <1>2, <2>1, <2>2, <2>3, <2>4
<1> HIDE DEF P
<1>3. \A i \in Nat : P(i)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

LEMMA PowOfOne == \A e \in Nat : Pow(1, e) = 1
<1> DEFINE P(i) == Pow(1, i) = 1
<1>1. P(0) /\ \A i \in Nat : P(i) => P(i + 1)
  BY PowStep
<1> HIDE DEF P
<1>2. \A i \in Nat : P(i)
  BY <1>1, NatInduction, Isa
<1> QED BY <1>2 DEF P

(* A larger exponent never makes the power of a positive base smaller *)
LEMMA PowMonotone ==
  ASSUME NEW b \in Int, b > 0, NEW d \in Nat, NEW e \in Nat, d <= e
  PROVE  Pow(b, d) <= Pow(b, e)
<1>1. e - d \in Nat /\ d + (e - d) = e
  OBVIOUS
<1>2. Pow(b, e) = Pow(b, d) * Pow(b, e - d)
  BY <1>1, PowSum
<1>3. Pow(b, d) \in Int /\ Pow(b, d) > 0 /\ Pow(b, e - d) \in Int /\ Pow(b, e - d) > 0
  BY <1>1, PowType
<1>4. \A u, v \in Int : u > 0 /\ v > 0 => u <= u * v
  OBVIOUS
<1> QED BY <1>2, <1>3, <1>4
=============================================================================
