------------------------ MODULE DecimalDivisionProofs ------------------------
EXTENDS DecimalDivision, PowersProofs

LEMMA Tens ==
  \A e \in Nat : /\ Pow(10, e) \in Nat /\ Pow(10, e) > 0
                 /\ Pow(10, 0) = 1 /\ Pow(10, e + 1) = Pow(10, e) * 10
  BY PowType, PowStep, 10 \in Nat, 10 > 0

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

LEMMA LengthOf ==
  ASSUME NEW v \in Nat, v > 0
  PROVE  IsLength(Length(v), v)
<1> DEFINE Q(e) == v < Pow(10, e)
<1>1. Q(v)
  BY PowerAbove
<1> HIDE DEF Q
<1>2. PICK e \in Nat : Q(e) /\ \A k \in 0..(e - 1) : ~Q(k)
  BY <1>1, SmallestNatural, Isa
<1>3. e <= v
  BY <1>1, <1>2
<1>4. e # 0
  BY <1>2, Tens DEF Q
<1>5. ~Q(e - 1) /\ e - 1 \in Nat
  BY <1>2, <1>4
<1>6. e \in 1..(v + 1) /\ IsLength(e, v)
  <2>1. Pow(10, e - 1) \in Nat
    BY <1>5, Tens
  <2> QED BY <1>2, <1>3, <1>4, <1>5, <2>1 DEF Q, IsLength
<1>7. IsLength(Length(v), v)
  BY <1>6 DEF Length
<1> QED BY <1>7

LEMMA Division ==
  ASSUME NEW a \in Nat, NEW b \in Nat, b > 0
  PROVE  a = (a \div b) * b + (a % b) /\ a \div b \in Nat /\ a % b \in 0..(b - 1)
<1>1. a \div b \in Nat /\ a % b \in 0..(b - 1)
  OBVIOUS
<1>2. a = (a \div b) * b + (a % b)
  OBVIOUS
<1> QED BY <1>1, <1>2

-----------------------------------------------------------------------------

Types ==
  /\ pc \in {"shift", "divide", "done"}
  /\ n \in Nat /\ n > 0 /\ d \in Nat /\ d > 0
  /\ num \in Nat /\ num > 0 /\ scale \in Nat /\ quotient \in Nat /\ remainder \in Nat /\ count \in Nat

Shifting == pc = "shift" => num = Exact

(* What is left to divide, in tenths of the last digit *)
Dividing ==
  pc = "divide" => /\ 10 * Exact = 10 * (quotient * d) + remainder
                   /\ remainder < 10 * d
                   /\ IsLength(count, quotient)

Inv == Types /\ Shifting /\ Dividing /\ IsNearest /\ KeepsPrecision

LEMMA ExactType ==
  ASSUME Types
  PROVE  Exact \in Nat /\ n * Pow(10, scale + 1) = Exact * 10 /\ quotient * d \in Nat
<1>1. Pow(10, scale) \in Nat /\ Pow(10, scale + 1) = Pow(10, scale) * 10
  BY Tens DEF Types
<1>2. \A a, b \in Nat : a * (b * 10) = (a * b) * 10 /\ a * b \in Nat
  OBVIOUS
<1> QED BY <1>1, <1>2 DEF Types, Exact

LEMMA InitInv == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. Types
  BY ConstantsNat DEF Init, Types
<1>2. Shifting
  <2>1. n * 1 = n
    BY <1>1 DEF Types
  <2> QED BY <2>1, Tens DEF Init, Shifting, Exact
<1> QED BY <1>1, <1>2 DEF Init, Inv, Dividing, IsNearest, KeepsPrecision

LEMMA ShiftInv == Inv /\ Shift => Inv'
<1> SUFFICES ASSUME Inv, Shift PROVE Inv'
  OBVIOUS
<1>1. Types' /\ pc' = "shift"
  BY DEF Inv, Types, Shift
<1>2. num = Exact /\ Exact' = Exact * 10
  <2>1. Exact' = n * Pow(10, scale + 1)
    BY DEF Shift, Exact
  <2> QED BY <2>1, ExactType DEF Inv, Shifting, Shift
<1> QED BY <1>1, <1>2 DEF Inv, Shift, Shifting, Dividing, IsNearest, KeepsPrecision

LEMMA FirstInv == Inv /\ First => Inv'
<1> SUFFICES ASSUME Inv, First PROVE Inv'
  OBVIOUS
<1> DEFINE q == num \div d  r == num % d
<1>1. /\ num \in Nat /\ d \in Nat /\ d > 0 /\ num >= d /\ num = Exact /\ Exact' = Exact
      /\ quotient' = q /\ remainder' = r * 10 /\ count' = Length(q) /\ pc' = "divide" /\ d' = d
  BY DEF Inv, Types, First, Shifting, Exact
<1>2. num = q * d + r /\ q \in Nat /\ r \in 0..(d - 1)
  BY <1>1, Division
<1>3. UNCHANGED <<n, d, num, scale>>
  BY DEF First
<1> HIDE DEF q, r
<1>4. q > 0
  <2>1. q = 0 => q * d = 0
    BY <1>1
  <2> QED BY <1>1, <1>2, <2>1
<1>5. IsLength(Length(q), q)
  BY <1>2, <1>4, LengthOf
<1>6. Length(q) \in Nat
  BY <1>5 DEF IsLength
<1>7. Types'
  BY <1>1, <1>2, <1>3, <1>6 DEF Inv, Types
<1>8. Dividing'
  <2>1. 10 * num = 10 * (q * d) + r * 10
    <3> DEFINE p == q * d
    <3>1. p \in Nat /\ num = p + r
      BY <1>1, <1>2
    <3> HIDE DEF p
    <3>2. 10 * num = 10 * p + r * 10
      BY <1>2, <3>1
    <3> QED BY <3>2 DEF p
  <2>2. r * 10 < 10 * d
    BY <1>1, <1>2
  <2>3. IsLength(count, quotient)'
    BY <1>1, <1>5 DEF IsLength
  <2>4. (10 * Exact = 10 * (quotient * d) + remainder)'
    BY <1>1, <2>1
  <2>5. (remainder < 10 * d)'
    BY <1>1, <2>2
  <2> QED BY <2>3, <2>4, <2>5 DEF Dividing
<1> QED BY <1>1, <1>7, <1>8 DEF Inv, Shifting, IsNearest, KeepsPrecision

LEMMA DigitInv == Inv /\ Digit => Inv'
<1> SUFFICES ASSUME Inv, Digit PROVE Inv'
  OBVIOUS
<1> DEFINE q == remainder \div d  r == remainder % d
<1>1. /\ Types /\ d \in Nat /\ d > 0 /\ remainder \in Nat /\ quotient \in Nat /\ count \in Nat /\ scale \in Nat
      /\ 10 * Exact = 10 * (quotient * d) + remainder /\ remainder < 10 * d /\ IsLength(count, quotient)
  BY DEF Inv, Types, Digit, Dividing
<1>2. /\ quotient' = quotient * 10 + q /\ remainder' = r * 10 /\ count' = count + 1 /\ pc' = "divide"
      /\ d' = d /\ n' = n /\ num' = num /\ scale' = scale + 1
  BY DEF Digit, Inv, Types
<1>3. remainder = q * d + r /\ q \in Nat /\ r \in 0..(d - 1)
  BY <1>1, Division
<1>4. Exact' = Exact * 10
  <2>1. Exact' = n * Pow(10, scale + 1)
    BY <1>2 DEF Exact
  <2> QED BY <1>1, <2>1, ExactType
<1> HIDE DEF q, r
<1>5. q <= 9
  <2>1. ASSUME q >= 10 PROVE FALSE
    <3>1. q * d >= 10 * d
      <4>1. (q - 10) * d = q * d - 10 * d /\ q * d \in Int
        BY <1>1, <1>3
      <4>2. \A a, b \in Nat : a * b >= 0
        OBVIOUS
      <4>3. (q - 10) * d >= 0
        BY <1>1, <1>3, <2>1, <4>2, q - 10 \in Nat
      <4> QED BY <1>1, <4>1, <4>3
    <3>2. q * d \in Int
      BY <1>1, <1>3
    <3> DEFINE p == q * d
    <3>3. p \in Int /\ p >= 10 * d /\ remainder = p + r
      BY <1>3, <3>1, <3>2
    <3> HIDE DEF p
    <3> QED BY <1>1, <1>3, <3>3
  <2> QED BY <1>3, <2>1
<1>6. IsLength(count + 1, quotient * 10 + q)
  <2>1. /\ count \in Nat /\ count > 0 /\ count - 1 \in Nat /\ (count - 1) + 1 = count /\ (count + 1) - 1 = count
        /\ Pow(10, count - 1) <= quotient /\ quotient < Pow(10, count)
    BY <1>1 DEF IsLength
  <2>2. /\ Pow(10, count) = Pow(10, count - 1) * 10 /\ Pow(10, count + 1) = Pow(10, count) * 10
        /\ Pow(10, count - 1) \in Nat /\ Pow(10, count) \in Nat
    BY <2>1, Tens
  <2>3. Pow(10, count) <= quotient * 10 + q /\ quotient * 10 + q < Pow(10, count + 1)
    <3> DEFINE low == Pow(10, count - 1)  high == Pow(10, count)
    <3>1. low \in Nat /\ high \in Nat /\ high = low * 10 /\ low <= quotient /\ quotient < high
      BY <2>1, <2>2
    <3> HIDE DEF low, high
    <3>2. low * 10 <= quotient * 10 + q /\ quotient * 10 + q < high * 10
      BY <1>1, <1>3, <1>5, <3>1
    <3> QED BY <2>2, <3>2 DEF low, high
  <2> QED BY <2>1, <2>3 DEF IsLength
<1>7. Types'
  BY <1>1, <1>2, <1>3 DEF Types
<1>8. Dividing'
  <2> DEFINE p == q * d  o == quotient * d
  <2>1. p \in Nat /\ o \in Nat /\ remainder = p + r /\ (quotient * 10 + q) * d = 10 * o + p /\ Exact \in Nat
    <3>1. \A a, b, c \in Nat : (a * 10 + b) * c = 10 * (a * c) + b * c /\ a * c \in Nat
      OBVIOUS
    <3> QED BY <1>1, <1>3, <3>1, ExactType
  <2>2. 10 * Exact = 10 * o + remainder
    BY <1>1
  <2> HIDE DEF p, o
  <2>3. 10 * (Exact * 10) = 10 * (10 * o + p) + r * 10
    BY <1>3, <2>1, <2>2
  <2>4. (10 * Exact = 10 * (quotient * d) + remainder)'
    BY <1>2, <1>4, <2>1, <2>3
  <2>5. (remainder < 10 * d)'
    BY <1>1, <1>2, <1>3
  <2>6. IsLength(count, quotient)'
    BY <1>2, <1>6 DEF IsLength
  <2> QED BY <2>4, <2>5, <2>6 DEF Dividing
<1> QED BY <1>2, <1>7, <1>8 DEF Inv, Shifting, IsNearest, KeepsPrecision

LEMMA RoundInv == Inv /\ Round => Inv'
<1> SUFFICES ASSUME Inv, Round PROVE Inv'
  OBVIOUS
<1> DEFINE q == remainder \div d  r == remainder % d
           up == IF q < 5 THEN 0 ELSE 1
<1>1. /\ Types /\ d \in Nat /\ d > 0 /\ remainder \in Nat /\ quotient \in Nat /\ count \in Nat
      /\ 10 * Exact = 10 * (quotient * d) + remainder /\ remainder < 10 * d /\ IsLength(count, quotient)
      /\ remainder = 0 \/ count >= Precision
  BY DEF Inv, Types, Round, Dividing
<1>2. /\ quotient' = quotient + up /\ pc' = "done" /\ d' = d /\ Exact' = Exact
      /\ UNCHANGED <<n, d, num, scale, remainder, count>>
  BY DEF Round, Exact
<1>3. remainder = q * d + r /\ q \in Nat /\ r \in 0..(d - 1)
  BY <1>1, Division
<1> HIDE DEF q, r
<1>4. (q < 5 => remainder < 5 * d) /\ (q >= 5 => remainder >= 5 * d)
  <2>1. q * d \in Int /\ (4 - q) * d = 4 * d - q * d /\ (q - 5) * d = q * d - 5 * d
    <3>1. \A a, b \in Nat : a * b \in Int /\ (4 - a) * b = 4 * b - a * b /\ (a - 5) * b = a * b - 5 * b
      OBVIOUS
    <3> QED BY <1>1, <1>3, <3>1
  <2>2. \A a, b \in Nat : a * b >= 0
    OBVIOUS
  <2>3. q < 5 => (4 - q) * d >= 0
    BY <1>1, <1>3, <2>2, q < 5 => 4 - q \in Nat
  <2>4. q >= 5 => (q - 5) * d >= 0
    BY <1>1, <1>3, <2>2, q >= 5 => q - 5 \in Nat
  <2> QED BY <1>1, <1>3, <2>1, <2>3, <2>4
<1>5. up \in {0, 1} /\ (up = 0 <=> q < 5)
  BY <1>3
<1> HIDE DEF up
<1>6. Types'
  BY <1>1, <1>2, <1>5 DEF Types
<1> DEFINE o == quotient * d
<1>7. /\ o \in Nat /\ Exact \in Nat /\ 10 * Exact = 10 * o + remainder
      /\ (quotient + up) * d = IF up = 0 THEN o ELSE o + d
  <2>1. (quotient + 1) * d = quotient * d + d /\ (quotient + 0) * d = quotient * d
    <3>1. \A a, b \in Nat : (a + 1) * b = a * b + b /\ (a + 0) * b = a * b
      OBVIOUS
    <3> QED BY <1>1, <3>1
  <2> QED BY <1>1, <1>5, <2>1, ExactType
<1>8. IsNearest'
  <2> DEFINE result == (quotient + up) * d
  <2>1. result = IF up = 0 THEN o ELSE o + d
    BY <1>7
  <2> HIDE DEF o, result
  <2>2. 2 * (Exact - result) < d /\ 2 * (result - Exact) <= d
    BY <1>1, <1>3, <1>4, <1>5, <1>7, <2>1
  <2> QED BY <1>2, <2>2 DEF IsNearest, result
<1>9. KeepsPrecision'
  <2>1. CASE remainder = 0
    <3>1. q < 5
      BY <1>1, <1>3, <1>4, <2>1
    <3>2. o = Exact
      <4> HIDE DEF o
      <4> QED BY <1>7, <2>1
    <3>3. (quotient + up) * d = Exact
      BY <1>5, <1>7, <3>1, <3>2
    <3> QED BY <1>2, <3>3 DEF KeepsPrecision
  <2>2. CASE count >= Precision
    <3>1. /\ Precision - 1 \in Nat /\ count - 1 \in Nat /\ Precision - 1 <= count - 1
          /\ Pow(10, count - 1) <= quotient
      BY <1>1, <2>2, ConstantsNat DEF IsLength
    <3>2. Pow(10, Precision - 1) <= Pow(10, count - 1) /\ Pow(10, Precision - 1) \in Nat /\ Pow(10, count - 1) \in Nat
      BY <3>1, PowMonotone, Tens
    <3>3. quotient + up >= Pow(10, Precision - 1)
      BY <1>1, <1>5, <3>1, <3>2
    <3> QED BY <1>2, <3>3 DEF KeepsPrecision
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>2, <1>6, <1>8, <1>9 DEF Inv, Shifting, Dividing

LEMMA StutterInv == Inv /\ UNCHANGED vars => Inv'
  BY DEF Inv, vars, Types, Shifting, Dividing, IsNearest, KeepsPrecision, Exact, IsLength

THEOREM Safe == Spec => [](IsNearest /\ KeepsPrecision)
<1>1. Inv /\ [Next]_vars => Inv'
  BY ShiftInv, FirstInv, DigitInv, RoundInv, StutterInv DEF Next
<1>2. Inv => IsNearest /\ KeepsPrecision
  BY DEF Inv
<1> QED BY InitInv, <1>1, <1>2, PTL DEF Spec
=============================================================================
