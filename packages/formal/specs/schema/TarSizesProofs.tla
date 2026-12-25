--------------------------- MODULE TarSizesProofs ---------------------------
EXTENDS TarSizes, NaturalsInduction, TLAPS

THEOREM PaddingTheorem == PaddingIsRight
<1> SUFFICES ASSUME NEW size \in Nat
    PROVE /\ Padding(size) \in 0 .. 511
          /\ (size + Padding(size)) % 512 = 0
          /\ \A less \in Nat : (size + less) % 512 = 0 => Padding(size) <= less
    BY DEF PaddingIsRight
<1>1. Padding(size) \in 0 .. 511 BY DEF Padding
<1> DEFINE r == size % 512
           q == size \div 512
<1>a. size = 512 * q + r /\ r \in 0 .. 511 /\ q \in Nat OBVIOUS
<1>b. Padding(size) = IF r = 0 THEN 0 ELSE 512 - r BY <1>a DEF Padding
<1>2. (size + Padding(size)) % 512 = 0
  <2>1. size + Padding(size) = 512 * (IF r = 0 THEN q ELSE q + 1) BY <1>a, <1>b
  <2>2. (IF r = 0 THEN q ELSE q + 1) \in Nat BY <1>a
  <2>3. \A k \in Nat : (512 * k) % 512 = 0 OBVIOUS
  <2>4. QED BY <2>1, <2>2, <2>3
<1>3. ASSUME NEW less \in Nat, (size + less) % 512 = 0 PROVE Padding(size) <= less BY <1>3, Z3 DEF Padding
<1>4. QED BY <1>1, <1>2, <1>3

LEMMA PowerStep == Power[0] = 1 /\ \A n \in Nat : Power[n + 1] = 10 * Power[n]
<1> DEFINE Step(before, n) == 10 * before
<1>1. \A n \in Nat : Power[n] = IF n = 0 THEN 1 ELSE Step(Power[n - 1], n)
  <2>1. NatInductiveDefConclusion(Power, 1, Step)
    <3>1. NatInductiveDefHypothesis(Power, 1, Step) BY DEF NatInductiveDefHypothesis, Power
    <3>2. QED BY <3>1, NatInductiveDef
  <2>2. QED BY <2>1 DEF NatInductiveDefConclusion
<1>2. QED BY <1>1

LEMMA EightStep == Eight[0] = 1 /\ \A n \in Nat : Eight[n + 1] = 8 * Eight[n]
<1> DEFINE Step(before, n) == 8 * before
<1>1. \A n \in Nat : Eight[n] = IF n = 0 THEN 1 ELSE Step(Eight[n - 1], n)
  <2>1. NatInductiveDefConclusion(Eight, 1, Step)
    <3>1. NatInductiveDefHypothesis(Eight, 1, Step) BY DEF NatInductiveDefHypothesis, Eight
    <3>2. QED BY <3>1, NatInductiveDef
  <2>2. QED BY <2>1 DEF NatInductiveDefConclusion
<1>2. QED BY <1>1

LEMMA PowerGrows == \A n \in Nat : Power[n] \in Nat /\ Power[n] > n
<1> DEFINE P(n) == Power[n] \in Nat /\ Power[n] > n
<1>1. P(0) BY PowerStep
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2>1. Power[n + 1] = 10 * Power[n] /\ Power[n] \in Nat /\ Power[n] > n BY <1>2, PowerStep
  <2>2. QED BY <2>1
<1>3. \A n \in Nat : P(n) BY <1>1, <1>2, NatInduction, Isa
<1>4. QED BY <1>3

LEMMA EightTypes == \A n \in Nat : Eight[n] \in Nat \ {0}
<1> DEFINE P(n) == Eight[n] \in Nat \ {0}
<1>1. P(0) BY EightStep
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1) BY <1>2, EightStep
<1>3. \A n \in Nat : P(n) BY <1>1, <1>2, NatInduction, Isa
<1>4. QED BY <1>3

LEMMA PowerMonotone == \A k \in Nat : \A n \in Nat : Power[n] <= Power[n + k]
<1> DEFINE P(k) == \A n \in Nat : Power[n] <= Power[n + k]
<1>1. P(0) BY PowerGrows
<1>2. ASSUME NEW k \in Nat, P(k) PROVE P(k + 1)
  <2> TAKE n \in Nat
  <2>1. Power[n + (k + 1)] = 10 * Power[n + k] BY PowerStep
  <2>2. Power[n] \in Nat /\ Power[n + k] \in Nat /\ Power[n] <= Power[n + k] BY <1>2, PowerGrows
  <2>3. QED BY <2>1, <2>2
<1>3. \A k \in Nat : P(k) BY <1>1, <1>2, NatInduction, Isa
<1>4. QED BY <1>3

(* The number of digits is determined, and it never falls when a number grows. *)
LEMMA DigitsMonotone ==
  ASSUME NEW m \in Nat, NEW n \in Nat, NEW c \in Nat, NEW d \in Nat, m <= n, HasDigits(m, c), HasDigits(n, d)
  PROVE  c <= d
<1> SUFFICES ASSUME c > d PROVE FALSE BY DEF HasDigits
<1>1. c - 1 \in Nat /\ c # 1 /\ d <= c - 1 BY DEF HasDigits
<1>2. Power[c - 1] <= m BY <1>1 DEF HasDigits
<1>3. Power[d] <= Power[c - 1]
  <2>1. (c - 1) - d \in Nat /\ d + ((c - 1) - d) = c - 1 BY <1>1
  <2>2. QED BY <2>1, PowerMonotone
<1>4. n < Power[d] BY DEF HasDigits
<1>5. Power[d] \in Nat /\ Power[c - 1] \in Nat BY <1>1, PowerGrows
<1>6. QED BY <1>2, <1>3, <1>4, <1>5

THEOREM RecordLengthTheorem == RecordLengthIsRight
<1> SUFFICES ASSUME NEW rest \in Nat, NEW first \in Nat, NEW second \in Nat,
                    HasDigits(rest, first), HasDigits(rest + first, second)
             PROVE  HasDigits(rest + second, second)
    BY DEF RecordLengthIsRight
<1>1. first <= second BY DigitsMonotone
<1>2. first \in Nat \ {0} /\ second \in Nat \ {0} BY DEF HasDigits
<1>3. Power[first] \in Nat /\ Power[first] > first /\ Power[second] \in Nat /\ Power[first + 1] = 10 * Power[first]
  BY PowerGrows, PowerStep
<1>4. rest < Power[first] BY DEF HasDigits
<1>5. second <= first + 1
  <2>1. SUFFICES ASSUME second > first + 1 PROVE FALSE BY <1>2
  <2>2. second - 1 \in Nat /\ second # 1 /\ (second - 1) - (first + 1) \in Nat BY <1>2, <2>1
  <2>3. Power[first + 1] <= Power[second - 1]
    <3>1. (first + 1) + ((second - 1) - (first + 1)) = second - 1 BY <2>2
    <3>2. QED BY <2>2, <3>1, PowerMonotone
  <2>4. Power[second - 1] <= rest + first BY <2>2 DEF HasDigits
  <2>5. Power[second - 1] \in Nat BY <2>2, PowerGrows
  <2>6. QED BY <1>3, <1>4, <2>3, <2>4, <2>5
<1>6. CASE second = first BY <1>6
<1>7. CASE second = first + 1
  <2>1. rest + second < Power[second] BY <1>2, <1>3, <1>4, <1>7
  <2>2. Power[second - 1] <= rest + first BY <1>2, <1>7 DEF HasDigits
  <2>3. Power[second - 1] \in Nat BY <1>2, PowerGrows
  <2>4. Power[second - 1] <= rest + second BY <1>1, <2>2, <2>3
  <2>5. QED BY <1>2, <2>1, <2>4 DEF HasDigits
<1>8. QED BY <1>1, <1>5, <1>6, <1>7

LEMMA RestStep ==
  ASSUME NEW value \in Nat
  PROVE  Rest(value)[0] = value /\ \A i \in Nat : Rest(value)[i + 1] = Rest(value)[i] \div 8
<1> DEFINE Step(before, i) == before \div 8
           rest == Rest(value)
<1>1. \A i \in Nat : rest[i] = IF i = 0 THEN value ELSE Step(rest[i - 1], i)
  <2>1. NatInductiveDefConclusion(rest, value, Step)
    <3>1. NatInductiveDefHypothesis(rest, value, Step) BY DEF NatInductiveDefHypothesis, Rest
    <3>2. QED BY <3>1, NatInductiveDef
  <2>2. QED BY <2>1 DEF NatInductiveDefConclusion
<1> HIDE DEF rest
<1>2. rest[0] = value /\ \A i \in Nat : rest[i + 1] = rest[i] \div 8 BY <1>1
<1>3. QED BY <1>2 DEF rest

LEMMA SmallProduct ==
  ASSUME NEW e \in Nat, NEW r \in Nat, NEW q \in Nat, 8 * q <= r PROVE (8 * e) * q <= e * r
<1>1. e * (8 * q) <= e * r BY Z3
<1>2. e * (8 * q) = (8 * e) * q BY Z3
<1>3. QED BY <1>1, <1>2

LEMMA RestShrinks ==
  ASSUME NEW value \in Nat
  PROVE  \A i \in Nat : Rest(value)[i] \in Nat /\ Eight[i] * Rest(value)[i] <= value
<1> DEFINE P(i) == Rest(value)[i] \in Nat /\ Eight[i] * Rest(value)[i] <= value
<1>1. P(0) BY RestStep, EightStep
<1>2. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
  <2>1. PICK r \in Nat : r = Rest(value)[i] BY <1>2
  <2>2. PICK e \in Nat : e = Eight[i] BY EightTypes
  <2>3. r \div 8 \in Nat /\ 8 * (r \div 8) <= r OBVIOUS
  <2>4. PICK q \in Nat : q = r \div 8 BY <2>3
  <2>5. (8 * e) * q <= e * r BY <2>3, <2>4, SmallProduct
  <2>6. Rest(value)[i + 1] = q /\ Eight[i + 1] = 8 * e BY <2>1, <2>2, <2>4, RestStep, EightStep
  <2>7. e * r <= value BY <1>2, <2>1, <2>2
  <2>8. (8 * e) * q \in Nat /\ e * r \in Nat BY Z3
  <2>9. QED BY <2>5, <2>6, <2>7, <2>8
<1>3. \A i \in Nat : P(i) BY <1>1, <1>2, NatInduction, Isa
<1>4. QED BY <1>3

THEOREM OctalTheorem == OctalIsRight
<1> SUFFICES ASSUME NEW value \in Nat, NEW i \in Nat
    PROVE /\ Digit(value, i) \in 0 .. 7
          /\ Rest(value)[i] = 8 * Rest(value)[i + 1] + Digit(value, i)
          /\ Rest(value)[0] = value
          /\ value < Eight[i] => Rest(value)[i] = 0
    BY DEF OctalIsRight
<1>1. PICK r \in Nat : r = Rest(value)[i] BY RestShrinks
<1>2. PICK e \in Nat \ {0} : e = Eight[i] BY EightTypes
<1>3. r % 8 \in 0 .. 7 /\ r = 8 * (r \div 8) + (r % 8) OBVIOUS
<1>4. Rest(value)[i + 1] = r \div 8 /\ Rest(value)[0] = value BY <1>1, RestStep
<1>5. ASSUME value < e PROVE r = 0
  <2>1. e * r <= value BY <1>1, <1>2, RestShrinks
  <2>2. r # 0 => e * r >= e BY Z3
  <2>3. e * r \in Nat BY Z3
  <2>4. QED BY <1>5, <2>1, <2>2, <2>3
<1>6. QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Digit
=============================================================================
