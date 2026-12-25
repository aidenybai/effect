--------------------------- MODULE RoundingProofs ---------------------------
EXTENDS Rounding, TLAPS

LEMMA Division ==
  ASSUME NEW n \in Int, NEW d \in Int, d > 0
  PROVE  /\ Quot(n, d) \in Int
         /\ n >= 0 => Quot(n, d) * d <= n /\ n < Quot(n, d) * d + d
         /\ n < 0 => Quot(n, d) * d - d < n /\ n <= Quot(n, d) * d
  BY SMT DEF Quot

LEMMA FloorIsFloor ==
  ASSUME NEW n \in Int, NEW d \in Int, d > 0
  PROVE  Floor(n, d) \in Int /\ IsFloor(n, d, Floor(n, d))
<1> DEFINE q == Quot(n, d)
<1> HIDE DEF q
<1>1. /\ q \in Int
      /\ n >= 0 => q * d <= n /\ n < q * d + d
      /\ n < 0 => q * d - d < n /\ n <= q * d
  BY Division DEF q
<1>2. Floor(n, d) = IF n < 0 /\ q * d > n THEN q - 1 ELSE q
  BY DEF Floor, q
<1>3. (q - 1) * d = q * d - d
  BY <1>1
<1> QED BY <1>1, <1>2, <1>3 DEF IsFloor

LEMMA CeilIsCeil ==
  ASSUME NEW n \in Int, NEW d \in Int, d > 0
  PROVE  Ceil(n, d) \in Int /\ IsCeil(n, d, Ceil(n, d))
<1> DEFINE q == Quot(n, d)
<1> HIDE DEF q
<1>1. /\ q \in Int
      /\ n >= 0 => q * d <= n /\ n < q * d + d
      /\ n < 0 => q * d - d < n /\ n <= q * d
  BY Division DEF q
<1>2. Ceil(n, d) = IF n > 0 /\ q * d < n THEN q + 1 ELSE q
  BY DEF Ceil, q
<1>3. (q + 1) * d = q * d + d
  BY <1>1
<1> QED BY <1>1, <1>2, <1>3 DEF IsCeil

LEMMA HalfIsHalf ==
  ASSUME NEW d \in Int, d > 0, d % 10 = 0
  PROVE  Half(d) \in Int /\ 2 * Half(d) = d
  BY SMT DEF Half

LEMMA Multiples ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW d \in Int, d > 0, a * d < b * d + d
  PROVE  a <= b
<1>1. SUFFICES ASSUME a >= b + 1 PROVE FALSE
  OBVIOUS
<1>2. a * d >= (b + 1) * d
  BY <1>1, SMT
<1>3. (b + 1) * d = b * d + d
  OBVIOUS
<1> QED BY <1>2, <1>3

LEMMA Halfway ==
  ASSUME NEW n \in Int, NEW d \in Int, NEW x \in Int, NEW y \in Int,
         x = y + d, 2 * (x - n) <= d, 2 * (n - y) <= d
  PROVE  2 * (x - n) = d /\ 2 * (n - y) = d
  OBVIOUS

LEMMA Parity ==
  ASSUME NEW a \in Int, NEW b \in Int, a = b + 1 \/ a = b - 1
  PROVE  a % 2 = 0 <=> b % 2 # 0
  OBVIOUS

LEMMA SameMultiple ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW d \in Int, d > 0,
         a * d < b * d + d, b * d < a * d + d
  PROVE  a = b
<1>1. a <= b
  BY Multiples
<1>2. b <= a
  BY Multiples
<1> QED BY <1>1, <1>2

THEOREM DecimalRoundIsCorrect ==
  ASSUME NEW mode \in Modes, NEW n \in Int, NEW d \in Int, d > 0, d % 10 = 0
  PROVE  /\ DecimalRound(mode, n, d) \in Int
         /\ Correct(mode, n, d, DecimalRound(mode, n, d))
<1> DEFINE h == Half(d)
           hc == HalfCeil(n, d)
           hf == HalfFloor(n, d)
<1>1. h \in Int /\ 2 * h = d
  BY HalfIsHalf
<1>2. hc \in Int /\ hc * d <= n + h /\ n + h < hc * d + d
  BY <1>1, FloorIsFloor DEF HalfCeil, IsFloor
<1>3. hf \in Int /\ hf * d - d < n - h /\ n - h <= hf * d
  BY <1>1, CeilIsCeil DEF HalfFloor, IsCeil
<1> HIDE DEF h, hc, hf
<1>4. Floor(n, d) \in Int /\ IsFloor(n, d, Floor(n, d)) /\ Ceil(n, d) \in Int /\ IsCeil(n, d, Ceil(n, d))
  BY FloorIsFloor, CeilIsCeil
<1>5. hf <= hc /\ hc <= hf + 1
  <2>1. hf * d < hc * d + d
    BY <1>1, <1>2, <1>3
  <2>2. (hf + 1) * d = hf * d + d
    BY <1>3
  <2>5. hc * d < hf * d + d + d
    <3> DEFINE P == hc * d
               Q == hf * d
    <3>1. P \in Int /\ Q \in Int /\ P <= n + h /\ n - h <= Q
      BY <1>1, <1>2, <1>3
    <3> HIDE DEF P, Q
    <3>2. P < Q + d + d
      BY <3>1, <1>1
    <3> QED BY <3>2 DEF P, Q
  <2>3. hc * d < (hf + 1) * d + d
    BY <2>2, <2>5
  <2>4. hf <= hc
    BY <2>1, <1>2, <1>3, Multiples
  <2>6. hc <= hf + 1
    BY <2>3, <1>2, <1>3, Multiples
  <2> QED BY <2>4, <2>6
<1>6. hf # hc => hc * d = hf * d + d
  <2>1. SUFFICES ASSUME hf # hc PROVE hc * d = hf * d + d
    OBVIOUS
  <2>2. hc = hf + 1
    BY <2>1, <1>2, <1>3, <1>5
  <2>3. (hf + 1) * d = hf * d + d
    BY <1>3
  <2> QED BY <2>2, <2>3
<1>7. CASE mode \in {"ceil", "floor"}
  BY <1>4, <1>7 DEF DecimalRound, Correct
<1>15. CASE mode = "from-zero"
  <2>1. CASE n = 0
    <3>1. DecimalRound(mode, n, d) = 0
      BY <1>15, <2>1, SMT DEF DecimalRound, Floor, Quot
    <3> QED BY <3>1, <2>1, <1>15 DEF Correct, IsCeil
  <2>2. CASE n # 0
    BY <1>4, <1>15, <2>2 DEF DecimalRound, Correct
  <2> QED BY <2>1, <2>2
<1>8. CASE mode = "to-zero"
  BY <1>8, Division DEF DecimalRound, Correct, IsFloor, IsCeil
<1>9. CASE mode = "half-ceil"
  BY <1>9, <1>1, <1>2 DEF DecimalRound, Correct, IsNearest, IsTie, hc
<1>10. CASE mode = "half-floor"
  BY <1>10, <1>1, <1>3 DEF DecimalRound, Correct, IsNearest, IsTie, hf
<1>11. CASE mode = "half-to-zero"
  BY <1>11, <1>1, <1>2, <1>3 DEF DecimalRound, Correct, IsNearest, IsTie, hc, hf
<1>12. CASE mode = "half-from-zero"
  BY <1>12, <1>1, <1>2, <1>3 DEF DecimalRound, Correct, IsNearest, IsTie, hc, hf
<1>13. CASE mode = "half-even"
  <2>1. DecimalRound(mode, n, d) = IF hc = hf \/ hc % 2 = 0 THEN hc ELSE hf
    BY <1>13 DEF DecimalRound, hc, hf
  <2>2. ~(hc = hf \/ hc % 2 = 0) => hf % 2 = 0
    <3>1. CASE hc = hf
      BY <3>1
    <3>2. CASE hc = hf + 1
      BY <3>2, <1>2, <1>3, Parity
    <3>3. hc = hf \/ hc = hf + 1
      BY <1>2, <1>3, <1>5
    <3> QED BY <3>1, <3>2, <3>3
  <2>3. Correct(mode, n, d, DecimalRound(mode, n, d)) <=>
          LET r == DecimalRound(mode, n, d)
          IN  IsNearest(n, d, r) /\ (IsTie(n, d, r) => r % 2 = 0)
    BY <1>13 DEF Correct
  <2>4. hc = hf => ~IsTie(n, d, hc)
    BY <1>1, <1>2, <1>3 DEF IsTie
  <2>5. IsNearest(n, d, hc) /\ IsNearest(n, d, hf)
    BY <1>1, <1>2, <1>3 DEF IsNearest
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <1>2, <1>3
<1>14. CASE mode = "half-odd"
  <2>1. DecimalRound(mode, n, d) = IF hc = hf \/ hc % 2 # 0 THEN hc ELSE hf
    BY <1>14 DEF DecimalRound, hc, hf
  <2>2. ~(hc = hf \/ hc % 2 # 0) => hf % 2 # 0
    <3>1. CASE hc = hf
      BY <3>1
    <3>2. CASE hc = hf + 1
      BY <3>2, <1>2, <1>3, Parity
    <3>3. hc = hf \/ hc = hf + 1
      BY <1>2, <1>3, <1>5
    <3> QED BY <3>1, <3>2, <3>3
  <2>3. Correct(mode, n, d, DecimalRound(mode, n, d)) <=>
          LET r == DecimalRound(mode, n, d)
          IN  IsNearest(n, d, r) /\ (IsTie(n, d, r) => r % 2 # 0)
    BY <1>14 DEF Correct
  <2>4. hc = hf => ~IsTie(n, d, hc)
    BY <1>1, <1>2, <1>3 DEF IsTie
  <2>5. IsNearest(n, d, hc) /\ IsNearest(n, d, hf)
    BY <1>1, <1>2, <1>3 DEF IsNearest
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <1>2, <1>3
<1> QED
  BY <1>7, <1>15, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF Modes

THEOREM RationalRoundIsCorrect ==
  ASSUME NEW mode \in Modes, NEW n \in Int, NEW d \in Int, d > 0
  PROVE  /\ RationalRound(mode, n, d) \in Int
         /\ Correct(mode, n, d, RationalRound(mode, n, d))
<1> DEFINE q == Quot(n, d)
           a == Adjustment(mode, n, d)
           P == q * d
           R == q + a
           M == R * d
<1>1. /\ q \in Int /\ P \in Int
      /\ n >= 0 => P <= n /\ n < P + d
      /\ n < 0 => P - d < n /\ n <= P
  BY Division
<1>2. RationalRound(mode, n, d) = R /\ Rem(n, d) = n - P
  BY DEF RationalRound, Rem
<1>3. a \in {-1, 0, 1}
  BY SMT DEF Adjustment, Away, Modes
<1>4. /\ a = 0 => R = q /\ M = P
      /\ a = 1 => R = q + 1 /\ M = P + d
      /\ a = -1 => R = q - 1 /\ M = P - d
  BY <1>1
<1>5. R \in Int /\ M \in Int
  BY <1>1, <1>3
<1>6. /\ (q + 1) % 2 = 0 <=> q % 2 # 0
      /\ (q - 1) % 2 = 0 <=> q % 2 # 0
  BY <1>1, Parity
<1>7. a = Adjustment(mode, n, d) /\ q = Quot(n, d)
  OBVIOUS
<1>8. R * d = M
  OBVIOUS
<1> HIDE DEF q, a, P, R, M
<1>9. CASE mode \in {"ceil", "floor", "to-zero", "from-zero"}
  <2>1. Correct(mode, n, d, R)
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <1>8, <1>9 DEF Adjustment, Away, Correct, IsFloor, IsCeil
  <2> QED BY <2>1, <1>2, <1>5
<1>10. CASE mode = "half-ceil"
  <2>1. IsNearest(n, d, R)
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <1>8, <1>10 DEF Adjustment, Away, Abs, IsNearest
  <2>2. ASSUME IsTie(n, d, R) PROVE R * d > n
    BY <2>2, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>10 DEF Adjustment, Away, Abs, IsTie
  <2> QED BY <2>1, <2>2, <1>2, <1>5, <1>10 DEF Correct
<1>11. CASE mode = "half-floor"
  <2>1. IsNearest(n, d, R)
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <1>8, <1>11 DEF Adjustment, Away, Abs, IsNearest
  <2>2. ASSUME IsTie(n, d, R) PROVE R * d < n
    BY <2>2, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>11 DEF Adjustment, Away, Abs, IsTie
  <2> QED BY <2>1, <2>2, <1>2, <1>5, <1>11 DEF Correct
<1>12. CASE mode = "half-to-zero"
  <2>1. IsNearest(n, d, R)
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <1>8, <1>12 DEF Adjustment, Away, Abs, IsNearest
  <2>2. ASSUME IsTie(n, d, R) PROVE IF n < 0 THEN R * d > n ELSE R * d < n
    BY <2>2, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>12 DEF Adjustment, Away, Abs, IsTie
  <2> QED BY <2>1, <2>2, <1>2, <1>5, <1>12 DEF Correct
<1>13. CASE mode = "half-from-zero"
  <2>1. IsNearest(n, d, R)
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <1>8, <1>13 DEF Adjustment, Away, Abs, IsNearest
  <2>2. ASSUME IsTie(n, d, R) PROVE IF n < 0 THEN R * d < n ELSE R * d > n
    BY <2>2, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>13 DEF Adjustment, Away, Abs, IsTie
  <2> QED BY <2>1, <2>2, <1>2, <1>5, <1>13 DEF Correct
<1>14. CASE mode = "half-even"
  <2>1. IsNearest(n, d, R)
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <1>8, <1>14 DEF Adjustment, Away, Abs, IsNearest
  <2>2. ASSUME IsTie(n, d, R) PROVE R % 2 = 0
    BY <2>2, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>14 DEF Adjustment, Away, Abs, IsTie
  <2> QED BY <2>1, <2>2, <1>2, <1>5, <1>14 DEF Correct
<1>15. CASE mode = "half-odd"
  <2>1. IsNearest(n, d, R)
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <1>8, <1>15 DEF Adjustment, Away, Abs, IsNearest
  <2>2. ASSUME IsTie(n, d, R) PROVE R % 2 # 0
    BY <2>2, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>15 DEF Adjustment, Away, Abs, IsTie
  <2> QED BY <2>1, <2>2, <1>2, <1>5, <1>15 DEF Correct
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15 DEF Modes

(* Correct leaves one result, so two implementations of it always agree *)
THEOREM CorrectIsUnique ==
  ASSUME NEW mode \in Modes, NEW n \in Int, NEW d \in Int, d > 0,
         NEW r \in Int, NEW s \in Int, Correct(mode, n, d, r), Correct(mode, n, d, s)
  PROVE  r = s
<1>1. CASE mode \in {"ceil", "floor", "to-zero", "from-zero"}
  <2>1. r * d < s * d + d /\ s * d < r * d + d
    BY <1>1 DEF Correct, IsFloor, IsCeil
  <2> QED BY <2>1, SameMultiple
<1>2. CASE mode \in {"half-ceil", "half-floor", "half-to-zero", "half-from-zero"}
  <2>1. IsNearest(n, d, r) /\ IsNearest(n, d, s)
    BY <1>2 DEF Correct
  <2>2. \/ (IsTie(n, d, r) => r * d > n) /\ (IsTie(n, d, s) => s * d > n)
        \/ (IsTie(n, d, r) => r * d < n) /\ (IsTie(n, d, s) => s * d < n)
    BY <1>2 DEF Correct
  <2> DEFINE P == r * d
             Q == s * d
  <2>3. P \in Int /\ Q \in Int /\ P = r * d /\ Q = s * d
    OBVIOUS
  <2> HIDE DEF P, Q
  <2>4. /\ 2 * (n - P) <= d /\ 2 * (P - n) <= d
        /\ 2 * (n - Q) <= d /\ 2 * (Q - n) <= d
    BY <2>1, <2>3 DEF IsNearest
  <2>5. \/ (2 * (n - P) = d => P > n) /\ (2 * (n - Q) = d => Q > n)
        \/ (2 * (P - n) = d => P < n) /\ (2 * (Q - n) = d => Q < n)
    BY <2>2, <2>3 DEF IsTie
  <2>6. P < Q + d /\ Q < P + d
    <3>1. CASE (2 * (n - P) = d => P > n) /\ (2 * (n - Q) = d => Q > n)
      BY <2>3, <2>4, <3>1
    <3>2. CASE (2 * (P - n) = d => P < n) /\ (2 * (Q - n) = d => Q < n)
      BY <2>3, <2>4, <3>2
    <3> QED BY <2>5, <3>1, <3>2
  <2> QED BY <2>3, <2>6, SameMultiple
<1>3. CASE mode \in {"half-even", "half-odd"}
  <2>1. IsNearest(n, d, r) /\ IsNearest(n, d, s)
    BY <1>3 DEF Correct
  <2>2. SUFFICES ASSUME r # s PROVE FALSE
    OBVIOUS
  <2>3. r * d <= s * d + d /\ s * d <= r * d + d
    BY <2>1 DEF IsNearest
  <2>4. (s + 1) * d = s * d + d /\ (r + 1) * d = r * d + d
    OBVIOUS
  <2>5. r <= s + 1 /\ s <= r + 1
    <3>1. r * d < (s + 1) * d + d /\ s * d < (r + 1) * d + d
      BY <2>3, <2>4
    <3>2. r <= s + 1
      BY <3>1, Multiples
    <3>3. s <= r + 1
      BY <3>1, Multiples
    <3> QED BY <3>2, <3>3
  <2>6. r = s + 1 \/ s = r + 1
    BY <2>2, <2>5
  <2>7. IsTie(n, d, r) /\ IsTie(n, d, s)
    <3>1. r * d = s * d + d \/ s * d = r * d + d
      BY <2>6, <2>4
    <3>2. r * d \in Int /\ s * d \in Int
      OBVIOUS
    <3> QED BY <3>1, <3>2, <2>1, Halfway DEF IsNearest, IsTie
  <2>8. r % 2 = 0 <=> s % 2 # 0
    BY <2>6, Parity
  <2> QED BY <1>3, <2>7, <2>8 DEF Correct
<1> QED BY <1>1, <1>2, <1>3 DEF Modes

THEOREM AlwaysCorrect == Spec => []IsCorrect
<1>1. Init => IsCorrect
  BY DEF Init, IsCorrect
<1>2. IsCorrect /\ [Next]_call => IsCorrect'
  <2> SUFFICES ASSUME IsCorrect, [Next]_call PROVE IsCorrect'
    OBVIOUS
  <2>1. CASE UNCHANGED call
    BY <2>1 DEF IsCorrect
  <2>2. ASSUME NEW mode \in Modes, NEW n \in Numerators, NEW d \in Denominators,
               call' = [mode |-> mode, n |-> n, d |-> d,
                        decimal |-> DecimalRound(mode, n, d), rational |-> RationalRound(mode, n, d)]
        PROVE  IsCorrect'
    <3>1. n \in Int /\ d \in Int /\ d > 0 /\ d % 10 = 0
      BY MagnitudesNat, DenominatorsTens DEF Numerators
    <3>2. /\ DecimalRound(mode, n, d) \in Int
          /\ Correct(mode, n, d, DecimalRound(mode, n, d))
      BY <3>1, DecimalRoundIsCorrect
    <3>3. /\ RationalRound(mode, n, d) \in Int
          /\ Correct(mode, n, d, RationalRound(mode, n, d))
      BY <3>1, RationalRoundIsCorrect
    <3>4. DecimalRound(mode, n, d) = RationalRound(mode, n, d)
      BY <3>1, <3>2, <3>3, CorrectIsUnique
    <3> QED BY <2>2, <3>2, <3>4 DEF IsCorrect
  <2> QED BY <2>1, <2>2 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec
=============================================================================
