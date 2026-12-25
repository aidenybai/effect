------------------------------ MODULE ToDouble ------------------------------
(***************************************************************************)
(* Rational.toNumberUnsafe, for a positive numerator.  The quotient of two *)
(* integers gets QuotientBits or one bit more, a last bit that stands for  *)
(* the remainder, and is rounded once to MantissaBits.  The source has     *)
(* QuotientBits = 64, MantissaBits = 53 and MinExponent = -1074.           *)
(***************************************************************************)
EXTENDS Integers, Powers

CONSTANTS Numerators, Denominators, QuotientBits, MantissaBits, MinusMinExponent
MinExponent == -MinusMinExponent
ASSUME ConstantsType ==
  /\ Numerators \subseteq Nat \ {0} /\ Denominators \subseteq Nat \ {0}
  /\ QuotientBits \in Nat /\ MantissaBits \in Nat /\ MinusMinExponent \in Nat
  /\ MantissaBits > 0 /\ QuotientBits >= MantissaBits + 2

VARIABLES n, d

Max(a, b) == IF a < b THEN b ELSE a

IsBitLength(b, v) == b \in Nat \ {0} /\ Pow(2, b - 1) <= v /\ v < Pow(2, b)
BitLength(v) == CHOOSE b \in 1..(v + 1) : IsBitLength(b, v)

-----------------------------------------------------------------------------
(* Rational.ts *)

Shift == QuotientBits + BitLength(d) - BitLength(n)
ScaledN == IF Shift > 0 THEN n * Pow(2, Shift) ELSE n
ScaledD == IF Shift < 0 THEN d * Pow(2, -Shift) ELSE d

(* quotient |= 1, when there is a remainder *)
Sticky(x, y) == IF x % y # 0 /\ (x \div y) % 2 = 0 THEN (x \div y) + 1 ELSE x \div y
Quotient == Sticky(ScaledN, ScaledD)

Exponent == Max(BitLength(Quotient) - Shift - MantissaBits, MinExponent)
Drop == Exponent + Shift

RoundEven(q, m) ==
  LET r == q \div m
      remainder == q % m
      half == m \div 2
  IN  IF remainder > half \/ (remainder = half /\ r % 2 = 1) THEN r + 1 ELSE r

(* The number is Mantissa * 2 ** Exponent *)
Mantissa == RoundEven(Quotient, Pow(2, Drop))

-----------------------------------------------------------------------------
(* r is the integer nearest to x / (y m), and an even one when two are nearest *)
NearestEven(x, y, m, r) ==
  /\ 2 * (x - r * (m * y)) <= m * y /\ 2 * (r * (m * y) - x) <= m * y
  /\ 2 * (x - r * (m * y)) = m * y \/ 2 * (r * (m * y) - x) = m * y => r % 2 = 0

(* ScaledN / ScaledD is n / d * 2 ** Shift, so this is n / d in units of 2 ** Exponent *)
IsRounded == NearestEven(ScaledN, ScaledD, Pow(2, Drop), Mantissa)

(* The mantissa fits, and has all its bits unless the number is subnormal *)
IsDouble ==
  /\ Exponent >= MinExponent /\ Mantissa <= Pow(2, MantissaBits)
  /\ Exponent > MinExponent => Mantissa >= Pow(2, MantissaBits - 1)

Init == n \in Numerators /\ d \in Denominators
Next == UNCHANGED <<n, d>>
Spec == Init /\ [][Next]_<<n, d>>
=============================================================================
