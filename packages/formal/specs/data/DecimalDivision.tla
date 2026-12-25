--------------------------- MODULE DecimalDivision ---------------------------
(***************************************************************************)
(* divideWithPrecision of BigDecimal.ts, on the absolute values: shift the *)
(* numerator until it is not smaller than the denominator, divide digit by *)
(* digit, and round the last digit by the next one.                        *)
(***************************************************************************)
EXTENDS Integers, Powers

CONSTANTS Numerators, Denominators, Precision
ASSUME ConstantsNat ==
  Numerators \subseteq Nat \ {0} /\ Denominators \subseteq Nat \ {0} /\ Precision \in Nat \ {0}

VARIABLES pc, n, d, num, scale, quotient, remainder, count
vars == <<pc, n, d, num, scale, quotient, remainder, count>>

IsLength(digits, v) == digits \in Nat \ {0} /\ Pow(10, digits - 1) <= v /\ v < Pow(10, digits)
Length(v) == CHOOSE digits \in 1..(v + 1) : IsLength(digits, v)

Init ==
  /\ pc = "shift" /\ n \in Numerators /\ d \in Denominators
  /\ num = n /\ scale = 0 /\ quotient = 0 /\ remainder = 0 /\ count = 0

Shift ==
  /\ pc = "shift" /\ num < d
  /\ num' = num * 10 /\ scale' = scale + 1
  /\ UNCHANGED <<pc, n, d, quotient, remainder, count>>

First ==
  /\ pc = "shift" /\ num >= d
  /\ quotient' = num \div d /\ remainder' = (num % d) * 10
  /\ count' = Length(num \div d)
  /\ pc' = "divide"
  /\ UNCHANGED <<n, d, num, scale>>

Digit ==
  /\ pc = "divide" /\ remainder # 0 /\ count < Precision
  /\ quotient' = quotient * 10 + (remainder \div d)
  /\ remainder' = (remainder % d) * 10
  /\ count' = count + 1 /\ scale' = scale + 1
  /\ UNCHANGED <<pc, n, d, num>>

Round ==
  /\ pc = "divide" /\ (remainder = 0 \/ count >= Precision)
  /\ quotient' = quotient + (IF remainder \div d < 5 THEN 0 ELSE 1)
  /\ pc' = "done"
  /\ UNCHANGED <<n, d, num, scale, remainder, count>>

Next == Shift \/ First \/ Digit \/ Round
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------
(* The quotient at the scale is the nearest to n / d, and a tie goes away from zero *)

Exact == n * Pow(10, scale)

IsNearest ==
  pc = "done" => /\ 2 * (Exact - quotient * d) < d
                 /\ 2 * (quotient * d - Exact) <= d

(* Digits are only dropped after Precision of them *)
KeepsPrecision ==
  pc = "done" => \/ quotient * d = Exact
                 \/ quotient >= Pow(10, Precision - 1)

Terminates == <>(pc = "done")
=============================================================================
