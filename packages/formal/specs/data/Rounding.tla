------------------------------ MODULE Rounding ------------------------------
(***************************************************************************)
(* The ten rounding modes, for n / d with d > 0.  BigDecimal.round adds a  *)
(* half and takes the floor or the ceiling, Rational.toBigDecimal corrects *)
(* the truncated quotient by its remainder.  Both are Correct, and Correct *)
(* leaves one result, so they always agree.                                *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Magnitudes, Denominators

ASSUME MagnitudesNat == Magnitudes \subseteq Nat
(* BigDecimal divides by a power of ten that is at least 10 *)
ASSUME DenominatorsTens == \A d \in Denominators : d \in Int /\ d > 0 /\ d % 10 = 0

(* A .cfg can't hold a negative number *)
Numerators == Magnitudes \cup {-n : n \in Magnitudes}

VARIABLES call

Abs(n) == IF n < 0 THEN -n ELSE n

(* BigInt division truncates toward zero, and its remainder keeps the sign of n *)
Quot(n, d) == IF n < 0 THEN -((-n) \div d) ELSE n \div d
Rem(n, d) == n - Quot(n, d) * d

Modes == {"ceil", "floor", "to-zero", "from-zero", "half-ceil", "half-floor",
          "half-to-zero", "half-from-zero", "half-even", "half-odd"}

-----------------------------------------------------------------------------
(* BigDecimal.ts: truncate, ceil, floor and round *)

Ceil(n, d) == IF n > 0 /\ Quot(n, d) * d < n THEN Quot(n, d) + 1 ELSE Quot(n, d)
Floor(n, d) == IF n < 0 /\ Quot(n, d) * d > n THEN Quot(n, d) - 1 ELSE Quot(n, d)

Half(d) == 5 * (d \div 10)
HalfCeil(n, d) == Floor(n + Half(d), d)
HalfFloor(n, d) == Ceil(n - Half(d), d)

DecimalRound(mode, n, d) ==
  CASE mode = "ceil" -> Ceil(n, d)
    [] mode = "floor" -> Floor(n, d)
    [] mode = "to-zero" -> Quot(n, d)
    [] mode = "from-zero" -> IF n > 0 THEN Ceil(n, d) ELSE Floor(n, d)
    [] mode = "half-ceil" -> HalfCeil(n, d)
    [] mode = "half-floor" -> HalfFloor(n, d)
    [] mode = "half-to-zero" -> IF n < 0 THEN HalfCeil(n, d) ELSE HalfFloor(n, d)
    [] mode = "half-from-zero" -> IF n < 0 THEN HalfFloor(n, d) ELSE HalfCeil(n, d)
    [] mode = "half-even" ->
         IF HalfCeil(n, d) = HalfFloor(n, d) \/ HalfCeil(n, d) % 2 = 0
         THEN HalfCeil(n, d) ELSE HalfFloor(n, d)
    [] mode = "half-odd" ->
         IF HalfCeil(n, d) = HalfFloor(n, d) \/ HalfCeil(n, d) % 2 # 0
         THEN HalfCeil(n, d) ELSE HalfFloor(n, d)

-----------------------------------------------------------------------------
(* Rational.ts: roundingAdjustment *)

Away(n) == IF n < 0 THEN -1 ELSE 1

Adjustment(mode, n, d) ==
  IF Rem(n, d) = 0 \/ mode = "to-zero" THEN 0
  ELSE IF mode = "from-zero" THEN Away(n)
  ELSE IF mode = "ceil" THEN (IF n < 0 THEN 0 ELSE 1)
  ELSE IF mode = "floor" THEN (IF n < 0 THEN -1 ELSE 0)
  ELSE IF 2 * Abs(Rem(n, d)) < d THEN 0
  ELSE IF 2 * Abs(Rem(n, d)) > d THEN Away(n)
  ELSE CASE mode = "half-ceil" -> (IF n < 0 THEN 0 ELSE 1)
         [] mode = "half-floor" -> (IF n < 0 THEN -1 ELSE 0)
         [] mode = "half-to-zero" -> 0
         [] mode = "half-from-zero" -> Away(n)
         [] mode = "half-even" -> (IF Quot(n, d) % 2 = 0 THEN 0 ELSE Away(n))
         [] mode = "half-odd" -> (IF Quot(n, d) % 2 = 0 THEN Away(n) ELSE 0)

RationalRound(mode, n, d) == Quot(n, d) + Adjustment(mode, n, d)

-----------------------------------------------------------------------------
(* What the docs of RoundingMode promise about the result r *)

IsFloor(n, d, r) == r * d <= n /\ n < r * d + d
IsCeil(n, d, r) == r * d - d < n /\ n <= r * d
IsNearest(n, d, r) == 2 * (n - r * d) <= d /\ 2 * (r * d - n) <= d
IsTie(n, d, r) == 2 * (n - r * d) = d \/ 2 * (r * d - n) = d

Correct(mode, n, d, r) ==
  CASE mode = "ceil" -> IsCeil(n, d, r)
    [] mode = "floor" -> IsFloor(n, d, r)
    [] mode = "to-zero" -> IF n < 0 THEN IsCeil(n, d, r) ELSE IsFloor(n, d, r)
    [] mode = "from-zero" -> IF n < 0 THEN IsFloor(n, d, r) ELSE IsCeil(n, d, r)
    [] mode = "half-ceil" -> IsNearest(n, d, r) /\ (IsTie(n, d, r) => r * d > n)
    [] mode = "half-floor" -> IsNearest(n, d, r) /\ (IsTie(n, d, r) => r * d < n)
    [] mode = "half-to-zero" ->
         IsNearest(n, d, r) /\ (IsTie(n, d, r) => IF n < 0 THEN r * d > n ELSE r * d < n)
    [] mode = "half-from-zero" ->
         IsNearest(n, d, r) /\ (IsTie(n, d, r) => IF n < 0 THEN r * d < n ELSE r * d > n)
    [] mode = "half-even" -> IsNearest(n, d, r) /\ (IsTie(n, d, r) => r % 2 = 0)
    [] mode = "half-odd" -> IsNearest(n, d, r) /\ (IsTie(n, d, r) => r % 2 # 0)

-----------------------------------------------------------------------------
(* One call after another.  Rounding.tla.ts refines this with the source.   *)

NoCall == [mode |-> "none", n |-> 0, d |-> 1, decimal |-> 0, rational |-> 0]

Init == call = NoCall

Next ==
  \E mode \in Modes, n \in Numerators, d \in Denominators :
    call' = [mode |-> mode, n |-> n, d |-> d,
             decimal |-> DecimalRound(mode, n, d), rational |-> RationalRound(mode, n, d)]

Spec == Init /\ [][Next]_call

IsCorrect ==
  call = NoCall \/
    /\ call.mode \in Modes /\ call.n \in Numerators /\ call.d \in Denominators
    /\ call.decimal = call.rational
    /\ Correct(call.mode, call.n, call.d, call.decimal)
=============================================================================
