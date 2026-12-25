------------------------------ MODULE Numbers ------------------------------
(***************************************************************************)
(* The arithmetic of Number.ts without the limits of doubles: round,       *)
(* remainder of decimals, and nextPow2.                                    *)
(***************************************************************************)
EXTENDS Integers, Powers

CONSTANTS Magnitudes, Divisors, Exponents, Precisions
ASSUME ConstantsNat ==
  /\ Magnitudes \subseteq Nat /\ Divisors \subseteq Nat \ {0}
  /\ Exponents \subseteq Nat /\ Precisions \subseteq Nat

VARIABLES call, answer

Abs(n) == IF n < 0 THEN -n ELSE n
Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b

(* round of c / d: Math.round(self * factor), which takes the upper of two nearest integers.  The *)
(* result stands for RoundAt(c, d, p) / 10 ** p.                                                 *)
RoundAt(c, d, p) == (2 * (c * Pow(10, p)) + d) \div (2 * d)

(* % of integers, which takes the sign of the dividend *)
Truncated(a, b) == IF a < 0 THEN -(Abs(a) % Abs(b)) ELSE Abs(a) % Abs(b)
(* remainder of a / 10 ** i and b / 10 ** j, in units of 1 / 10 ** Max(i, j) *)
Remainder(a, i, b, j) ==
  Truncated(a * Pow(10, Max(i, j) - i), b * Pow(10, Max(i, j) - j))

(* nextPow2, where e is what Math.ceil(Math.log2(n)) gives *)
NextPow2(n, e) == Max(IF Pow(2, e) < n THEN Pow(2, e) * 2 ELSE Pow(2, e), 2)
(* It is the exponent, or 1 less when the logarithm is rounded down *)
IsExponent(n, e) == Pow(2, e) < 2 * n /\ n <= Pow(2, e) * 2

-----------------------------------------------------------------------------
(* One call after another.  Numbers.tla.ts makes the same calls to the source *)

Signed(S) == S \cup {-n : n \in S}
ExponentOf(n) == CHOOSE e \in 0..30 : n <= Pow(2, e) /\ \A k \in 0..(e - 1) : Pow(2, k) < n

Calls ==
  (* eighths, as every double near them is one of them *)
  [op : {"round"}, self : Signed(Magnitudes), precision : Precisions]
    \cup [op : {"remainder"}, self : Signed(Magnitudes), exponent : Exponents,
          divisor : Signed(Divisors), divisorExponent : Exponents]
    \cup [op : {"nextPow2"}, self : Magnitudes]

Answer(c) ==
  CASE c.op = "round" -> [units |-> RoundAt(c.self, 8, c.precision)]
    [] c.op = "remainder" -> [units |-> Remainder(c.self, c.exponent, c.divisor, c.divisorExponent)]
    [] c.op = "nextPow2" -> [power |-> IF c.self = 0 THEN 2 ELSE NextPow2(c.self, ExponentOf(c.self))]

NoCall == [op |-> "none"]
Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

(* K / 10 ** p is nearest to c / d, and the upper one at a tie *)
IsNearest(c, d, f, k) ==
  2 * (k * d - c * f) <= d /\ 2 * (c * f - k * d) < d
RoundIsNearest ==
  call.op = "round" => IsNearest(call.self, 8, Pow(10, call.precision), answer.units)

(* a = q * b + r *)
IsRemainder(a, b, r) ==
  /\ Abs(r) < Abs(b)
  /\ r # 0 => (r < 0 <=> a < 0)
  /\ (a - r) % Abs(b) = 0
RemainderIsRemainder ==
  call.op = "remainder" =>
    LET top == Max(call.exponent, call.divisorExponent) IN
    IsRemainder(call.self * Pow(10, top - call.exponent),
                call.divisor * Pow(10, top - call.divisorExponent), answer.units)

NextPow2IsNext ==
  call.op = "nextPow2" =>
    /\ call.self <= answer.power
    /\ answer.power = 2 \/ answer.power < 2 * call.self
    /\ \E e \in 1..30 : answer.power = Pow(2, e)
=============================================================================
