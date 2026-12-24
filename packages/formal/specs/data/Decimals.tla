------------------------------ MODULE Decimals ------------------------------
(***************************************************************************)
(* The arithmetic and the order of BigDecimal.ts.  A decimal has a value   *)
(* and a scale, and stands for value / 10 ** scale.  Many decimals stand   *)
(* for the same number, so every law is about At(x, s): the number of x    *)
(* counted in units of the scale s.                                        *)
(* Rounding.tla has truncate, ceil, floor and round.                       *)
(***************************************************************************)
EXTENDS Integers, Powers

CONSTANTS Magnitudes, ScaleMagnitudes
ASSUME MagnitudesNat == Magnitudes \subseteq Nat /\ ScaleMagnitudes \subseteq Nat

VARIABLES call, answer

Decimal == [value : Int, scale : Int]
Make(v, s) == [value |-> v, scale |-> s]
Zero == Make(0, 0)

At(x, s) == x.value * Pow(10, s - x.scale)

Abs(n) == IF n < 0 THEN -n ELSE n
Max(a, b) == IF a < b THEN b ELSE a
Cmp(a, b) == IF a = b THEN 0 ELSE IF a < b THEN -1 ELSE 1

(* BigInt division truncates toward zero, and its remainder keeps the sign of n *)
Quot(n, d) == IF (n < 0) = (d < 0) THEN Abs(n) \div Abs(d) ELSE -(Abs(n) \div Abs(d))
Rem(n, d) == n - Quot(n, d) * d

-----------------------------------------------------------------------------
(* BigDecimal.ts *)

Scale(x, s) ==
  IF s > x.scale THEN Make(x.value * Pow(10, s - x.scale), s)
  ELSE IF s < x.scale THEN Make(Quot(x.value, Pow(10, x.scale - s)), s)
  ELSE x

Sum(x, y) ==
  IF y.value = 0 THEN x
  ELSE IF x.value = 0 THEN y
  ELSE IF x.scale > y.scale THEN Make(Scale(y, x.scale).value + x.value, x.scale)
  ELSE IF x.scale < y.scale THEN Make(Scale(x, y.scale).value + y.value, y.scale)
  ELSE Make(x.value + y.value, x.scale)

Subtract(x, y) ==
  IF y.value = 0 THEN x
  ELSE IF x.value = 0 THEN Make(-y.value, y.scale)
  ELSE IF x.scale > y.scale THEN Make(x.value - Scale(y, x.scale).value, x.scale)
  ELSE IF x.scale < y.scale THEN Make(Scale(x, y.scale).value - y.value, y.scale)
  ELSE Make(x.value - y.value, x.scale)

Multiply(x, y) ==
  IF y.value = 0 \/ x.value = 0 THEN Zero ELSE Make(x.value * y.value, x.scale + y.scale)

Negate(x) == Make(-x.value, x.scale)

Sign(x) == Cmp(x.value, 0)

(* The scales of the operands are at most 100 apart *)
Compare(x, y) ==
  IF x.scale = y.scale THEN Cmp(x.value, y.value)
  ELSE IF Sign(x) # Sign(y) THEN (IF Sign(x) < Sign(y) THEN -1 ELSE 1)
  ELSE IF Sign(x) = 0 THEN 0
  ELSE IF x.scale > y.scale THEN Cmp(x.value, y.value * Pow(10, x.scale - y.scale))
  ELSE Cmp(x.value * Pow(10, y.scale - x.scale), y.value)

(* `digits` is the length of the decimal notation of |value| *)
IsLength(digits, v) == digits \in Nat \ {0} /\ Pow(10, digits - 1) <= Abs(v) /\ Abs(v) < Pow(10, digits)

(* For scales further apart: compares the exponents, and then the digits padded *)
(* to the same length.  Strings of digits of one length are in numeric order.   *)
CompareMagnitude(x, y, dx, dy) ==
  LET difference == (dx - dy) - x.scale + y.scale
      length == Max(dx, dy)
  IN  IF difference # 0 THEN (IF difference < 0 THEN -1 ELSE 1)
      ELSE Cmp(Abs(x.value) * Pow(10, length - dx), Abs(y.value) * Pow(10, length - dy))

(* normalize drops the zeros at the end of the digits *)
Zeros(v) == CHOOSE z \in 0..Abs(v) : v % Pow(10, z) = 0 /\ v % Pow(10, z + 1) # 0
Normalize(x) ==
  IF x.value = 0 THEN Zero
  ELSE Make(x.value \div Pow(10, Zeros(x.value)), x.scale - Zeros(x.value))

Remainder(x, y) ==
  LET max == Max(x.scale, y.scale) IN Make(Rem(Scale(x, max).value, Scale(y, max).value), max)

-----------------------------------------------------------------------------
(* One call after another.  Decimals.tla.ts makes the same calls to the     *)
(* source, and its answers must be the ones of these definitions.           *)

Values == Magnitudes \cup {-n : n \in Magnitudes}
Scales == ScaleMagnitudes \cup {-n : n \in ScaleMagnitudes}
Operands == [value : Values, scale : Scales]

Calls ==
  [op : {"sum", "subtract", "multiply", "compare", "remainder"}, self : Operands, that : Operands]
    \cup [op : {"negate", "normalize"}, self : Operands]
    \cup [op : {"scale"}, self : Operands, to : Scales]

(* TLC can't compare a number with a record, so each kind of answer has its field *)
Answer(c) ==
  CASE c.op = "sum" -> [decimal |-> Sum(c.self, c.that)]
    [] c.op = "subtract" -> [decimal |-> Subtract(c.self, c.that)]
    [] c.op = "multiply" -> [decimal |-> Multiply(c.self, c.that)]
    [] c.op = "compare" -> [order |-> Compare(c.self, c.that)]
    [] c.op = "remainder" -> IF c.that.value = 0 THEN [none |-> TRUE] ELSE [decimal |-> Remainder(c.self, c.that)]
    [] c.op = "negate" -> [decimal |-> Negate(c.self)]
    [] c.op = "normalize" -> [decimal |-> Normalize(c.self)]
    [] c.op = "scale" -> [decimal |-> Scale(c.self, c.to)]

NoCall == [op |-> "none"]

Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

Called(op) == call.op = op
Common == Max(call.self.scale, call.that.scale)

SumIsExact ==
  Called("sum") => At(answer.decimal, Common) = At(call.self, Common) + At(call.that, Common)
SubtractIsExact ==
  Called("subtract") => At(answer.decimal, Common) = At(call.self, Common) - At(call.that, Common)
CompareIsNumeric ==
  Called("compare") => answer.order = Cmp(At(call.self, Common), At(call.that, Common))
=============================================================================
