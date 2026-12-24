----------------------------- MODULE Durations -----------------------------
(***************************************************************************)
(* Duration.ts.  A duration is a number of milliseconds, a number of       *)
(* nanoseconds, or one of two infinities.  The laws are about ToNanos, the *)
(* nanoseconds that a finite duration stands for.                          *)
(*                                                                         *)
(* Milliseconds are doubles in the source, so this is the source as long   *)
(* as they are integers up to Number.MAX_SAFE_INTEGER; make turns other    *)
(* fractions into nanoseconds.                                             *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Amounts, Factors, Divisors
ASSUME ConstantsNat == Amounts \subseteq Nat /\ Factors \subseteq Nat /\ Divisors \subseteq Nat \ {0}

VARIABLES call, answer

Abs(n) == IF n < 0 THEN -n ELSE n
Cmp(a, b) == IF a < b THEN -1 ELSE IF a > b THEN 1 ELSE 0

Millis(n) == [tag |-> "Millis", amount |-> n]
Nanos(n) == IF n = 0 THEN Millis(0) ELSE [tag |-> "Nanos", amount |-> n]
Infinity == [tag |-> "Infinity", amount |-> 0]
NegativeInfinity == [tag |-> "NegativeInfinity", amount |-> 0]
Zero == Millis(0)

Infinite == {Infinity, NegativeInfinity}
IsFinite(x) == \E n \in Int : x = Millis(n) \/ x = Nanos(n)
IsDuration(x) == IsFinite(x) \/ x \in Infinite

ToNanos(x) == IF x.tag = "Millis" THEN x.amount * 1000000 ELSE x.amount

-----------------------------------------------------------------------------
(* Duration.ts *)

BothMillis(x, y) == x.tag = "Millis" /\ y.tag = "Millis"

Sum(x, y) ==
  IF x \in Infinite \/ y \in Infinite THEN
    IF x = Infinity /\ y = NegativeInfinity THEN Zero
    ELSE IF x = NegativeInfinity /\ y = Infinity THEN Zero
    ELSE IF x = Infinity \/ y = Infinity THEN Infinity
    ELSE NegativeInfinity
  ELSE IF BothMillis(x, y) THEN Millis(x.amount + y.amount)
  ELSE Nanos(ToNanos(x) + ToNanos(y))

Subtract(x, y) ==
  IF x \in Infinite \/ y \in Infinite THEN
    IF x = Infinity THEN (IF y = Infinity THEN Zero ELSE Infinity)
    ELSE IF x = NegativeInfinity THEN (IF y = NegativeInfinity THEN Zero ELSE NegativeInfinity)
    ELSE IF y = Infinity THEN NegativeInfinity ELSE Infinity
  ELSE IF BothMillis(x, y) THEN Millis(x.amount - y.amount)
  ELSE Nanos(ToNanos(x) - ToNanos(y))

Negate(x) ==
  IF x = Infinity THEN NegativeInfinity
  ELSE IF x = NegativeInfinity THEN Infinity
  ELSE IF x.tag = "Millis" THEN Millis(-x.amount) ELSE Nanos(-x.amount)

AbsOf(x) ==
  IF x \in Infinite THEN Infinity ELSE IF x.amount < 0 THEN Negate(x) ELSE x

Order(x, y) ==
  IF x \in Infinite \/ y \in Infinite THEN
    IF x.tag = y.tag THEN 0
    ELSE IF x = Infinity THEN 1
    ELSE IF x = NegativeInfinity THEN -1
    ELSE IF y = Infinity THEN -1 ELSE 1
  ELSE IF BothMillis(x, y) THEN Cmp(x.amount, y.amount)
  ELSE Cmp(ToNanos(x), ToNanos(y))

Equivalent(x, y) ==
  IF x \in Infinite \/ y \in Infinite THEN x.tag = y.tag
  ELSE IF BothMillis(x, y) THEN x.amount = y.amount
  ELSE ToNanos(x) = ToNanos(y)

(* times, with an integer *)
Times(x, k) ==
  IF x \in Infinite THEN (IF k > 0 THEN x ELSE IF k < 0 THEN Negate(x) ELSE Zero)
  ELSE IF x.tag = "Millis" THEN Millis(x.amount * k) ELSE Nanos(x.amount * k)

(* divideTiesAwayFromZero, of times with a fraction and of the text parser *)
DivideAway(n, d) ==
  LET rounded == (Abs(n) \div d) + (IF (Abs(n) % d) * 2 >= d THEN 1 ELSE 0)
  IN  IF n < 0 THEN -rounded ELSE rounded

(* parts of the size of a duration; the sign is the one of the duration *)
Parts(n) ==
  LET a == Abs(n)
      ms == a \div 1000000
      sec == ms \div 1000
      min == sec \div 60
      hr == min \div 60
  IN  [days |-> hr \div 24, hours |-> hr % 24, minutes |-> min % 60, seconds |-> sec % 60,
       millis |-> ms % 1000, nanos |-> a % 1000000]

(* The components that formatIso writes.  Longer units first, each from what the longer one leaves. *)
Nano == 1000000000
IsoParts(n) ==
  LET a == Abs(n) IN
  [days |-> a \div (86400 * Nano), hours |-> (a % (86400 * Nano)) \div (3600 * Nano),
   minutes |-> (a % (3600 * Nano)) \div (60 * Nano), seconds |-> (a % (60 * Nano)) \div Nano,
   fraction |-> a % Nano]
(* What fromIso makes of the components *)
IsoTotal(p) ==
  p.days * (86400 * Nano) + p.hours * (3600 * Nano) + p.minutes * (60 * Nano) + p.seconds * Nano + p.fraction

HrTime(n) ==
  LET sign == IF n < 0 THEN -1 ELSE 1 IN
  [seconds |-> sign * (Abs(n) \div Nano), nanos |-> sign * (Abs(n) % Nano)]

-----------------------------------------------------------------------------
(* One call after another.  Durations.tla.ts makes the same calls to the source *)

Signed(S) == S \cup {-n : n \in S}
Finite == {Millis(n) : n \in Signed({m \in Amounts : m < 1000})} \cup {Nanos(n) : n \in Signed(Amounts)}
Operands == Finite \cup Infinite
(* Over a second, for the calls that split a duration *)
Long == {Millis(2001), Nanos(-2000000001)}

Calls ==
  [op : {"sum", "subtract", "order", "equals"}, self : Operands, that : Operands]
    \cup [op : {"negate", "abs"}, self : Operands]
    \cup [op : {"times"}, self : Operands, factor : Signed(Factors)]
    \cup [op : {"eighths"}, self : Finite, factor : Signed(Divisors)]
    \cup [op : {"parts", "hrtime"}, self : Finite \cup Long]

Answer(c) ==
  CASE c.op = "sum" -> [duration |-> Sum(c.self, c.that)]
    [] c.op = "subtract" -> [duration |-> Subtract(c.self, c.that)]
    [] c.op = "order" -> [order |-> Order(c.self, c.that)]
    [] c.op = "equals" -> [equal |-> Equivalent(c.self, c.that)]
    [] c.op = "negate" -> [duration |-> Negate(c.self)]
    [] c.op = "abs" -> [duration |-> AbsOf(c.self)]
    [] c.op = "times" -> [duration |-> Times(c.self, c.factor)]
    (* times with factor / 8 *)
    [] c.op = "eighths" -> [nanos |-> DivideAway(ToNanos(c.self) * c.factor, 8)]
    [] c.op = "parts" -> [parts |-> Parts(ToNanos(c.self))]
    [] c.op = "hrtime" -> [hrtime |-> HrTime(ToNanos(c.self))]

NoCall == [op |-> "none"]
Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

SumIsExact ==
  call.op = "sum" /\ call.self \notin Infinite /\ call.that \notin Infinite =>
    ToNanos(answer.duration) = ToNanos(call.self) + ToNanos(call.that)
SubtractIsExact ==
  call.op = "subtract" /\ call.self \notin Infinite /\ call.that \notin Infinite =>
    ToNanos(answer.duration) = ToNanos(call.self) - ToNanos(call.that)
OrderIsEquality == call.op = "order" => (answer.order = 0 <=> Equivalent(call.self, call.that))

IsNearestAway(n, d, r) ==
  /\ 2 * (n - r * d) <= d /\ 2 * (r * d - n) <= d
  /\ 2 * (n - r * d) = d \/ 2 * (r * d - n) = d => Abs(r * d) > Abs(n)
TimesRounds ==
  call.op = "eighths" => IsNearestAway(ToNanos(call.self) * call.factor, 8, answer.nanos)
=============================================================================
