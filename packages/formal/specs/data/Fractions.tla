----------------------------- MODULE Fractions -----------------------------
(***************************************************************************)
(* The field operations and the order of Rational.ts.  The source divides  *)
(* by common factors before it multiplies, and never reduces the result:   *)
(* the proofs show that every result is in lowest terms all the same.      *)
(* Euclid.tla has the loop that computes the greatest common divisor.      *)
(***************************************************************************)
EXTENDS Integers, Powers

CONSTANTS Magnitudes, Exponents
ASSUME ConstantsNat == Magnitudes \subseteq Nat /\ Exponents \subseteq Nat

VARIABLES call, answer

Abs(n) == IF n < 0 THEN -n ELSE n
Quot(n, d) == IF n < 0 THEN -((-n) \div d) ELSE n \div d

IsGcd(g, m, n) ==
  /\ m % g = 0 /\ n % g = 0
  /\ \A c \in 1..(Abs(m) + Abs(n)) : m % c = 0 /\ n % c = 0 => g % c = 0
Gcd(m, n) == CHOOSE g \in 1..(Abs(m) + Abs(n)) : IsGcd(g, m, n)

Fraction(n, d) == [n |-> n, d |-> d]

-----------------------------------------------------------------------------
(* Rational.ts *)

Reduce(n, d) ==
  LET s == IF d < 0 THEN -n ELSE n
      t == IF d < 0 THEN -d ELSE d
      g == Gcd(s, t)
  IN  Fraction(Quot(s, g), Quot(t, g))

SumCoprime(n1, d1, n2, d2) ==
  LET g == Gcd(d1, d2) IN
  IF g = 1 THEN Fraction(n1 * d2 + n2 * d1, d1 * d2)
  ELSE LET t == n1 * Quot(d2, g) + n2 * Quot(d1, g)
           e == Gcd(t, g)
       IN  Fraction(Quot(t, e), Quot(d1, g) * Quot(d2, e))

MultiplyCoprime(n1, d1, n2, d2) ==
  LET g1 == Gcd(n1, d2)
      g2 == Gcd(n2, d1)
  IN  Fraction(Quot(n1, g1) * Quot(n2, g2), Quot(d1, g2) * Quot(d2, g1))

Sum(p, q) == SumCoprime(p.n, p.d, q.n, q.d)
Subtract(p, q) == SumCoprime(p.n, p.d, -q.n, q.d)
Multiply(p, q) == MultiplyCoprime(p.n, p.d, q.n, q.d)
Divide(p, q) ==
  IF q.n < 0 THEN MultiplyCoprime(p.n, p.d, -q.d, -q.n) ELSE MultiplyCoprime(p.n, p.d, q.d, q.n)
Negate(p) == Fraction(-p.n, p.d)
Compare(p, q) == IF p.n * q.d < q.n * p.d THEN -1 ELSE IF p.n * q.d > q.n * p.d THEN 1 ELSE 0

PowerOf(p, e) == Fraction(Pow(p.n, e), Pow(p.d, e))
(* The power to -e, with e > 0 and p # 0 *)
InversePowerOf(p, e) ==
  IF Pow(p.n, e) < 0 THEN Fraction(-Pow(p.d, e), -Pow(p.n, e)) ELSE Fraction(Pow(p.d, e), Pow(p.n, e))

-----------------------------------------------------------------------------
(* Lowest terms, and equality of the numbers *)

Combine(m, n) == \E x, y \in Int : m * x + n * y = 1
IsLowest(p) == p.n \in Int /\ p.d \in Int /\ p.d > 0 /\ p = Fraction(p.n, p.d) /\ Combine(p.n, p.d)
Same(p, n, d) == p.n * d = n * p.d

-----------------------------------------------------------------------------
(* One call after another.  Fractions.tla.ts makes the same calls to the source *)

Integer == Magnitudes \cup {-n : n \in Magnitudes}
Operands == {p \in [n : Integer, d : Magnitudes \ {0}] : Gcd(p.n, p.d) = 1}

Calls ==
  [op : {"make"}, numerator : Integer, denominator : Integer \ {0}]
    \cup [op : {"sum", "subtract", "multiply", "divide", "compare"}, self : Operands, that : Operands]
    \cup [op : {"power", "inverse"}, self : Operands, exponent : Exponents \ {0}]
    \cup [op : {"negate"}, self : Operands]

Answer(c) ==
  CASE c.op = "make" -> [fraction |-> Reduce(c.numerator, c.denominator)]
    [] c.op = "sum" -> [fraction |-> Sum(c.self, c.that)]
    [] c.op = "subtract" -> [fraction |-> Subtract(c.self, c.that)]
    [] c.op = "multiply" -> [fraction |-> Multiply(c.self, c.that)]
    [] c.op = "divide" -> IF c.that.n = 0 THEN [none |-> TRUE] ELSE [fraction |-> Divide(c.self, c.that)]
    [] c.op = "compare" -> [order |-> Compare(c.self, c.that)]
    [] c.op = "power" -> [fraction |-> PowerOf(c.self, c.exponent)]
    [] c.op = "inverse" -> IF c.self.n = 0 THEN [none |-> TRUE] ELSE [fraction |-> InversePowerOf(c.self, c.exponent)]
    [] c.op = "negate" -> [fraction |-> Negate(c.self)]

NoCall == [op |-> "none"]
Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

IsReduced ==
  "fraction" \in DOMAIN answer => answer.fraction.d > 0 /\ Gcd(answer.fraction.n, answer.fraction.d) = 1
SumIsExact ==
  call.op = "sum" =>
    Same(answer.fraction, call.self.n * call.that.d + call.that.n * call.self.d, call.self.d * call.that.d)
MultiplyIsExact ==
  call.op = "multiply" => Same(answer.fraction, call.self.n * call.that.n, call.self.d * call.that.d)
=============================================================================
