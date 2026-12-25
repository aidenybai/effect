------------------------------- MODULE Euclid -------------------------------
(***************************************************************************)
(* The loop of BigInt.gcd, which Rational uses as well.  The remainder is  *)
(* the one of JavaScript: it has the sign of the dividend.                 *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Magnitudes
ASSUME MagnitudesNat == Magnitudes \subseteq Nat

(* A .cfg can't hold a negative number *)
Inputs == Magnitudes \cup {-n : n \in Magnitudes}

VARIABLES a, b, self, that

vars == <<a, b, self, that>>

Abs(n) == IF n < 0 THEN -n ELSE n

(* Truncated division of any two integers with d # 0 *)
Quot(n, d) == IF (n < 0) = (d < 0) THEN Abs(n) \div Abs(d) ELSE -(Abs(n) \div Abs(d))
Rem(n, d) == n - Quot(n, d) * d

Divides(d, n) == \E q \in Int : n = d * q

IsGcd(g, m, n) ==
  /\ g \in Nat /\ Divides(g, m) /\ Divides(g, n)
  /\ \A d \in Int : Divides(d, m) /\ Divides(d, n) => Divides(d, g)

(* lcm: abs((self * that) / gcd(self, that)) *)
Lcm(m, n, g) == IF m = 0 \/ n = 0 THEN 0 ELSE Abs(Quot(m * n, g))

IsLcm(l, m, n) ==
  /\ l \in Nat /\ Divides(m, l) /\ Divides(n, l)
  /\ \A k \in Int : Divides(m, k) /\ Divides(n, k) => Divides(l, k)

-----------------------------------------------------------------------------

Init == a \in Inputs /\ b \in Inputs /\ self = a /\ that = b

Next ==
  /\ that # 0
  /\ self' = that
  /\ that' = Rem(self, that)
  /\ UNCHANGED <<a, b>>

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

Result == Abs(self)

(* The loop keeps the common divisors, and both numbers are combinations of a and b *)
KeepsDivisors ==
  \A d \in Int : (Divides(d, self) /\ Divides(d, that)) <=> (Divides(d, a) /\ Divides(d, b))
IsCombination ==
  /\ \E x, y \in Int : self = a * x + b * y
  /\ \E x, y \in Int : that = a * x + b * y

GivesGcd == that = 0 => IsGcd(Result, a, b)
GivesLcm == that = 0 => IsLcm(Lcm(a, b, Result), a, b)
Terminates == <>(that = 0)

(* The same, for the model checker: its divisors are bounded *)
Bound == 40
SmallDivides(d, n) == \E q \in -Bound..Bound : n = d * q
SmallGivesGcd ==
  that = 0 =>
    /\ SmallDivides(Result, a) /\ SmallDivides(Result, b)
    /\ \A d \in 1..Bound : SmallDivides(d, a) /\ SmallDivides(d, b) => SmallDivides(d, Result)
SmallGivesLcm ==
  that = 0 /\ a # 0 /\ b # 0 =>
    LET l == Lcm(a, b, Result) IN
    /\ l % Abs(a) = 0 /\ l % Abs(b) = 0 /\ l > 0
    /\ \A k \in 1..(l - 1) : k % Abs(a) # 0 \/ k % Abs(b) # 0
=============================================================================
