---------------------------- MODULE IntegerRoot ----------------------------
(***************************************************************************)
(* rootFloor of BigInt.ts, which sqrt, nthRoot and Rational.nthRoot use:   *)
(* Newton's method on integers.  The source starts from a floating-point   *)
(* estimate; here it starts from any positive number, so that the result   *)
(* doesn't depend on how good the estimate is.                             *)
(***************************************************************************)
EXTENDS Integers, Powers

CONSTANTS Radicands, Degrees, Starts
ASSUME RadicandsPositive == Radicands \subseteq Nat \ {0}
ASSUME DegreesType == Degrees \subseteq Nat \ {0, 1}
ASSUME StartsPositive == Starts \subseteq Nat \ {0}

VARIABLES n, k, x, y

vars == <<n, k, x, y>>

Step(radicand, degree, r) ==
  ((degree - 1) * r + (radicand \div Pow(r, degree - 1))) \div degree

Init ==
  /\ n \in Radicands /\ k \in Degrees
  /\ \E start \in Starts : x = Step(n, k, start)
  /\ y = Step(n, k, x)

Next ==
  /\ y < x
  /\ x' = y
  /\ y' = Step(n, k, y)
  /\ UNCHANGED <<n, k>>

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

IsRoot(r, radicand, degree) == Pow(r, degree) <= radicand /\ radicand < Pow(r + 1, degree)

(* When the loop ends, x is the root rounded down *)
GivesRoot == y >= x => IsRoot(x, n, k)
NeverDividesByZero == x > 0
Terminates == <>(y >= x)
=============================================================================
