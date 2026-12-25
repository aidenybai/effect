------------------------------- MODULE Powers -------------------------------
(* b ** e, as BigInt computes it for a natural exponent *)
EXTENDS Integers

Pow(b, e) ==
  LET p[i \in Nat] == IF i = 0 THEN 1 ELSE p[i - 1] * b
  IN  p[e]
=============================================================================
