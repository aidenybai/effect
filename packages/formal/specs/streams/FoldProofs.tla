------------------------------ MODULE FoldProofs ------------------------------
(***************************************************************************)
(* The recursion of Fold is well defined.  The lemma has a module of its   *)
(* own because Zenon doesn't find the proof with SequenceTheorems in scope. *)
(***************************************************************************)
EXTENDS Chunks, NaturalsInduction, TLAPS

Run(f, s, xs) ==
  CHOOSE r : r = [n \in Nat |-> IF n = 0 THEN s ELSE f[<<r[n - 1], xs[n]>>]]

LEMMA RunDef ==
  ASSUME NEW f, NEW s, NEW xs
  PROVE  Run(f, s, xs) =
           [n \in Nat |-> IF n = 0 THEN s ELSE f[<<Run(f, s, xs)[n - 1], xs[n]>>]]
<1> DEFINE Def(v, n) == f[<<v, xs[n]>>]
           r == Run(f, s, xs)
<1>1. NatInductiveDefHypothesis(r, s, Def)
  BY DEF NatInductiveDefHypothesis, Run
<1>2. NatInductiveDefConclusion(r, s, Def)
  BY <1>1, NatInductiveDef, Zenon
<1> QED BY <1>2 DEF NatInductiveDefConclusion

LEMMA FoldRun ==
  ASSUME NEW f, NEW s, NEW xs
  PROVE  Fold(f, s, xs) = Run(f, s, xs)[Len(xs)]
BY DEF Fold, Run

===============================================================================
