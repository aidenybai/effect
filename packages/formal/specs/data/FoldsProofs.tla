---------------------------- MODULE FoldsProofs ----------------------------
(* Loops over a sequence, shared by the proofs of the other modules *)
EXTENDS Integers, Sequences, NaturalsInduction, TLAPS

(* The value of `out` after n steps of a loop over s, and after the loop *)
Folded(op(_, _), start, s) ==
  LET out[n \in Nat] == IF n = 0 THEN start ELSE op(out[n - 1], s[n])
  IN  out
Fold(op(_, _), start, s) == Folded(op, start, s)[Len(s)]

LEMMA FoldedDef ==
  ASSUME NEW op(_, _), NEW start, NEW s, NEW f,
         NatInductiveDefHypothesis(f, start, LAMBDA v, n : op(v, s[n]))
  PROVE  NatInductiveDefConclusion(f, start, LAMBDA v, n : op(v, s[n]))
  BY NatInductiveDef

LEMMA FoldedStep ==
  ASSUME NEW op(_, _), NEW start, NEW s
  PROVE  /\ Folded(op, start, s)[0] = start
         /\ \A n \in Nat : Folded(op, start, s)[n + 1] = op(Folded(op, start, s)[n], s[n + 1])
<1> DEFINE f == Folded(op, start, s)
<1>1. NatInductiveDefHypothesis(f, start, LAMBDA v, n : op(v, s[n]))
  BY DEF NatInductiveDefHypothesis, Folded
<1> HIDE DEF f
<1>2. NatInductiveDefConclusion(f, start, LAMBDA v, n : op(v, s[n]))
  BY <1>1, FoldedDef
<1>3. f = [n \in Nat |-> IF n = 0 THEN start ELSE op(f[n - 1], s[n])]
  BY <1>2 DEF NatInductiveDefConclusion
<1>4. ASSUME NEW n \in Nat PROVE f[n + 1] = op(f[n], s[n + 1])
  <2>1. n + 1 \in Nat /\ n + 1 # 0 /\ (n + 1) - 1 = n
    OBVIOUS
  <2> QED BY <1>3, <2>1
<1>5. f[0] = start
  BY <1>3
<1> QED BY <1>4, <1>5 DEF f

LEMMA FoldEmpty ==
  ASSUME NEW op(_, _), NEW start
  PROVE  Fold(op, start, <<>>) = start
BY FoldedStep, Len(<<>>) = 0, Isa DEF Fold

LEMMA FoldAppend ==
  ASSUME NEW op(_, _), NEW start, NEW A, NEW s \in Seq(A), NEW x \in A
  PROVE  Fold(op, start, Append(s, x)) = op(Fold(op, start, s), x)
<1> DEFINE f == Folded(op, start, s)
           g == Folded(op, start, Append(s, x))
           P(n) == n <= Len(s) => g[n] = f[n]
<1>1. /\ Len(s) \in Nat /\ Len(Append(s, x)) = Len(s) + 1
      /\ \A i \in 1..Len(s) : Append(s, x)[i] = s[i]
      /\ Append(s, x)[Len(s) + 1] = x
  OBVIOUS
<1>2. f[0] = start /\ \A n \in Nat : f[n + 1] = op(f[n], s[n + 1])
  BY FoldedStep, Isa
<1>3. g[0] = start /\ \A n \in Nat : g[n + 1] = op(g[n], Append(s, x)[n + 1])
  BY FoldedStep, Isa
<1> HIDE DEF f, g
<1>4. \A n \in Nat : P(n)
  <2>1. P(0)
    BY <1>2, <1>3
  <2>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
    <3> SUFFICES ASSUME n + 1 <= Len(s) PROVE g[n + 1] = f[n + 1]
      OBVIOUS
    <3>1. n + 1 \in 1..Len(s) /\ n <= Len(s)
      BY <1>1
    <3> QED BY <3>1, <1>1, <1>2, <1>3, <2>2
  <2> HIDE DEF P
  <2> QED BY <2>1, <2>2, NatInduction, Isa
<1>5. g[Len(s) + 1] = op(f[Len(s)], x)
  BY <1>1, <1>3, <1>4
<1> QED BY <1>1, <1>5 DEF Fold, f, g
=============================================================================
