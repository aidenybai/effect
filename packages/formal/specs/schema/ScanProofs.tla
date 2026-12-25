----------------------------- MODULE ScanProofs -----------------------------
EXTENDS Scan, NaturalsInduction, TLAPS

LEMMA ScanStatesDef ==
  ASSUME NEW p, NEW t
  PROVE  /\ ScanStates(p, t)[0] = p
         /\ \A n \in Nat : ScanStates(p, t)[n + 1] = Step(ScanStates(p, t)[n], t[n + 1])
<1> DEFINE Def(v, n) == Step(v, t[n])
           f[n \in Nat] == IF n = 0 THEN p ELSE Def(f[n - 1], n)
<1>1. NatInductiveDefConclusion(f, p, Def)
  <2>1. NatInductiveDefHypothesis(f, p, Def)
    BY Zenon DEF NatInductiveDefHypothesis
  <2> QED BY <2>1, NatInductiveDef, Zenon
<1>2. f = ScanStates(p, t)
  BY DEF ScanStates
<1> HIDE DEF f
<1>3. f = [n \in Nat |-> IF n = 0 THEN p ELSE Step(f[n - 1], t[n])]
  BY <1>1 DEF NatInductiveDefConclusion
<1>4. f[0] = p
  BY <1>3
<1>5. ASSUME NEW n \in Nat PROVE f[n + 1] = Step(f[n], t[n + 1])
  BY <1>3, n + 1 \in Nat, n + 1 # 0, (n + 1) - 1 = n
<1> QED BY <1>2, <1>4, <1>5

THEOREM ScanEmpty ==
  ASSUME NEW p PROVE Scan(p, <<>>) = p
BY ScanStatesDef DEF Scan

(* A longer text does not change the states on the way. *)
LEMMA ScanStatesPrefix ==
  ASSUME NEW p, NEW S, NEW a \in Seq(S), NEW b \in Seq(S)
  PROVE  \A n \in Nat : n <= Len(a) => ScanStates(p, a \o b)[n] = ScanStates(p, a)[n]
<1> DEFINE P(n) == n <= Len(a) => ScanStates(p, a \o b)[n] = ScanStates(p, a)[n]
<1>1. P(0)
  BY ScanStatesDef
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2> SUFFICES ASSUME n + 1 <= Len(a)
               PROVE  ScanStates(p, a \o b)[n + 1] = ScanStates(p, a)[n + 1]
    OBVIOUS
  <2>1. (a \o b)[n + 1] = a[n + 1]
    BY n + 1 \in 1..Len(a)
  <2>2. ScanStates(p, a \o b)[n] = ScanStates(p, a)[n]
    BY <1>2
  <2>3. ScanStates(p, a \o b)[n + 1] = Step(ScanStates(p, a \o b)[n], (a \o b)[n + 1])
    BY ScanStatesDef
  <2>4. ScanStates(p, a)[n + 1] = Step(ScanStates(p, a)[n], a[n + 1])
    BY ScanStatesDef
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

(* The second part of a text continues from where the first part ended. *)
LEMMA ScanStatesRest ==
  ASSUME NEW p, NEW S, NEW a \in Seq(S), NEW b \in Seq(S)
  PROVE  \A n \in Nat : n <= Len(b) =>
           ScanStates(p, a \o b)[Len(a) + n] = ScanStates(Scan(p, a), b)[n]
<1> DEFINE q == Scan(p, a)
           P(n) == n <= Len(b) => ScanStates(p, a \o b)[Len(a) + n] = ScanStates(q, b)[n]
<1>1. P(0)
  <2>1. ScanStates(p, a \o b)[Len(a)] = ScanStates(p, a)[Len(a)]
    <3>1. Len(a) \in Nat /\ Len(a) <= Len(a)
      OBVIOUS
    <3>2. \A n \in Nat : n <= Len(a) => ScanStates(p, a \o b)[n] = ScanStates(p, a)[n]
      BY ScanStatesPrefix
    <3> QED BY <3>1, <3>2
  <2>2. ScanStates(q, b)[0] = q
    BY ScanStatesDef
  <2> QED BY <2>1, <2>2, Len(a) + 0 = Len(a) DEF Scan
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2> SUFFICES ASSUME n + 1 <= Len(b)
               PROVE  ScanStates(p, a \o b)[Len(a) + (n + 1)] = ScanStates(q, b)[n + 1]
    OBVIOUS
  <2> DEFINE m == Len(a) + n
  <2>0. m \in Nat /\ Len(a) + (n + 1) = m + 1
    OBVIOUS
  <2>1. (a \o b)[m + 1] = b[n + 1]
    BY m + 1 \in 1..(Len(a) + Len(b)), m + 1 > Len(a), (m + 1) - Len(a) = n + 1
  <2>2. ScanStates(p, a \o b)[m] = ScanStates(q, b)[n]
    BY <1>2
  <2> HIDE DEF m, q
  <2>3. ScanStates(p, a \o b)[m + 1] = Step(ScanStates(p, a \o b)[m], (a \o b)[m + 1])
    BY ScanStatesDef, <2>0
  <2>4. ScanStates(q, b)[n + 1] = Step(ScanStates(q, b)[n], b[n + 1])
    BY ScanStatesDef
  <2> QED BY <2>0, <2>1, <2>2, <2>3, <2>4
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

THEOREM ScanAppend ==
  ASSUME NEW p, NEW S, NEW a \in Seq(S), NEW b \in Seq(S)
  PROVE  Scan(p, a \o b) = Scan(Scan(p, a), b)
<1>1. Len(b) \in Nat /\ Len(a \o b) = Len(a) + Len(b)
  OBVIOUS
<1>2. ScanStates(p, a \o b)[Len(a) + Len(b)] = ScanStates(Scan(p, a), b)[Len(b)]
  <2>1. Len(b) <= Len(b)
    OBVIOUS
  <2>2. \A n \in Nat : n <= Len(b) =>
          ScanStates(p, a \o b)[Len(a) + n] = ScanStates(Scan(p, a), b)[n]
    BY ScanStatesRest
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>1, <1>2 DEF Scan

(* An invariant of the steps is one of the scan. *)
THEOREM ScanInvariant ==
  ASSUME NEW p, NEW S, NEW t \in Seq(S), NEW States, p \in States,
         \A q \in States, c \in S : Step(q, c) \in States
  PROVE  Scan(p, t) \in States
<1> DEFINE P(n) == n <= Len(t) => ScanStates(p, t)[n] \in States
<1>1. P(0)
  BY ScanStatesDef
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2> SUFFICES ASSUME n + 1 <= Len(t) PROVE ScanStates(p, t)[n + 1] \in States
    OBVIOUS
  <2>1. t[n + 1] \in S
    BY n + 1 \in 1..Len(t)
  <2>2. ScanStates(p, t)[n] \in States
    BY <1>2
  <2>3. Step(ScanStates(p, t)[n], t[n + 1]) \in States
    BY <2>1, <2>2
  <2>4. ScanStates(p, t)[n + 1] = Step(ScanStates(p, t)[n], t[n + 1])
    BY ScanStatesDef
  <2> QED BY <2>3, <2>4
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3, Len(t) \in Nat DEF P, Scan
=============================================================================
