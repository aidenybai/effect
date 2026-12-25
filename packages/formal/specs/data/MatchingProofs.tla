--------------------------- MODULE MatchingProofs ---------------------------
EXTENDS Matching, Integers, FiniteSetTheorems, TLAPS

N == Len(self)
M == Len(that)
Types ==
  /\ self \in Seq(Classes) /\ that \in Seq(Classes) /\ hash \in [Classes -> Hashes]
  /\ i \in Nat /\ 1 <= i /\ i <= N + 1 /\ rest \subseteq 1..M /\ partner \in [1..(i - 1) -> 1..M]
Paired ==
  /\ \A k, l \in 1..(i - 1) : partner[k] = partner[l] => k = l
  /\ \A k \in 1..(i - 1) : that[partner[k]] = self[k]
  /\ \A j \in 1..M : j \in rest <=> \A k \in 1..(i - 1) : partner[k] # j
Inv == Types /\ Paired /\ AnswersRight

LEMMA ListsAreSequences == \A s \in Lists : s \in Seq(Classes)
  BY ConstantsNat DEF Lists

LEMMA Intervals == \A n \in Nat : IsFiniteSet(1..n)
  BY FS_Interval

(* All of self has partners *)
LEMMA AtTheEnd ==
  ASSUME Types, Paired, i > N
  PROVE  rest = {} <=> SameItems
<1>1. N \in Nat /\ M \in Nat /\ i = N + 1 /\ i - 1 = N
  BY DEF Types, N, M
<1>2. partner \in [1..N -> 1..M]
  BY <1>1 DEF Types
<1>3. ASSUME rest = {} PROVE SameItems
  <2>1. \A j \in 1..M : \E k \in 1..N : partner[k] = j
    BY <1>1, <1>3 DEF Paired
  <2>2. /\ \A k, l \in 1..N : partner[k] = partner[l] => k = l
        /\ \A k \in 1..N : that[partner[k]] = self[k]
    BY <1>1 DEF Paired
  <2> QED BY <1>2, <2>1, <2>2 DEF SameItems, N, M
<1>4. ASSUME SameItems PROVE rest = {}
  <2>1. PICK g \in [1..N -> 1..M] : /\ \A k, l \in 1..N : g[k] = g[l] => k = l
                                    /\ \A j \in 1..M : \E k \in 1..N : g[k] = j
    BY <1>4 DEF SameItems, N, M
  <2>2. g \in Injection(1..N, 1..M) /\ g \in Surjection(1..N, 1..M)
    BY <2>1 DEF Injection, Surjection, IsInjective
  <2>3. partner \in Injection(1..N, 1..M)
    BY <1>1, <1>2 DEF Paired, Injection, IsInjective
  <2>4. Cardinality(1..N) = Cardinality(1..M)
    BY <1>1, <2>2, Intervals, FS_Injection
  <2>5. partner \in Surjection(1..N, 1..M)
    BY <1>1, <2>3, <2>4, Intervals, FS_Injection
  <2>6. \A j \in 1..M : \E k \in 1..N : partner[k] = j
    BY <2>5 DEF Surjection
  <2> QED BY <1>1, <2>6 DEF Paired, Types
<1> QED BY <1>3, <1>4

(* An item has no partner left, so self has more of its class than that *)
LEMMA WithoutPartner ==
  ASSUME Types, Paired, i <= N, \A j \in rest : that[j] # self[i], SameItems
  PROVE  FALSE
<1> DEFINE c == self[i]  K == {k \in 1..N : self[k] = c}  J == {j \in 1..M : that[j] = c}
           P == {k \in 1..(i - 1) : self[k] = c}
<1>1. N \in Nat /\ M \in Nat /\ i \in 1..N /\ i - 1 \in Nat /\ 1..(i - 1) \subseteq 1..N
  BY DEF Types, N, M
<1>2. K \subseteq 1..N /\ J \subseteq 1..M /\ P \subseteq K /\ i \in K /\ i \notin P
  BY <1>1
<1>3. IsFiniteSet(K) /\ IsFiniteSet(J) /\ IsFiniteSet(P)
  <2>1. IsFiniteSet(1..N) /\ IsFiniteSet(1..M)
    BY <1>1, Intervals
  <2>2. IsFiniteSet(K)
    BY <1>2, <2>1, FS_Subset
  <2> QED BY <1>2, <2>1, <2>2, FS_Subset
<1>4. PICK g \in [1..N -> 1..M] : /\ \A k, l \in 1..N : g[k] = g[l] => k = l
                                  /\ \A j \in 1..M : \E k \in 1..N : g[k] = j
                                  /\ \A k \in 1..N : that[g[k]] = self[k]
  BY DEF SameItems, N, M
<1>5. Cardinality(K) = Cardinality(J)
  <2> DEFINE h == [k \in K |-> g[k]]
  <2>1. h \in [K -> J]
    BY <1>2, <1>4
  <2>2. \A k, l \in K : h[k] = h[l] => k = l
    BY <1>2, <1>4
  <2>3. \A j \in J : \E k \in K : h[k] = j
    <3> SUFFICES ASSUME NEW j \in J PROVE \E k \in K : h[k] = j
      OBVIOUS
    <3>1. PICK k \in 1..N : g[k] = j
      BY <1>4
    <3>2. self[k] = c
      BY <1>4, <3>1
    <3> QED BY <3>1, <3>2
  <2>4. h \in Injection(K, J) /\ h \in Surjection(K, J)
    BY <2>1, <2>2, <2>3 DEF Injection, Surjection, IsInjective
  <2> QED BY <1>3, <2>4, FS_Injection
<1>6. Cardinality(P) = Cardinality(J)
  <2> DEFINE h == [k \in P |-> partner[k]]
  <2>1. partner \in [1..(i - 1) -> 1..M]
    BY DEF Types
  <2>2. h \in [P -> J]
    BY <2>1 DEF Paired
  <2>3. \A k, l \in P : h[k] = h[l] => k = l
    BY DEF Paired
  <2>4. \A j \in J : \E k \in P : h[k] = j
    <3> SUFFICES ASSUME NEW j \in J PROVE \E k \in P : h[k] = j
      OBVIOUS
    <3>1. j \in 1..M /\ that[j] = c /\ j \notin rest
      OBVIOUS
    <3>2. PICK k \in 1..(i - 1) : partner[k] = j
      BY <3>1 DEF Paired
    <3>3. self[k] = c
      BY <3>1, <3>2 DEF Paired
    <3> QED BY <3>2, <3>3
  <2>5. h \in Injection(P, J) /\ h \in Surjection(P, J)
    BY <2>2, <2>3, <2>4 DEF Injection, Surjection, IsInjective
  <2> QED BY <1>3, <2>5, FS_Injection
<1> HIDE DEF K, J, P
<1>7. P = K
  BY <1>2, <1>3, <1>5, <1>6, FS_Subset
<1> QED BY <1>2, <1>7

LEMMA Step ==
  ASSUME Inv, Next
  PROVE  Inv'
<1>1. CASE i > N
  <2>1. rest = {} <=> SameItems
    BY <1>1, AtTheEnd DEF Inv
  <2>2. UNCHANGED <<self, that, hash, i, rest, partner>> /\ answer' = (IF rest = {} THEN "equal" ELSE "different")
    BY <1>1 DEF Next, N
  <2> QED BY <2>1, <2>2 DEF Inv, Types, Paired, AnswersRight, SameItems, N, M
<1>2. CASE i <= N /\ ~\E j \in rest : Matches(j)
  <2>1. \A j \in rest : that[j] # self[i]
    BY <1>2 DEF Matches
  <2>2. ~SameItems
    BY <1>2, <2>1, WithoutPartner DEF Inv
  <2>3. ~(i > Len(self))
    BY <1>2 DEF Inv, Types, N
  <2>4. UNCHANGED <<self, that, hash, i, rest, partner>> /\ answer' = "different"
    BY <1>2, <2>3 DEF Next
  <2> QED BY <2>2, <2>4 DEF Inv, Types, Paired, AnswersRight, SameItems, N, M
<1>3. CASE i <= N /\ \E j \in rest : Matches(j)
  <2>1. ~(i > Len(self))
    BY <1>3 DEF Inv, Types, N
  <2>2. PICK j \in rest : /\ Matches(j) /\ rest' = rest \ {j}
                          /\ partner' = [k \in 1..i |-> IF k < i THEN partner[k] ELSE j]
    BY <1>3, <2>1 DEF Next
  <2>3. i' = i + 1 /\ UNCHANGED <<self, that, hash, answer>> /\ answer = "none"
    BY <1>3, <2>1 DEF Next
  <2>4. /\ i \in Nat /\ 1 <= i /\ i' - 1 = i /\ N \in Nat /\ N' = N /\ M' = M /\ i' <= N' + 1
        /\ \A k \in 1..i : k < i => k \in 1..(i - 1)
        /\ \A k \in 1..(i - 1) : k \in 1..i /\ k < i
        /\ i \in 1..i /\ ~(i < i) /\ \A k \in 1..i : k < i \/ k = i
    BY <1>3, <2>3 DEF Inv, Types, N, M
  <2>5. j \in 1..M /\ that[j] = self[i] /\ \A k \in 1..(i - 1) : partner[k] # j
    BY <2>2 DEF Inv, Types, Paired, Matches
  <2>6. partner' \in [1..i -> 1..M]
    BY <2>2, <2>4, <2>5 DEF Inv, Types
  <2>7. /\ \A k \in 1..(i - 1) : partner'[k] = partner[k]
        /\ partner'[i] = j
    BY <2>2, <2>4
  <2>8. \A k, l \in 1..i : partner'[k] = partner'[l] => k = l
    BY <2>4, <2>5, <2>7 DEF Inv, Paired
  <2>9. \A k \in 1..i : that[partner'[k]] = self[k]
    BY <2>4, <2>5, <2>7 DEF Inv, Paired
  <2>10. \A m \in 1..M : m \in rest' <=> \A k \in 1..i : partner'[k] # m
    BY <2>2, <2>4, <2>5, <2>7 DEF Inv, Paired
  <2>11. Types'
    BY <2>2, <2>3, <2>4, <2>6 DEF Inv, Types
  <2>12. Paired'
    BY <2>3, <2>4, <2>8, <2>9, <2>10 DEF Paired
  <2>13. AnswersRight'
    BY <2>3 DEF AnswersRight
  <2> QED BY <2>11, <2>12, <2>13 DEF Inv
<1>4. i > N \/ i <= N
  BY DEF Inv, Types, N
<1> QED BY <1>1, <1>2, <1>3, <1>4

THEOREM Safe == Spec => []AnswersRight
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. self \in Seq(Classes) /\ that \in Seq(Classes) /\ N \in Nat /\ M \in Nat
    BY ListsAreSequences DEF Init, N, M
  <2>2. 1..(i - 1) = {} /\ i = 1
    BY DEF Init
  <2>3. partner \in [1..(i - 1) -> 1..M]
    BY <2>2 DEF Init
  <2> QED BY <2>1, <2>2, <2>3 DEF Init, Inv, Types, Paired, AnswersRight, M
<1>2. Inv /\ [Next]_vars => Inv'
  <2>1. Inv /\ UNCHANGED vars => Inv'
    BY DEF Inv, Types, Paired, AnswersRight, SameItems, N, M, vars
  <2> QED BY <2>1, Step
<1>3. Inv => AnswersRight
  BY DEF Inv
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
=============================================================================
