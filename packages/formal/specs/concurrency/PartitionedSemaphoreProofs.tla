--------------------- MODULE PartitionedSemaphoreProofs ---------------------
(* PartitionedSemaphore.tla for any number of permits, requests and groups. *)
EXTENDS PartitionedSemaphore, FiniteSetTheorems, TLAPS

Row(r, a, b) == {<<r, i>> : i \in a..b}

LEMMA RowSize ==
  ASSUME NEW r, NEW a \in Int, NEW b \in Int, a <= b + 1
  PROVE  IsFiniteSet(Row(r, a, b)) /\ Cardinality(Row(r, a, b)) = b - a + 1
<1> DEFINE f == [i \in a..b |-> <<r, i>>]
<1>1. f \in Bijection(a..b, Row(r, a, b))
  BY DEF Row, Bijection, Injection, Surjection, IsInjective
<1>2. IsFiniteSet(a..b) /\ Cardinality(a..b) = b - a + 1
  <2>1. IsFiniteSet(a..b) /\ Cardinality(a..b) = IF a > b THEN 0 ELSE b - a + 1
    BY FS_Interval
  <2> QED BY <2>1
<1> QED BY <1>1, <1>2, FS_Bijection DEF ExistsBijection

LEMMA GridFinite ==
  ASSUME NEW R, IsFiniteSet(R), NEW T \in SUBSET (R \X (1..Permits))
  PROVE  IsFiniteSet(T) /\ Cardinality(T) \in Nat
<1>1. IsFiniteSet(1..Permits)
  BY ConstantTypes, FS_Interval
<1>2. IsFiniteSet(R \X (1..Permits))
  BY <1>1, FS_Product
<1>3. IsFiniteSet(T)
  BY <1>2, FS_Subset
<1> QED BY <1>3, FS_CardinalityType

LEMMA DisjointSizes ==
  ASSUME NEW A, NEW B, IsFiniteSet(A), IsFiniteSet(B), A \cap B = {}
  PROVE  /\ IsFiniteSet(A \cup B)
         /\ Cardinality(A \cup B) = Cardinality(A) + Cardinality(B)
<1>1. IsFiniteSet(A \cup B)
      /\ Cardinality(A \cup B) = Cardinality(A) + Cardinality(B) - Cardinality(A \cap B)
  BY FS_Union
<1>2. Cardinality({}) = 0
  BY FS_EmptySet
<1>3. Cardinality(A) \in Nat /\ Cardinality(B) \in Nat
  BY FS_CardinalityType
<1> QED BY <1>1, <1>2, <1>3

(* What is true of the requests while `pool` permits are shared. *)
Sharing(W, H, g, pool) ==
  /\ pool \in Nat
  /\ IsFiniteSet(Requests) /\ Requests \subseteq Nat
  /\ need \in [Requests -> 1..Permits]
  /\ g \in [Requests -> 0..Permits]
  /\ DOMAIN group = Requests
  /\ W \subseteq Requests /\ H \subseteq Requests /\ W \cap H = {}
  /\ pool + Cardinality(Units(g)) = Permits
  /\ \A r \in H : g[r] = need[r]
  /\ \A r \in W : g[r] < need[r]
  /\ \A r \in Requests \ (W \cup H) : g[r] = 0
  /\ \A q, r \in W : g[q] > 0 /\ g[r] > 0 => q = r

LEMMA ShareKeepsInv ==
  ASSUME NEW W, NEW H, NEW g, NEW pool, Sharing(W, H, g, pool),
         Share(W, H, g, pool), UNCHANGED <<need, group>>
  PROVE  Inv'
<1>1. PICK S \in SUBSET W :
        LET rest == pool - Cardinality(Missing(S, g)) IN
        /\ rest >= 0
        /\ S # {} => \A q \in W \ S : g[q] = 0
        /\ waiting' = W \ S
        /\ holding' = H \cup S
        /\ \/ /\ S = W
              /\ free' = rest
              /\ got' = [q \in Requests |-> IF q \in S THEN need[q] ELSE g[q]]
           \/ \E p \in W \ S :
                /\ \A q \in W \ S : g[q] > 0 => q = p
                /\ rest < need[p] - g[p]
                /\ free' = 0
                /\ got' = [q \in Requests |->
                     IF q \in S THEN need[q] ELSE IF q = p THEN g[p] + rest ELSE g[q]]
  BY DEF Share
<1> DEFINE M == Missing(S, g)
           U == Units(g)
           rest == pool - Cardinality(M)
<1>0. /\ pool \in Nat /\ need \in [Requests -> 1..Permits] /\ g \in [Requests -> 0..Permits]
      /\ IsFiniteSet(Requests) /\ Requests' = Requests /\ need' = need
      /\ W \subseteq Requests /\ S \subseteq Requests
  BY <1>1 DEF Sharing, Requests
<1>2. IsFiniteSet(U) /\ Cardinality(U) \in Nat
  <2>1. U \in SUBSET (Requests \X (1..Permits))
    BY <1>0 DEF Units
  <2> QED BY <1>0, <2>1, GridFinite
<1>3. IsFiniteSet(M) /\ Cardinality(M) \in Nat
  <2>1. M \in SUBSET (Requests \X (1..Permits))
    BY <1>0 DEF Missing
  <2> QED BY <1>0, <2>1, GridFinite
<1>4. U \cap M = {}
  BY <1>0 DEF Units, Missing
<1>5. IsFiniteSet(U \cup M) /\ Cardinality(U \cup M) = Cardinality(U) + Cardinality(M)
  BY <1>2, <1>3, <1>4, DisjointSizes
<1>6. rest \in Nat /\ rest + Cardinality(U \cup M) = Permits
  BY <1>0, <1>1, <1>2, <1>3, <1>5 DEF Sharing
<1>7. CASE S = W /\ free' = rest /\ got' = [q \in Requests |-> IF q \in S THEN need[q] ELSE g[q]]
  <2>1. Units(got)' = U \cup M
    BY <1>0, <1>7 DEF Units, Missing, Sharing
  <2>2. Conserved'
    BY <1>6, <1>7, <2>1 DEF Conserved
  <2>3. TypeOK'
    <3> HIDE DEF rest
    <3>1. got' \in [Requests -> 0..Permits]
      BY <1>0, <1>7
    <3>2. need' \in [Requests' -> 1..Permits] /\ got' \in [Requests' -> 0..Permits]
      BY <1>0, <3>1
    <3>3. free' \in Nat /\ IsFiniteSet(Requests') /\ Requests' \subseteq Nat /\ DOMAIN group' = Requests'
      BY <1>0, <1>6, <1>7 DEF Sharing
    <3>4. waiting' \subseteq Requests' /\ holding' \subseteq Requests' /\ waiting' \cap holding' = {}
      BY <1>0, <1>1 DEF Sharing
    <3> QED BY <3>2, <3>3, <3>4 DEF TypeOK
  <2>4. HoldersHaveAll' /\ NobodyWaitsBesidePermits' /\ OnlyOneHasSome'
    BY <1>0, <1>1, <1>7 DEF HoldersHaveAll, NobodyWaitsBesidePermits, OnlyOneHasSome, Sharing
  <2> QED BY <2>2, <2>3, <2>4 DEF Inv
<1>8. ASSUME NEW p \in W \ S,
             \A q \in W \ S : g[q] > 0 => q = p,
             rest < need[p] - g[p],
             free' = 0,
             got' = [q \in Requests |->
               IF q \in S THEN need[q] ELSE IF q = p THEN g[p] + rest ELSE g[q]]
      PROVE  Inv'
  <2> DEFINE R == Row(p, g[p] + 1, g[p] + rest)
  <2>0. p \in Requests /\ g[p] \in 0..Permits /\ need[p] \in 1..Permits /\ g[p] + rest < need[p]
    BY <1>0, <1>6, <1>8
  <2>1. IsFiniteSet(R) /\ Cardinality(R) = rest
    <3> HIDE DEF rest
    <3> DEFINE a == g[p] + 1
               b == g[p] + rest
    <3>1. a \in Int /\ b \in Int /\ a <= b + 1 /\ b - a + 1 = rest
      BY <1>6, <2>0
    <3>2. R = Row(p, a, b)
      OBVIOUS
    <3> HIDE DEF a, b, R
    <3>3. IsFiniteSet(Row(p, a, b)) /\ Cardinality(Row(p, a, b)) = b - a + 1
      BY <3>1, RowSize
    <3> QED BY <3>1, <3>2, <3>3
  <2>2. (U \cup M) \cap R = {}
    BY <1>0, <1>6, <2>0 DEF Units, Missing, Row
  <2>3. Units(got)' = (U \cup M) \cup R
    <3> HIDE DEF rest
    <3>1. \A q \in Requests, i \in 1..Permits :
            <<q, i>> \in Units(got)' <=> i <= got'[q]
      BY <1>0, <1>8 DEF Units
    <3>2. \A q \in Requests, i \in 1..Permits :
            <<q, i>> \in (U \cup M) \cup R <=> i <= got'[q]
      <4> SUFFICES ASSUME NEW q \in Requests, NEW i \in 1..Permits
                   PROVE  <<q, i>> \in (U \cup M) \cup R <=> i <= got'[q]
        OBVIOUS
      <4>1. <<q, i>> \in U <=> i <= g[q]
        BY <1>0 DEF Units
      <4>2. <<q, i>> \in M <=> q \in S /\ g[q] < i /\ i <= need[q]
        BY <1>0 DEF Missing
      <4>3. <<q, i>> \in R <=> q = p /\ g[p] < i /\ i <= g[p] + rest
        BY <1>6, <2>0 DEF Row
      <4>4. g[q] \in Nat /\ need[q] \in Nat /\ (q \in S => g[q] < need[q])
        BY <1>0, <1>1 DEF Sharing
      <4> QED BY <1>6, <1>8, <2>0, <4>1, <4>2, <4>3, <4>4
    <3>3. Units(got)' \subseteq Requests \X (1..Permits)
      BY <1>8 DEF Units
    <3>4. (U \cup M) \cup R \subseteq Requests \X (1..Permits)
      <4>1. U \subseteq Requests \X (1..Permits) /\ M \subseteq Requests \X (1..Permits)
        BY <1>0 DEF Units, Missing
      <4>2. (g[p] + 1)..(g[p] + rest) \subseteq 1..Permits
        BY <1>6, <2>0, ConstantTypes
      <4>3. R \subseteq Requests \X (1..Permits)
        BY <2>0, <4>2 DEF Row
      <4> QED BY <4>1, <4>3
    <3> QED BY <3>1, <3>2, <3>3, <3>4
  <2>4. Cardinality((U \cup M) \cup R) = Cardinality(U \cup M) + rest
    BY <1>5, <2>1, <2>2, DisjointSizes
  <2>5. Conserved'
    BY <1>2, <1>3, <1>5, <1>6, <1>8, <2>3, <2>4 DEF Conserved
  <2>6. TypeOK'
    <3>1. got' \in [Requests -> 0..Permits]
      <4> HIDE DEF rest
      <4>1. g[p] + rest \in 0..Permits
        BY <1>6, <2>0, ConstantTypes
      <4>2. \A q \in Requests : need[q] \in 0..Permits /\ g[q] \in 0..Permits
        BY <1>0
      <4> QED BY <1>8, <4>1, <4>2
    <3> QED BY <1>0, <1>1, <1>8, <3>1 DEF TypeOK, Sharing, Requests
  <2>7. HoldersHaveAll'
    <3>1. \A r \in holding' : got'[r] = need[r]
      BY <1>0, <1>1, <1>8 DEF Sharing
    <3>2. \A r \in waiting' : got'[r] < need[r]
      BY <1>0, <1>1, <1>8, <2>0 DEF Sharing
    <3>3. \A r \in Requests \ (waiting' \cup holding') : got'[r] = 0
      BY <1>0, <1>1, <1>8 DEF Sharing
    <3> QED BY <1>0, <3>1, <3>2, <3>3 DEF HoldersHaveAll
  <2>8. NobodyWaitsBesidePermits' /\ OnlyOneHasSome'
    BY <1>0, <1>1, <1>8 DEF NobodyWaitsBesidePermits, OnlyOneHasSome, Sharing
  <2> QED BY <2>5, <2>6, <2>7, <2>8 DEF Inv
<1> QED BY <1>1, <1>7, <1>8

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. DOMAIN <<>> = {}
    OBVIOUS
  <2>2. IsFiniteSet({}) /\ Cardinality({}) = 0
    BY FS_EmptySet
  <2>3. Units(got) = {}
    BY <2>1 DEF Init, Units
  <2>4. TypeOK
    BY <2>1, <2>2, ConstantTypes DEF Init, TypeOK, Requests
  <2>5. Conserved
    BY <2>2, <2>3, ConstantTypes DEF Init, Conserved
  <2>6. HoldersHaveAll /\ NobodyWaitsBesidePermits /\ OnlyOneHasSome
    BY <2>1 DEF Init, HoldersHaveAll, NobodyWaitsBesidePermits, OnlyOneHasSome, Requests
  <2> QED BY <2>4, <2>5, <2>6 DEF Inv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>0. TypeOK /\ Conserved /\ HoldersHaveAll /\ NobodyWaitsBesidePermits /\ OnlyOneHasSome
    BY DEF Inv
  <2>u. IsFiniteSet(Units(got)) /\ Cardinality(Units(got)) \in Nat
    <3>1. Units(got) \in SUBSET (Requests \X (1..Permits))
      BY <2>0 DEF Units, TypeOK
    <3> QED BY <2>0, <3>1, GridFinite DEF TypeOK
  <2>1. ASSUME NEW n \in 1..Permits, NEW k, NEW r \in Nat, Take(r, n, k) PROVE Inv'
    <3> DEFINE m == IF n <= free THEN n ELSE free
    <3>1. /\ Requests' = Requests \cup {r} /\ r \notin Requests
          /\ need'[r] = n /\ \A q \in Requests : need'[q] = need[q]
          /\ DOMAIN group' = Requests \cup {r}
      BY <2>1 DEF Take, Requests
    <3>2. got' = [q \in Requests \cup {r} |-> IF q = r THEN m ELSE got[q]] /\ free' = free - m
      BY <2>0, <2>1 DEF Take, TypeOK
    <3>3. m \in 0..Permits /\ m <= free
      BY <2>0, <2>1, ConstantTypes DEF TypeOK
    <3> HIDE DEF m
    <3>4. Units(got)' = Units(got) \cup Row(r, 1, m) /\ Units(got) \cap Row(r, 1, m) = {}
      BY <2>0, <3>1, <3>2, <3>3, ConstantTypes DEF Units, Row, TypeOK
    <3>5. IsFiniteSet(Row(r, 1, m)) /\ Cardinality(Row(r, 1, m)) = m
      <4>1. IsFiniteSet(Row(r, 1, m)) /\ Cardinality(Row(r, 1, m)) = m - 1 + 1
        BY <3>3, RowSize
      <4> QED BY <3>3, <4>1
    <3>6. Cardinality(Units(got)') = Cardinality(Units(got)) + m
      BY <2>u, <3>4, <3>5, DisjointSizes
    <3>7. Conserved'
      BY <2>0, <2>u, <3>2, <3>3, <3>6 DEF Conserved, TypeOK
    <3>8. IsFiniteSet(Requests \cup {r})
      BY <2>0, FS_AddElement DEF TypeOK
    <3>9. need' \in [Requests' -> 1..Permits] /\ got' \in [Requests' -> 0..Permits]
      BY <2>0, <2>1, <3>1, <3>2, <3>3 DEF TypeOK, Take
    <3>10. TypeOK'
      BY <2>0, <2>1, <3>1, <3>2, <3>3, <3>8, <3>9 DEF TypeOK, Take
    <3>11. HoldersHaveAll' /\ NobodyWaitsBesidePermits' /\ OnlyOneHasSome'
      <4>1. CASE n <= free
        <5>1. waiting' = waiting /\ holding' = holding \cup {r} /\ m = n
          BY <2>1, <4>1 DEF Take, m
        <5>2. waiting = {}
          BY <2>0, <2>1, <4>1, ConstantTypes DEF NobodyWaitsBesidePermits
        <5> QED BY <2>0, <3>1, <3>2, <5>1, <5>2 DEF HoldersHaveAll, NobodyWaitsBesidePermits, OnlyOneHasSome, TypeOK
      <4>2. CASE ~(n <= free)
        <5>1. waiting' = waiting \cup {r} /\ holding' = holding /\ m = free /\ free' = 0
          BY <2>1, <4>2 DEF Take, m
        <5>2. free < n
          BY <2>0, <2>1, <4>2, ConstantTypes DEF TypeOK
        <5>3. HoldersHaveAll'
          BY <2>0, <3>1, <3>2, <5>1, <5>2 DEF HoldersHaveAll, TypeOK
        <5>4. OnlyOneHasSome'
          BY <2>0, <3>1, <3>2, <5>1 DEF OnlyOneHasSome, NobodyWaitsBesidePermits, TypeOK
        <5> QED BY <5>1, <5>3, <5>4 DEF NobodyWaitsBesidePermits
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>7, <3>10, <3>11 DEF Inv
  <2>2. ASSUME NEW r \in waiting \cup holding, GiveBack(r) PROVE Inv'
    <3> DEFINE g == [got EXCEPT ![r] = 0]
    <3>1. r \in Requests /\ got[r] \in 0..Permits
      BY <2>0 DEF TypeOK
    <3>2. Units(got) = Units(g) \cup Row(r, 1, got[r]) /\ Units(g) \cap Row(r, 1, got[r]) = {}
      BY <2>0, <3>1, ConstantTypes DEF Units, Row, TypeOK
    <3>3. IsFiniteSet(Row(r, 1, got[r])) /\ Cardinality(Row(r, 1, got[r])) = got[r]
      <4>1. IsFiniteSet(Row(r, 1, got[r])) /\ Cardinality(Row(r, 1, got[r])) = got[r] - 1 + 1
        BY <3>1, RowSize
      <4> QED BY <3>1, <4>1
    <3>4. IsFiniteSet(Units(g)) /\ Cardinality(Units(g)) \in Nat
      <4>1. Units(g) \in SUBSET (Requests \X (1..Permits))
        BY <2>0 DEF Units, TypeOK
      <4> QED BY <2>0, <4>1, GridFinite DEF TypeOK
    <3>5. Cardinality(Units(got)) = Cardinality(Units(g)) + got[r]
      BY <3>2, <3>3, <3>4, DisjointSizes
    <3>6. free + got[r] \in Nat /\ (free + got[r]) + Cardinality(Units(g)) = Permits
      BY <2>0, <3>1, <3>4, <3>5 DEF Conserved, TypeOK
    <3>7. g \in [Requests -> 0..Permits] /\ g[r] = 0 /\ \A q \in Requests : q # r => g[q] = got[q]
      BY <2>0, <3>1, ConstantTypes DEF TypeOK
    <3> HIDE DEF g
    <3>8. Sharing(waiting \ {r}, holding \ {r}, g, free + got[r])
      BY <2>0, <3>6, <3>7 DEF Sharing, TypeOK, HoldersHaveAll, OnlyOneHasSome
    <3>9. Share(waiting \ {r}, holding \ {r}, g, free + got[r]) /\ UNCHANGED <<need, group>>
      BY <2>2 DEF GiveBack, g
    <3> QED BY <3>8, <3>9, ShareKeepsInv
  <2>3. CASE UNCHANGED vars
    BY <2>0, <2>3 DEF vars, Inv, TypeOK, Conserved, HoldersHaveAll, NobodyWaitsBesidePermits, OnlyOneHasSome, Units, Requests
  <2>4. Cardinality(Requests) + 1 \in Nat
    BY <2>0, FS_CardinalityType DEF TypeOK
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

(* Somebody who waits always waits for a holder. *)
THEOREM DeadlockFree == Spec => []NoDeadlock
<1>1. Inv => NoDeadlock
  <2> SUFFICES ASSUME Inv, waiting # {}, holding = {} PROVE FALSE
    BY DEF NoDeadlock
  <2>0. TypeOK /\ Conserved /\ HoldersHaveAll /\ NobodyWaitsBesidePermits /\ OnlyOneHasSome
    BY DEF Inv
  <2>1. PICK r \in waiting : \A q \in waiting : got[q] > 0 => q = r
    BY <2>0 DEF OnlyOneHasSome
  <2>2. r \in Requests /\ got[r] \in 0..Permits /\ need[r] \in 1..Permits /\ got[r] < need[r]
    BY <2>0 DEF TypeOK, HoldersHaveAll
  <2>3. \A q \in Requests : q # r => got[q] = 0
    BY <2>0, <2>1 DEF TypeOK, HoldersHaveAll
  <2>4. Units(got) = Row(r, 1, got[r])
    <3>1. \A q \in Requests, i \in 1..Permits : i <= got[q] <=> q = r /\ i \in 1..got[r]
      BY <2>2, <2>3
    <3>2. 1..got[r] \subseteq 1..Permits
      BY <2>2, ConstantTypes
    <3>3. DOMAIN got = Requests
      BY <2>0 DEF TypeOK
    <3> QED BY <2>2, <3>1, <3>2, <3>3 DEF Units, Row
  <2>5. Cardinality(Units(got)) = got[r]
    <3>1. Cardinality(Row(r, 1, got[r])) = got[r] - 1 + 1
      BY <2>2, RowSize
    <3> QED BY <2>2, <2>4, <3>1
  <2> QED BY <2>0, <2>2, <2>5, ConstantTypes DEF Conserved, NobodyWaitsBesidePermits
<1> QED BY <1>1, Inductive, PTL
=============================================================================
