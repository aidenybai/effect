---------------------- MODULE SemaphoreRequestsProofs -----------------------
(* SemaphoreRequests.tla for any number of permits and requests of any size. *)
EXTENDS SemaphoreRequests, FiniteSetTheorems, TLAPS

LEMMA UnitsFinite ==
  ASSUME NEW R, IsFiniteSet(R)
  PROVE  IsFiniteSet(Units(R)) /\ Cardinality(Units(R)) \in Nat
<1>1. IsFiniteSet(1..MaxNeed)
  BY ConstantTypes, FS_Interval
<1>2. IsFiniteSet(R \X (1..MaxNeed))
  BY <1>1, FS_Product
<1>3. Units(R) \in SUBSET (R \X (1..MaxNeed))
  BY DEF Units
<1>4. IsFiniteSet(Units(R))
  BY <1>2, <1>3, FS_Subset
<1> QED BY <1>4, FS_CardinalityType

LEMMA UnitsAdd ==
  ASSUME NEW R, NEW S, IsFiniteSet(R), IsFiniteSet(S), R \cap S = {}
  PROVE  Cardinality(Units(R \cup S)) = Cardinality(Units(R)) + Cardinality(Units(S))
<1>1. Units(R \cup S) = Units(R) \cup Units(S) /\ Units(R) \cap Units(S) = {}
  BY DEF Units
<1>2. IsFiniteSet(Units(R)) /\ IsFiniteSet(Units(S))
  BY UnitsFinite
<1>3. Cardinality(Units(R) \cup Units(S))
        = Cardinality(Units(R)) + Cardinality(Units(S)) - Cardinality(Units(R) \cap Units(S))
  BY <1>2, FS_Union
<1>4. Cardinality({}) = 0
  BY FS_EmptySet
<1>5. Cardinality(Units(R)) \in Nat /\ Cardinality(Units(S)) \in Nat
  BY UnitsFinite
<1> QED BY <1>1, <1>3, <1>4, <1>5

LEMMA UnitsOfOne ==
  ASSUME NEW r, need[r] \in 0..MaxNeed
  PROVE  Cardinality(Units({r})) = need[r]
<1> DEFINE f == [i \in 1..need[r] |-> <<r, i>>]
<1>1. Units({r}) = {<<r, i>> : i \in 1..need[r]}
  BY ConstantTypes DEF Units
<1>2. f \in Bijection(1..need[r], Units({r}))
  BY <1>1 DEF Bijection, Injection, Surjection, IsInjective
<1>3. IsFiniteSet(1..need[r]) /\ Cardinality(1..need[r]) = need[r]
  BY FS_Interval
<1> QED BY <1>2, <1>3, FS_Bijection DEF ExistsBijection

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. DOMAIN <<>> = {}
    OBVIOUS
  <2>2. IsFiniteSet({}) /\ Cardinality({}) = 0
    BY FS_EmptySet
  <2>3. Units({}) = {}
    BY DEF Units
  <2>4. TypeOK
    BY <2>1, <2>2, ConstantTypes DEF Init, TypeOK, Requests
  <2>5. CountsHolders /\ NobodyOverlooked
    BY <2>2, <2>3 DEF Init, CountsHolders, NobodyOverlooked, SomeoneFits
  <2> QED BY <2>4, <2>5 DEF Inv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>0. TypeOK /\ CountsHolders /\ NobodyOverlooked
    BY DEF Inv
  <2>f. IsFiniteSet(waiting) /\ IsFiniteSet(holding)
    <3>1. waiting \in SUBSET Requests /\ holding \in SUBSET Requests /\ IsFiniteSet(Requests)
      BY <2>0 DEF TypeOK
    <3> QED BY <3>1, FS_Subset
  <2>c. Cardinality(Units(holding)) \in Nat
    BY <2>f, UnitsFinite
  <2>1. ASSUME NEW n \in 0..MaxNeed, NEW r \in Nat, Arrive(r, n),
               waiting \subseteq waiting', waiting' \subseteq waiting \cup {r},
               holding \subseteq holding', holding' \subseteq holding \cup {r},
               waiting' \cap holding' = {},
               taken' = IF r \in holding' THEN taken + n ELSE taken,
               UNCHANGED <<permits, forgiven, wake>>
        PROVE  TypeOK' /\ CountsHolders'
    <3>1. /\ Requests' = Requests \cup {r} /\ r \notin Requests /\ need'[r] = n
          /\ \A q \in Requests : need'[q] = need[q]
      BY <2>1 DEF Arrive, Requests
    <3>2. IsFiniteSet(Requests \cup {r})
      BY <2>0, FS_AddElement DEF TypeOK
    <3>3. need' \in [Requests' -> 0..MaxNeed]
      BY <2>0, <2>1, <3>1 DEF Arrive, TypeOK, Requests
    <3>4. TypeOK'
      BY <2>0, <2>1, <3>1, <3>2, <3>3 DEF TypeOK
    <3>6. CASE r \notin holding'
      <4>1. holding' = holding
        BY <2>1, <3>6
      <4>2. \A q \in holding' : need'[q] = need[q]
        BY <2>0, <3>1, <4>1 DEF TypeOK
      <4>3. Units(holding)' = Units(holding)
        BY <4>1, <4>2 DEF Units
      <4> QED BY <2>0, <2>1, <3>4, <3>6, <4>3 DEF CountsHolders
    <3>7. CASE r \in holding'
      <4>1. holding' = holding \cup {r} /\ holding \cap {r} = {}
        BY <2>0, <2>1, <3>1, <3>7 DEF TypeOK
      <4> DEFINE One == {u \in {r} \X (1..MaxNeed) : u[2] <= n}
      <4>2. \A q \in holding : need'[q] = need[q]
        BY <2>0, <3>1 DEF TypeOK
      <4>3. Units(holding)' = Units(holding) \cup One /\ Units(holding) \cap One = {}
        BY <3>1, <4>1, <4>2 DEF Units
      <4>4. IsFiniteSet(One) /\ Cardinality(One) = n
        <5> DEFINE f == [i \in 1..n |-> <<r, i>>]
        <5>1. One = {<<r, i>> : i \in 1..n}
          BY ConstantTypes
        <5>2. f \in Bijection(1..n, One)
          BY <5>1 DEF Bijection, Injection, Surjection, IsInjective
        <5>3. IsFiniteSet(1..n) /\ Cardinality(1..n) = n
          BY FS_Interval
        <5> QED BY <5>2, <5>3, FS_Bijection DEF ExistsBijection
      <4>5. IsFiniteSet(Units(holding))
        BY <2>f, UnitsFinite
      <4> HIDE DEF One
      <4>6. Cardinality(Units(holding) \cup One)
              = Cardinality(Units(holding)) + n - Cardinality(Units(holding) \cap One)
        BY <4>4, <4>5, FS_Union
      <4>7. Cardinality({}) = 0
        BY FS_EmptySet
      <4>8. Cardinality(Units(holding)') = Cardinality(Units(holding)) + n
        BY <2>c, <4>3, <4>6, <4>7
      <4> QED BY <2>0, <2>1, <2>c, <3>4, <3>7, <4>8 DEF CountsHolders, TypeOK
    <3> QED BY <3>6, <3>7
  <2>n. Cardinality(Requests) + 1 \in Nat
    BY <2>0, FS_CardinalityType DEF TypeOK
  <2>2. ASSUME NEW n \in 0..MaxNeed, Take(Cardinality(Requests) + 1, n) PROVE Inv'
    <3> DEFINE r == Cardinality(Requests) + 1
    <3>1. r \in Nat /\ r \notin waiting /\ r \notin holding
      BY <2>0, <2>2, <2>n DEF Take, Arrive, TypeOK
    <3>2. TypeOK' /\ CountsHolders'
      <4> HIDE DEF r
      <4>1. Take(r, n)
        BY <2>2 DEF r
      <4> QED BY <2>0, <2>1, <3>1, <4>1 DEF Take, TypeOK
    <3>3. \A q \in waiting : need'[q] = need[q]
      BY <2>0, <2>2 DEF Take, Arrive, TypeOK
    <3>4. need'[r] = n
      BY <2>2 DEF Take, Arrive
    <3>5. NobodyOverlooked'
      <4>1. CASE FitsIn(n) /\ ~SomeoneFits
        <5>1. waiting' = waiting /\ taken' = taken + n /\ permits' = permits
          BY <2>2, <4>1 DEF Take
        <5>2. ~SomeoneFits'
          BY <2>0, <3>3, <4>1, <5>1 DEF SomeoneFits, FitsIn, TypeOK
        <5> QED BY <5>2 DEF NobodyOverlooked
      <4>2. CASE ~(FitsIn(n) /\ ~SomeoneFits)
        <5>1. waiting' = waiting \cup {r} /\ taken' = taken /\ permits' = permits /\ wake' = wake
          BY <2>2, <4>2 DEF Take
        <5>2. SomeoneFits' => SomeoneFits
          BY <3>3, <3>4, <4>2, <5>1 DEF SomeoneFits, FitsIn
        <5> QED BY <2>0, <5>1, <5>2 DEF NobodyOverlooked
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <3>5 DEF Inv
  <2>3. ASSUME NEW n \in 0..MaxNeed, TakeIfAvailable(Cardinality(Requests) + 1, n) PROVE Inv'
    <3> DEFINE r == Cardinality(Requests) + 1
    <3>1. r \in Nat /\ r \notin waiting /\ r \notin holding
      BY <2>0, <2>3, <2>n DEF TakeIfAvailable, Arrive, TypeOK
    <3>2. TypeOK' /\ CountsHolders'
      <4> HIDE DEF r
      <4>1. TakeIfAvailable(r, n)
        BY <2>3 DEF r
      <4> QED BY <2>0, <2>1, <3>1, <4>1 DEF TakeIfAvailable, TypeOK
    <3>3. \A q \in waiting : need'[q] = need[q] /\ need[q] \in Nat
      BY <2>0, <2>3 DEF TakeIfAvailable, Arrive, TypeOK
    <3>4. waiting' = waiting /\ taken' = taken + n /\ permits' = permits /\ wake' = wake
      BY <2>3 DEF TakeIfAvailable
    <3>5. SomeoneFits' => SomeoneFits
      BY <2>0, <3>3, <3>4 DEF SomeoneFits, FitsIn, TypeOK
    <3> QED BY <2>0, <3>2, <3>4, <3>5 DEF Inv, NobodyOverlooked
  <2>4. ASSUME NEW S \in SUBSET waiting, Serve(S) PROVE Inv'
    <3>1. IsFiniteSet(S)
      BY <2>f, FS_Subset
    <3>2. S \cap holding = {}
      BY <2>0 DEF TypeOK
    <3>3. Cardinality(Units(holding \cup S)) = Cardinality(Units(holding)) + Cardinality(Units(S))
      BY <2>f, <3>1, <3>2, UnitsAdd
    <3>4. Cardinality(Units(S)) \in Nat
      BY <3>1, UnitsFinite
    <3>5. Units(holding)' = Units(holding \cup S)
      BY <2>4 DEF Serve, Units
    <3>6. TypeOK'
      BY <2>0, <2>4, <3>4 DEF Serve, TypeOK, Requests
    <3>7. CountsHolders'
      BY <2>0, <2>4, <2>c, <3>3, <3>4, <3>5 DEF Serve, CountsHolders, TypeOK
    <3>8. NobodyOverlooked'
      BY <2>0, <2>4, <3>4 DEF Serve, NobodyOverlooked, SomeoneFits, FitsIn, TypeOK
    <3> QED BY <3>6, <3>7, <3>8 DEF Inv
  <2>5. ASSUME NEW r \in waiting, Abandon(r) PROVE Inv'
    BY <2>0, <2>5 DEF Abandon, Rouse, Inv, TypeOK, CountsHolders, NobodyOverlooked, SomeoneFits, Units, Requests
  <2>6. ASSUME NEW r \in holding, Release(r) PROVE Inv'
    <3>1. IsFiniteSet(holding \ {r}) /\ IsFiniteSet({r})
      <4>1. holding \ {r} \in SUBSET holding /\ {r} \in SUBSET holding
        OBVIOUS
      <4> QED BY <2>f, <4>1, FS_Subset
    <3>2. (holding \ {r}) \cup {r} = holding /\ (holding \ {r}) \cap {r} = {}
      OBVIOUS
    <3>3. Cardinality(Units(holding)) = Cardinality(Units(holding \ {r})) + Cardinality(Units({r}))
      <4>1. Cardinality(Units((holding \ {r}) \cup {r})) = Cardinality(Units(holding \ {r})) + Cardinality(Units({r}))
        BY <3>1, <3>2, UnitsAdd
      <4> QED BY <3>2, <4>1
    <3>4. need[r] \in 0..MaxNeed
      BY <2>0 DEF TypeOK
    <3>5. Cardinality(Units({r})) = need[r]
      BY <3>4, UnitsOfOne
    <3>6. Cardinality(Units(holding \ {r})) \in Nat
      BY <3>1, UnitsFinite
    <3>7. Units(holding)' = Units(holding \ {r})
      BY <2>6 DEF Release, Units
    <3>8. TypeOK'
      BY <2>0, <2>6, <3>4, ConstantTypes DEF Release, Rouse, TypeOK, Requests
    <3>9. CountsHolders'
      BY <2>0, <2>6, <3>3, <3>4, <3>5, <3>6, <3>7 DEF Release, CountsHolders, TypeOK
    <3>10. NobodyOverlooked'
      BY <2>6 DEF Release, Rouse, NobodyOverlooked, SomeoneFits
    <3> QED BY <3>8, <3>9, <3>10 DEF Inv
  <2>7. CASE ReleaseAll
    <3>1. Units(holding)' = Units(holding)
      BY <2>7 DEF ReleaseAll, Units
    <3>2. TypeOK'
      BY <2>0, <2>7, <2>c DEF ReleaseAll, Rouse, TypeOK, Requests
    <3>3. CountsHolders'
      BY <2>7, <2>c, <3>1 DEF ReleaseAll, CountsHolders
    <3>4. NobodyOverlooked'
      BY <2>7 DEF ReleaseAll, Rouse, NobodyOverlooked, SomeoneFits
    <3> QED BY <3>2, <3>3, <3>4 DEF Inv
  <2>8. ASSUME NEW p \in 0..MaxPermits, Resize(p) PROVE Inv'
    <3>1. Units(holding)' = Units(holding)
      BY <2>8 DEF Resize, Units
    <3>2. TypeOK'
      BY <2>0, <2>8, ConstantTypes DEF Resize, Rouse, TypeOK, Requests
    <3>3. CountsHolders'
      BY <2>0, <2>8, <3>1 DEF Resize, CountsHolders
    <3>4. NobodyOverlooked'
      <4>1. CASE taken > p
        <5>1. ~SomeoneFits'
          BY <2>0, <2>8, <4>1, ConstantTypes DEF Resize, SomeoneFits, FitsIn, TypeOK
        <5> QED BY <5>1 DEF NobodyOverlooked
      <4>2. CASE ~(taken > p)
        BY <2>8, <4>2 DEF Resize, Rouse, NobodyOverlooked, SomeoneFits
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <3>3, <3>4 DEF Inv
  <2>9. CASE UNCHANGED vars
    BY <2>9 DEF vars, Inv, TypeOK, CountsHolders, NobodyOverlooked, SomeoneFits, FitsIn, Units, Requests
  <2> QED BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM OverdrawnOnlyByResize == Spec => NeverOverdraws
<1>1. Inv /\ [Next]_vars => [taken' > permits' => taken' <= taken]_vars
  <2> SUFFICES ASSUME Inv, Next, taken' > permits' PROVE taken' <= taken
    BY DEF vars
  <2>1. permits \in Nat /\ taken \in Int /\ holding \subseteq Requests /\ need \in [Requests -> 0..MaxNeed]
    BY DEF Inv, TypeOK
  <2>2. ASSUME NEW n \in 0..MaxNeed, NEW r, Take(r, n) \/ TakeIfAvailable(r, n) PROVE taken' <= taken
    BY <2>1, <2>2 DEF Take, TakeIfAvailable, FitsIn
  <2>3. ASSUME NEW S \in SUBSET waiting, Serve(S) PROVE taken' <= taken
    <3>0. IsFiniteSet(S)
      <4>1. waiting \in SUBSET Requests /\ IsFiniteSet(Requests)
        BY DEF Inv, TypeOK
      <4>2. S \in SUBSET Requests
        BY <4>1
      <4> QED BY <4>1, <4>2, FS_Subset
    <3>1. S = {}
      <4>1. Cardinality(Units(S)) \in Nat
        BY <3>0, UnitsFinite
      <4> QED BY <2>1, <2>3, <4>1 DEF Serve
    <3>2. Units(S) = {}
      BY <3>1 DEF Units
    <3>3. Cardinality(Units(S)) = 0
      BY <3>2, FS_EmptySet
    <3> QED BY <2>1, <2>3, <3>3 DEF Serve
  <2>4. ASSUME NEW r \in holding, Release(r) PROVE taken' <= taken
    BY <2>1, <2>4, ConstantTypes DEF Release
  <2>5. CASE ReleaseAll
    BY <2>1, <2>5, ConstantTypes DEF ReleaseAll
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next, Abandon, Resize
<1> QED BY <1>1, Inductive, PTL DEF Spec, NeverOverdraws
=============================================================================
