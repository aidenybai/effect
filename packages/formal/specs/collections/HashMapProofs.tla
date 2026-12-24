---------------------------- MODULE HashMapProofs ----------------------------
EXTENDS HashMap, FiniteSetTheorems, TLAPS

LEMMA DomainFinite == \A m : IsFiniteSet(Domain(m)) /\ Cardinality(Domain(m)) \in Nat
BY Types, FS_Subset, FS_CardinalityType DEF Domain

LEMMA SetCounts ==
  ASSUME NEW m \in Maps, NEW k \in Keys, NEW v \in Values
  PROVE  /\ [m EXCEPT ![k] = v] \in Maps
         /\ Cardinality(Domain([m EXCEPT ![k] = v])) =
              IF m[k] = NoValue THEN Cardinality(Domain(m)) + 1 ELSE Cardinality(Domain(m))
<1>1. Domain([m EXCEPT ![k] = v]) = Domain(m) \cup {k}
  BY Types DEF Domain, Maps
<1>2. m[k] # NoValue => Domain(m) \cup {k} = Domain(m)
  BY DEF Domain
<1>3. m[k] = NoValue => k \notin Domain(m)
  BY DEF Domain
<1> QED BY <1>1, <1>2, <1>3, DomainFinite, FS_AddElement DEF Maps

LEMMA RemoveCounts ==
  ASSUME NEW m \in Maps, NEW k \in Keys
  PROVE  /\ [m EXCEPT ![k] = NoValue] \in Maps
         /\ Cardinality(Domain([m EXCEPT ![k] = NoValue])) =
              IF m[k] = NoValue THEN Cardinality(Domain(m)) ELSE Cardinality(Domain(m)) - 1
<1>1. Domain([m EXCEPT ![k] = NoValue]) = Domain(m) \ {k}
  BY DEF Domain, Maps
<1>2. m[k] = NoValue => Domain(m) \ {k} = Domain(m)
  BY DEF Domain
<1>3. m[k] # NoValue => k \in Domain(m)
  BY DEF Domain
<1> QED BY <1>1, <1>2, <1>3, DomainFinite, FS_RemoveElement DEF Maps

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. \A s \in Versions : Domain(map[s]) = {}
    BY DEF Init, Domain
  <2> QED BY <2>1, FS_EmptySet DEF Init, Inv, TypeOK, SizeCounts, Maps
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK, SizeCounts
  <2>0. \A s \in Versions : size[s] \in Nat /\ (\A k \in Keys : map[s][k] # NoValue => size[s] - 1 \in Nat)
    <3> SUFFICES ASSUME NEW s \in Versions, NEW k \in Keys, map[s][k] # NoValue PROVE size[s] - 1 \in Nat
      OBVIOUS
    <3>1. Cardinality(Domain([map[s] EXCEPT ![k] = NoValue])) = size[s] - 1
      BY RemoveCounts
    <3> QED BY <3>1, DomainFinite
  <2>1. ASSUME NEW s \in Versions, NEW t \in Versions, NEW k \in Keys, NEW v \in Values, Set(s, t, k, v) PROVE Inv'
    BY <2>1, SetCounts DEF Set
  <2>2. ASSUME NEW s \in Versions, NEW t \in Versions, NEW k \in Keys, Remove(s, t, k) PROVE Inv'
    BY <2>0, <2>2, RemoveCounts DEF Remove
  <2>3. ASSUME NEW s \in Versions, NEW t \in Versions, Begin(s, t) PROVE Inv'
    BY <2>3 DEF Begin
  <2>4. ASSUME NEW s \in Versions, End(s) PROVE Inv'
    BY <2>4 DEF End
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Isolation == Spec => [][Isolated]_vars
<1>1. Inv /\ [Next]_vars => [Isolated]_vars
  BY DEF Inv, TypeOK, Next, Set, Remove, Begin, End, Isolated, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec

THEOREM InPlaceUpdates == Spec => [][InPlace]_vars
<1>1. Inv /\ [Next]_vars => [InPlace]_vars
  <2> SUFFICES ASSUME Inv, Next, NEW s \in Versions, open[s], open'[s]
               PROVE \/ \E t \in Versions : map'[s] = map[t]
                     \/ \E k \in Keys : \A other \in Keys \ {k} : map'[s][other] = map[s][other]
    BY DEF InPlace
  <2> USE DEF Inv, TypeOK, Maps
  <2>1. ASSUME NEW a \in Versions, NEW t \in Versions, NEW k \in Keys, NEW v \in Values, Set(a, t, k, v)
        PROVE map'[s] = map[s] \/ \A other \in Keys \ {k} : map'[s][other] = map[s][other]
    <3>1. CASE s # t
      BY <2>1, <3>1 DEF Set
    <3>2. CASE s = t
      <4>1. a = s
        BY <2>1, <3>2 DEF Set, Targets
      <4> QED BY <2>1, <3>2, <4>1 DEF Set
    <3> QED BY <3>1, <3>2
  <2>2. ASSUME NEW a \in Versions, NEW t \in Versions, NEW k \in Keys, Remove(a, t, k)
        PROVE map'[s] = map[s] \/ \A other \in Keys \ {k} : map'[s][other] = map[s][other]
    <3>1. CASE s # t
      BY <2>2, <3>1 DEF Remove
    <3>2. CASE s = t
      <4>1. a = s
        BY <2>2, <3>2 DEF Remove, Targets
      <4> QED BY <2>2, <3>2, <4>1 DEF Remove
    <3> QED BY <3>1, <3>2
  <2>3. ASSUME NEW a \in Versions, NEW t \in Versions, Begin(a, t) PROVE \E u \in Versions : map'[s] = map[u]
    BY <2>3 DEF Begin
  <2>4. ASSUME NEW a \in Versions, End(a) PROVE map'[s] = map[s]
    BY <2>4 DEF End
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1> QED BY <1>1, Inductive, PTL DEF Spec
=============================================================================
