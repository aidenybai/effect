-------------------------- MODULE ContextsProofs --------------------------
EXTENDS Contexts, FiniteSetTheorems, TLAPS

Types == base \in Maps /\ added \in Maps /\ model \in Maps /\ memo \in [Cached -> Services \cup {None}]
Inv == Types /\ SameAsTheMap /\ Bounded /\ CacheIsCurrent

LEMMA OverMaps == ASSUME NEW f \in Maps, NEW g \in Maps PROVE Over(f, g) \in Maps
  BY DEF Over, Maps
LEMMA EmptyMap == Empty \in Maps /\ Has(Empty) = {}
  BY DEF Empty, Maps, Has
LEMMA CachedMaps ==
  ASSUME NEW f \in Maps
  PROVE CachedOf(f) \in [Cached -> Services \cup {None}] /\ \A k \in Cached : CachedOf(f)[k] = f[k]
  BY Constants DEF CachedOf, Maps
LEMMA FlatIsBounded == ASSUME added' = Empty PROVE Bounded'
  BY EmptyMap, FS_EmptySet, Constants DEF Bounded, Has

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. Types
  BY EmptyMap, CachedMaps DEF Init, Types
<1>2. SameAsTheMap
  BY DEF Init, SameAsTheMap, Look, Empty
<1>3. Bounded
  BY EmptyMap, FS_EmptySet, Constants DEF Init, Bounded
<1>4. CacheIsCurrent
  BY CachedMaps DEF Init, CacheIsCurrent
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Inv

LEMMA Adding == ASSUME Inv, NEW k \in Keys, NEW s \in Services, Add(k, s) PROVE Inv'
<1> USE Constants
<1>1. model' = [model EXCEPT ![k] = s] /\ model' \in Maps /\ s # None
  BY DEF Add, Inv, Types, Maps
<1>2. memo' = (IF k \in Cached THEN CachedOf(model') ELSE memo)
  BY DEF Add
<1>3. memo' \in [Cached -> Services \cup {None}] /\ CacheIsCurrent'
  <2>1. CASE k \in Cached
    BY <2>1, <1>1, <1>2, CachedMaps DEF CacheIsCurrent
  <2>2. CASE k \notin Cached
    BY <2>2, <1>1, <1>2 DEF CacheIsCurrent, Inv, Types, Maps
  <2> QED BY <2>1, <2>2
<1>4. CASE added[k] = None /\ Cardinality(Has(added)) >= MaxDepth
  <2>1. base' = [Over(added, base) EXCEPT ![k] = s] /\ added' = Empty
    BY <1>4 DEF Add, Flat
  <2>2. base' \in Maps /\ added' \in Maps
    BY <2>1, OverMaps, EmptyMap DEF Inv, Types, Maps
  <2>3. SameAsTheMap'
    BY <2>1, <1>1 DEF Inv, Types, Maps, SameAsTheMap, Look, Over, Empty
  <2> QED BY <1>1, <1>3, <2>1, <2>2, <2>3, FlatIsBounded DEF Inv, Types
<1>5. CASE ~(added[k] = None /\ Cardinality(Has(added)) >= MaxDepth)
  <2>1. base' = base /\ added' = [added EXCEPT ![k] = s]
    BY <1>5 DEF Add, Layered
  <2>2. base' \in Maps /\ added' \in Maps
    BY <2>1 DEF Inv, Types, Maps
  <2>3. SameAsTheMap'
    BY <2>1, <1>1 DEF Inv, Types, Maps, SameAsTheMap, Look
  <2>4. Has(added)' = Has(added) \cup {k}
    BY <2>1, <1>1 DEF Has, Inv, Types, Maps
  <2>5. IsFiniteSet(Has(added)) /\ (added[k] # None <=> k \in Has(added))
    BY FS_Subset DEF Has
  <2>6. Bounded'
    BY <1>5, <2>4, <2>5, FS_AddElement, FS_CardinalityType DEF Bounded, Inv
  <2> QED BY <1>1, <1>3, <2>2, <2>3, <2>6 DEF Inv, Types
<1> QED BY <1>4, <1>5

LEMMA Reading == ASSUME Inv, NEW k \in Keys, Read(k) PROVE Inv'
<1>1. model' = model /\ memo' = memo
  BY DEF Read
<1>2. CASE base' = Over(added, base) /\ added' = Empty
  <2>1. base' \in Maps /\ added' \in Maps
    BY <1>2, OverMaps, EmptyMap DEF Inv, Types
  <2>2. SameAsTheMap'
    BY <1>1, <1>2 DEF Inv, SameAsTheMap, Look, Over, Empty
  <2> QED BY <1>1, <1>2, <2>1, <2>2, FlatIsBounded DEF Inv, Types, CacheIsCurrent
<1>3. CASE base' = base /\ added' = added
  BY <1>1, <1>3 DEF Inv, Types, SameAsTheMap, Look, Bounded, Has, CacheIsCurrent
<1> QED BY <1>2, <1>3 DEF Read, Flat

LEMMA Omitting == ASSUME Inv, NEW k \in Keys, Omit(k) PROVE Inv'
<1>1. /\ model' = [model EXCEPT ![k] = None] /\ memo' = CachedOf(model')
      /\ base' = [Over(added, base) EXCEPT ![k] = None] /\ added' = Empty
  BY DEF Omit, Flat
<1>2. model' \in Maps /\ base' \in Maps /\ added' \in Maps
  BY <1>1, OverMaps, EmptyMap DEF Inv, Types, Maps
<1>3. SameAsTheMap'
  BY <1>1 DEF Inv, Types, Maps, SameAsTheMap, Look, Over, Empty
<1>4. memo' \in [Cached -> Services \cup {None}] /\ CacheIsCurrent'
  BY <1>1, <1>2, CachedMaps DEF CacheIsCurrent
<1> QED BY <1>1, <1>2, <1>3, <1>4, FlatIsBounded DEF Inv, Types

LEMMA Merging == ASSUME Inv, NEW that \in Maps, Merge(that) PROVE Inv'
<1> DEFINE both == Over(that, added)
<1>1. model' = Over(that, model) /\ model' \in Maps
  BY OverMaps DEF Merge, Inv, Types
<1>2. memo' \in [Cached -> Services \cup {None}] /\ CacheIsCurrent'
  <2>1. CASE Has(that) \cap Cached # {}
    BY <2>1, <1>1, CachedMaps DEF Merge, CacheIsCurrent
  <2>2. CASE Has(that) \cap Cached = {}
    <3>1. memo' = memo
      BY <2>2 DEF Merge
    <3>2. ASSUME NEW k \in Cached PROVE model'[k] = model[k]
      BY <3>2, <2>2, <1>1, Constants DEF Has, Over
    <3> QED BY <3>1, <3>2 DEF Inv, Types, CacheIsCurrent
  <2> QED BY <2>1, <2>2
<1>3. CASE base' = Over(that, Over(added, base)) /\ added' = Empty
  <2>1. base' \in Maps /\ added' \in Maps
    BY <1>3, OverMaps, EmptyMap DEF Inv, Types
  <2>2. SameAsTheMap'
    BY <1>1, <1>3 DEF Inv, SameAsTheMap, Look, Over, Empty
  <2> QED BY <1>1, <1>2, <1>3, <2>1, <2>2, FlatIsBounded DEF Inv, Types
<1>4. CASE base' = base /\ added' = both /\ Cardinality(Has(both)) <= MaxDepth
  <2>1. base' \in Maps /\ added' \in Maps
    BY <1>4, OverMaps DEF Inv, Types
  <2>2. SameAsTheMap'
    BY <1>1, <1>4 DEF Inv, SameAsTheMap, Look, Over
  <2>3. Bounded'
    BY <1>4 DEF Bounded, Has
  <2> QED BY <1>1, <1>2, <2>1, <2>2, <2>3 DEF Inv, Types
<1> QED BY <1>3, <1>4 DEF Merge, Flat, Layered

THEOREM Safe == Spec => [](SameAsTheMap /\ Bounded /\ CacheIsCurrent)
<1>1. Inv /\ [Next]_vars => Inv'
  <2>1. ASSUME Inv, UNCHANGED vars PROVE Inv'
    BY <2>1 DEF vars, Inv, Types, SameAsTheMap, Look, Bounded, Has, CacheIsCurrent
  <2> QED BY <2>1, Adding, Reading, Omitting, Merging DEF Next
<1>2. Inv => SameAsTheMap /\ Bounded /\ CacheIsCurrent
  BY DEF Inv
<1> QED BY <1>1, <1>2, Initial, PTL DEF Spec
=============================================================================
