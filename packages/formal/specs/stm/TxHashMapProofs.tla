---------------------------- MODULE TxHashMapProofs ----------------------------
EXTENDS TxHashMap, TLAPS

THEOREM Typed == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK, Maps, Nothing
<1>2. TypeOK /\ [Next]_map => TypeOK'
  BY DEF TypeOK, Next, Set, Remove, Union, Put, Delete, Merge, Maps
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM PutGet ==
  ASSUME NEW m \in Maps, NEW k \in Keys, NEW v \in Values
  PROVE  /\ Put(m, k, v)[k] = v
         /\ \A other \in Keys \ {k} : Put(m, k, v)[other] = m[other]
BY DEF Put, Maps

THEOREM PutPut ==
  ASSUME NEW m \in Maps, NEW k \in Keys, NEW l \in Keys, NEW v \in Values, NEW w \in Values
  PROVE  /\ Put(Put(m, k, v), k, w) = Put(m, k, w)
         /\ k # l => Put(Put(m, k, v), l, w) = Put(Put(m, l, w), k, v)
BY DEF Put, Maps

THEOREM DeleteGet ==
  ASSUME NEW m \in Maps, NEW S \in SUBSET Keys, NEW k \in Keys
  PROVE  Delete(m, S)[k] = IF k \in S THEN Unset ELSE m[k]
BY DEF Delete

THEOREM DeleteDelete ==
  ASSUME NEW m \in Maps, NEW S \in SUBSET Keys, NEW T \in SUBSET Keys
  PROVE  /\ Delete(Delete(m, S), T) = Delete(m, S \cup T)
         /\ Delete(m, {}) = m
         /\ Delete(m, Keys) = Nothing
BY DEF Delete, Maps, Nothing

(* setMany is union, and union is a monoid in which the later map wins. *)
THEOREM MergeMonoid ==
  ASSUME NEW a \in Maps, NEW b \in Maps, NEW c \in Maps
  PROVE  /\ Merge(Merge(a, b), c) = Merge(a, Merge(b, c))
         /\ Merge(a, Nothing) = a
         /\ Merge(Nothing, a) = a
         /\ Merge(a, a) = a
<1>1. Merge(b, c) \in Maps /\ Merge(a, b) \in Maps
  BY DEF Merge, Maps
<1>2. Merge(Merge(a, b), c) = Merge(a, Merge(b, c))
  BY <1>1 DEF Merge
<1>3. Merge(a, Nothing) = a /\ Merge(Nothing, a) = a /\ Merge(a, a) = a
  BY DEF Merge, Maps, Nothing
<1> QED BY <1>2, <1>3

THEOREM MergeSingle ==
  ASSUME NEW m \in Maps, NEW k \in Keys, NEW v \in Values
  PROVE  Merge(m, Single(k, v)) = Put(m, k, v)
BY UnsetType DEF Merge, Single, Put, Maps, Nothing

THEOREM DeleteMerge ==
  ASSUME NEW a \in Maps, NEW b \in Maps, NEW S \in SUBSET Keys
  PROVE  Delete(Merge(a, b), S) = Merge(Delete(a, S), Delete(b, S))
BY DEF Delete, Merge, Maps
=============================================================================
