------------------------ MODULE MutableHashMapProofs ------------------------
EXTENDS MutableHashMap, TLAPS

LEMMA Hashes == \A class \in Classes : HashOf(class) \in Classes
BY Types DEF HashOf

(* The search through the bucket finds every stored copy of the key, and nothing else. *)
LEMMA Finds ==
  ASSUME Inv, NEW ref \in Refs
  PROVE  Find(ref) = {other \in Stored : other[1] = ref[1]}
<1>1. CASE ref \in Stored
  BY <1>1 DEF Find, Inv, OneCopy
<1>2. CASE ref \notin Stored /\ ref[1] \in Simple
  BY <1>2 DEF Find, Refs, Stored
<1>3. CASE ref \notin Stored /\ ref[1] \notin Simple
  <2>1. ref[1] \in Classes
    BY DEF Refs
  <2> QED BY <1>3, <2>1, Hashes DEF Find, Inv, BucketsMatch
<1> QED BY <1>1, <1>2, <1>3

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, BucketsMatch, OneCopy, Stored
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. ASSUME NEW ref \in Refs, NEW value \in Values, Set(ref, value) PROVE Inv'
    <3>1. ref[1] \in Classes /\ HashOf(ref[1]) \in Classes /\ value # NoValue
      BY Hashes, Types DEF Refs
    <3>2. CASE Find(ref) # {}
      <4>1. Stored' = Stored
        BY <2>1, <3>1, <3>2, Finds DEF Set, Stored
      <4> QED BY <2>1, <3>2, <4>1 DEF Set, BucketsMatch, OneCopy
    <3>3. CASE Find(ref) = {}
      <4>1. Stored' = Stored \cup {ref}
        BY <2>1, <3>1, <3>3 DEF Set, Stored
      <4>2. TypeOK'
        BY <2>1, <3>1, <3>3 DEF Set
      <4>3. OneCopy'
        BY <3>3, <4>1, Finds DEF OneCopy
      <4>4. BucketsMatch'
        BY <2>1, <3>1, <3>3, <4>1 DEF Set, BucketsMatch
      <4> QED BY <4>2, <4>3, <4>4
    <3> QED BY <3>2, <3>3
  <2>2. ASSUME NEW ref \in Refs, Remove(ref) PROVE Inv'
    <3>1. Stored' = Stored \ Find(ref)
      BY <2>2 DEF Remove, Stored
    <3>2. TypeOK'
      BY <2>2 DEF Remove
    <3>3. OneCopy'
      BY <3>1 DEF OneCopy
    <3>4. BucketsMatch'
      BY <2>2, <3>1 DEF Remove, BucketsMatch
    <3> QED BY <3>2, <3>3, <3>4
  <2>3. ASSUME Clear PROVE Inv'
    BY <2>3 DEF Clear, BucketsMatch, OneCopy, Stored
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars, BucketsMatch, OneCopy, Stored
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Refines == Spec => StepsAreUpdates
<1>1. Inv /\ [Next]_vars => [Updates]_vars
  <2> SUFFICES ASSUME Inv, Next PROVE Updates
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. ASSUME NEW ref \in Refs, NEW value \in Values, Set(ref, value) PROVE Updates
    <3>1. ref[1] \in Classes /\ value # NoValue
      BY Types DEF Refs
    <3>2. CASE Find(ref) # {}
      <4>1. Stored' = Stored
        BY <2>1, <3>1, <3>2, Finds DEF Set, Stored
      <4>2. \A other \in Stored : backing'[other] = IF other[1] = ref[1] THEN value ELSE backing[other]
        BY <2>1, <3>2, Finds DEF Set, Stored
      <4>3. \E other \in Stored : other[1] = ref[1]
        BY <3>2, Finds
      <4>4. \A found \in Values : Holds(ref[1], found)' <=> found = value
        BY <4>1, <4>2, <4>3 DEF Holds
      <4>5. Others(ref[1])
        BY <4>1, <4>2 DEF Holds, Others
      <4> QED BY <3>1, <4>4, <4>5 DEF Updates
    <3>3. CASE Find(ref) = {}
      <4>1. Stored' = Stored \cup {ref} /\ \A other \in Refs : backing'[other] = IF other = ref THEN value ELSE backing[other]
        BY <2>1, <3>1, <3>3 DEF Set, Stored
      <4>2. \A other \in Stored : other[1] # ref[1]
        BY <3>3, Finds
      <4>3. \A found \in Values : Holds(ref[1], found)' <=> found = value
        BY <4>1, <4>2 DEF Holds, Stored
      <4>4. Others(ref[1])
        BY <4>1, <4>2 DEF Holds, Others, Stored
      <4> QED BY <3>1, <4>3, <4>4 DEF Updates
    <3> QED BY <3>2, <3>3
  <2>2. ASSUME NEW ref \in Refs, Remove(ref) PROVE Updates
    <3>1. ref[1] \in Classes
      BY DEF Refs
    <3>2. Stored' = {other \in Stored : other[1] # ref[1]} /\ \A other \in Stored' : backing'[other] = backing[other]
      BY <2>2, Finds DEF Remove, Stored
    <3>3. \A found \in Values : ~Holds(ref[1], found)'
      BY <3>2 DEF Holds
    <3>4. Others(ref[1])
      BY <3>2 DEF Holds, Others
    <3> QED BY <3>1, <3>3, <3>4 DEF Updates
  <2>3. ASSUME Clear PROVE Updates
    BY <2>3 DEF Clear, Updates, Holds, Stored
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, Inductive, PTL DEF Spec, StepsAreUpdates
=============================================================================
