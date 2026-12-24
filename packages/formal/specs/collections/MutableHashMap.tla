---------------------------- MODULE MutableHashMap ----------------------------
(***************************************************************************)
(* effect/MutableHashMap keeps a native map from key objects to values,    *)
(* and a bucket of key objects for each hash.  Two copies of a key are     *)
(* equal but not the same object, so a copy finds its entry through the    *)
(* bucket.  A simple key, such as a string, has one copy and no bucket.    *)
(***************************************************************************)
CONSTANTS Classes, Copies, First, Simple, Colliding, Leader, Values, NoValue

ASSUME Types ==
  /\ First \in Copies
  /\ Simple \subseteq Classes
  /\ Colliding \subseteq Classes
  /\ Leader \in Colliding
  /\ NoValue \notin Values

VARIABLES backing, buckets

vars == <<backing, buckets>>

Refs == {ref \in Classes \X Copies : ref[1] \in Simple => ref[2] = First}

(* All the colliding keys have one hash. *)
HashOf(class) == IF class \in Colliding THEN Leader ELSE class

Stored == {ref \in Refs : backing[ref] # NoValue}

Find(ref) ==
  IF ref \in Stored THEN {ref}
  ELSE IF ref[1] \in Simple THEN {}
  ELSE {other \in buckets[HashOf(ref[1])] : other[1] = ref[1]}

Init ==
  /\ backing = [ref \in Refs |-> NoValue]
  /\ buckets = [hash \in Classes |-> {}]

Set(ref, value) ==
  \E found \in {Find(ref)} :
    IF found # {}
    THEN /\ backing' = [other \in Refs |-> IF other \in found THEN value ELSE backing[other]]
         /\ UNCHANGED buckets
    ELSE /\ backing' = [backing EXCEPT ![ref] = value]
         /\ buckets' = IF ref[1] \in Simple THEN buckets
                       ELSE [buckets EXCEPT ![HashOf(ref[1])] = buckets[HashOf(ref[1])] \cup {ref}]

Remove(ref) ==
  \E found \in {Find(ref)} :
    /\ backing' = [other \in Refs |-> IF other \in found THEN NoValue ELSE backing[other]]
    /\ buckets' = [hash \in Classes |-> buckets[hash] \ found]

Clear ==
  /\ backing' = [ref \in Refs |-> NoValue]
  /\ buckets' = [hash \in Classes |-> {}]

Next ==
  \/ \E ref \in Refs, value \in Values : Set(ref, value)
  \/ \E ref \in Refs : Remove(ref)
  \/ Clear

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ backing \in [Refs -> Values \cup {NoValue}]
  /\ buckets \in [Classes -> SUBSET Refs]

BucketsMatch ==
  \A hash \in Classes : buckets[hash] = {ref \in Stored : ref[1] \notin Simple /\ HashOf(ref[1]) = hash}

OneCopy == \A ref, other \in Stored : ref[1] = other[1] => ref = other

Inv == TypeOK /\ BucketsMatch /\ OneCopy

(* What the map holds, whichever copy of a key is stored. *)
Holds(class, value) == \E ref \in Stored : ref[1] = class /\ backing[ref] = value

Others(class) == \A other \in Classes \ {class}, value \in Values : Holds(other, value)' <=> Holds(other, value)

(* Each step sets one key, removes one key, or removes all of them. *)
Updates ==
  \/ \E class \in Classes, value \in Values :
       /\ \A found \in Values : Holds(class, found)' <=> found = value
       /\ Others(class)
  \/ \E class \in Classes :
       /\ \A found \in Values : ~Holds(class, found)'
       /\ Others(class)
  \/ \A class \in Classes, value \in Values : ~Holds(class, value)'

StepsAreUpdates == [][Updates]_vars
=============================================================================
