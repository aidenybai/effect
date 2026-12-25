-------------------------- MODULE KeyedListProofs ----------------------------
EXTENDS KeyedList, TLAPS

USE DEF List, Of, Remove, IsLast, IsAfter, Append, Set, IsUnique

THEOREM Types ==
  ASSUME NEW list \in List, NEW key \in Key, NEW value \in Value, NEW place, IsAfter(list, place)
  PROVE  /\ Remove(list, key) \in List
         /\ Append(list, place, key, value) \in List
         /\ Set(list, place, key, value) \in List
  OBVIOUS

(* After `set` the key has this value only. *)
THEOREM SetThenGet ==
  ASSUME NEW list \in List, NEW key \in Key, NEW value \in Value, NEW place, IsAfter(list, place)
  PROVE  /\ Of(Set(list, place, key, value), key) = {<<place, key, value>>}
         /\ \A other \in Key: other # key => Of(Set(list, place, key, value), other) = Of(list, other)
  OBVIOUS

(* `append` keeps the values that were there, and the new one is the last.   *)
THEOREM AppendThenGet ==
  ASSUME NEW list \in List, NEW key \in Key, NEW value \in Value, NEW place, IsAfter(list, place)
  PROVE  /\ Of(Append(list, place, key, value), key) = Of(list, key) \cup {<<place, key, value>>}
         /\ IsLast(Of(Append(list, place, key, value), key), <<place, key, value>>)
         /\ \A other \in Key: other # key => Of(Append(list, place, key, value), other) = Of(list, other)
  OBVIOUS

(* The second `set` of a key wins, and sets of different keys commute except *)
(* for their places.                                                         *)
THEOREM SetSet ==
  ASSUME NEW list \in List, NEW key \in Key, NEW a \in Value, NEW b \in Value,
         NEW place, IsAfter(list, place), NEW next, IsAfter(Set(list, place, key, a), next)
  PROVE  Set(Set(list, place, key, a), next, key, b) = Set(list, next, key, b)
  OBVIOUS

THEOREM RemoveLaws ==
  ASSUME NEW list \in List, NEW a \in Key, NEW b \in Key
  PROVE  /\ Of(Remove(list, a), a) = {}
         /\ Remove(Remove(list, a), a) = Remove(list, a)
         /\ Remove(Remove(list, a), b) = Remove(Remove(list, b), a)
  OBVIOUS

(* A jar that only uses `set` never has two cookies with one identity. *)
THEOREM Unique ==
  ASSUME NEW list \in List, IsUnique(list), NEW key \in Key, NEW value \in Value,
         NEW place, IsAfter(list, place)
  PROVE  IsUnique(Set(list, place, key, value)) /\ IsUnique(Remove(list, key))
  OBVIOUS
=============================================================================
