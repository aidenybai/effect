------------------------------- MODULE TxHashMap -------------------------------
(***************************************************************************)
(* TxHashMap, where each operation is one transaction.  A map gives every  *)
(* key a value, or Unset where the key isn't in it.                        *)
(***************************************************************************)
CONSTANTS Keys, Values, Unset

ASSUME UnsetType == Unset \notin Values

VARIABLES map

Maps == [Keys -> Values \cup {Unset}]

Nothing == [k \in Keys |-> Unset]

Put(m, k, v) == [m EXCEPT ![k] = v]

Delete(m, S) == [k \in Keys |-> IF k \in S THEN Unset ELSE m[k]]

(* The values of n win. *)
Merge(m, n) == [k \in Keys |-> IF n[k] # Unset THEN n[k] ELSE m[k]]

Single(k, v) == Put(Nothing, k, v)

Init == map = Nothing

(* set, modify and modifyAt. *)
Set == \E k \in Keys, v \in Values : map' = Put(map, k, v)

(* remove, removeMany, modifyAt and clear. *)
Remove == \E S \in SUBSET Keys : map' = Delete(map, S)

(* setMany and union. *)
Union == \E n \in Maps : map' = Merge(map, n)

Next == Set \/ Remove \/ Union

Spec == Init /\ [][Next]_map

TypeOK == map \in Maps
=============================================================================
