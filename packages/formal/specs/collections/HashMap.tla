------------------------------- MODULE HashMap -------------------------------
(***************************************************************************)
(* effect/HashMap.  Each slot holds one version of a map.  A version is    *)
(* persistent, or a transient that beginMutation opened and that set and   *)
(* remove change in place.  No operation on one slot may be seen through   *)
(* another, whatever nodes the two versions share.                         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Versions, Keys, Values, NoValue

ASSUME Types == IsFiniteSet(Keys) /\ NoValue \notin Values

VARIABLES map, size, open

vars == <<map, size, open>>

Maps == [Keys -> Values \cup {NoValue}]

Domain(m) == {k \in Keys : m[k] # NoValue}

Init ==
  /\ map = [s \in Versions |-> [k \in Keys |-> NoValue]]
  /\ size = [s \in Versions |-> 0]
  /\ open = [s \in Versions |-> FALSE]

(* An open version changes in place.  A persistent one makes a new version. *)
Targets(s) == IF open[s] THEN {s} ELSE Versions

Set(s, t, k, v) ==
  /\ t \in Targets(s)
  /\ map' = [map EXCEPT ![t] = [map[s] EXCEPT ![k] = v]]
  /\ size' = [size EXCEPT ![t] = IF map[s][k] = NoValue THEN size[s] + 1 ELSE size[s]]
  /\ open' = [open EXCEPT ![t] = open[s]]

Remove(s, t, k) ==
  /\ t \in Targets(s)
  /\ map' = [map EXCEPT ![t] = [map[s] EXCEPT ![k] = NoValue]]
  /\ size' = [size EXCEPT ![t] = IF map[s][k] = NoValue THEN size[s] ELSE size[s] - 1]
  /\ open' = [open EXCEPT ![t] = open[s]]

Begin(s, t) ==
  /\ map' = [map EXCEPT ![t] = map[s]]
  /\ size' = [size EXCEPT ![t] = size[s]]
  /\ open' = [open EXCEPT ![t] = TRUE]

End(s) ==
  /\ open' = [open EXCEPT ![s] = FALSE]
  /\ UNCHANGED <<map, size>>

Next ==
  \/ \E s, t \in Versions, k \in Keys, v \in Values : Set(s, t, k, v)
  \/ \E s, t \in Versions, k \in Keys : Remove(s, t, k)
  \/ \E s, t \in Versions : Begin(s, t)
  \/ \E s \in Versions : End(s)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ map \in [Versions -> Maps]
  /\ size \in [Versions -> Nat]
  /\ open \in [Versions -> BOOLEAN]

SizeCounts == \A s \in Versions : size[s] = Cardinality(Domain(map[s]))

Inv == TypeOK /\ SizeCounts

(* A step changes the content of one slot only. *)
Isolated ==
  \A s, t \in Versions : map'[s] # map[s] /\ map'[t] # map[t] => s = t

(* A step changes at most one key of a version that it changes in place. *)
InPlace ==
  \A s \in Versions : open[s] /\ open'[s] =>
    \/ \E t \in Versions : map'[s] = map[t]
    \/ \E k \in Keys : \A other \in Keys \ {k} : map'[s][other] = map[s][other]
=============================================================================
