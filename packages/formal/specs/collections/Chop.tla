------------------------------- MODULE Chop -------------------------------
(***************************************************************************)
(* The loop of Array.chop as chunksOf and split use it: cut a full part    *)
(* off the front until nothing is left.  Rotate is Array.rotate, which     *)
(* puts the last n elements in front.                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

VARIABLES length, size, start, parts

vars == <<length, size, start, parts>>

Init ==
  /\ length \in Nat
  /\ size \in Nat \ {0}
  /\ start = 0
  /\ parts = 0

Cut ==
  /\ start < length
  /\ start' = IF start + size < length THEN start + size ELSE length
  /\ parts' = parts + 1
  /\ UNCHANGED <<length, size>>

Spec == Init /\ [][Cut]_vars /\ WF_vars(Cut)

TypeOK ==
  /\ length \in Nat
  /\ size \in Nat \ {0}
  /\ start \in 0..length
  /\ parts \in Nat

(* All parts but the last one are full, and the last one is not empty. *)
FullParts ==
  /\ start < length => start = parts * size
  /\ parts > 0 => (parts - 1) * size < start /\ start <= parts * size
  /\ parts = 0 => start = 0

(* `split` takes for the size the length divided by `wanted`, rounded up. *)
AtMost(wanted) == length <= size * wanted => parts <= wanted

SmallNumbers == 0..9

AtMostTwo == AtMost(2)

Terminates == <>(start = length)

Rotate(s, n) == SubSeq(s, Len(s) - n + 1, Len(s)) \o SubSeq(s, 1, Len(s) - n)
=============================================================================
