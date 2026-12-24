-------------------------------- MODULE Refs --------------------------------
(***************************************************************************)
(* effect/Ref and effect/MutableRef. An operation takes the value to a     *)
(* record of its answer and the new value.                                 *)
(***************************************************************************)

Get(a) == [answer |-> a, value |-> a]

Nothing == <<>>

Set(a, b) == [answer |-> Nothing, value |-> b]

GetAndSet(a, b) == [answer |-> a, value |-> b]

SetAndGet(a, b) == [answer |-> b, value |-> b]

(* f gives the answer and the new value. *)
Modify(a, f(_)) == [answer |-> f(a)[1], value |-> f(a)[2]]

Update(a, f(_)) == [answer |-> Nothing, value |-> f(a)]

GetAndUpdate(a, f(_)) == [answer |-> a, value |-> f(a)]

UpdateAndGet(a, f(_)) == [answer |-> f(a), value |-> f(a)]

(* has says whether there is a new value, and f gives it. *)
UpdateSome(a, has(_), f(_)) == [answer |-> Nothing, value |-> IF has(a) THEN f(a) ELSE a]

GetAndUpdateSome(a, has(_), f(_)) == [answer |-> a, value |-> IF has(a) THEN f(a) ELSE a]

UpdateSomeAndGet(a, has(_), f(_)) ==
  [answer |-> IF has(a) THEN f(a) ELSE a, value |-> IF has(a) THEN f(a) ELSE a]

CompareAndSet(a, old, new) == [answer |-> a = old, value |-> IF a = old THEN new ELSE a]
=============================================================================
