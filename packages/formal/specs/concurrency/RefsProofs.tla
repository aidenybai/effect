----------------------------- MODULE RefsProofs ------------------------------
(* The laws of Refs.tla for any values and functions. *)
EXTENDS Refs, TLAPS

(* What one sets is what one gets, and the last one to set wins. *)
THEOREM SetGet == \A a, b : Get(Set(a, b).value).answer = b
BY DEF Get, Set

THEOREM GetSet == \A a : Set(a, Get(a).answer).value = a
BY DEF Get, Set

THEOREM SetSet == \A a, b, c : Set(Set(a, b).value, c) = Set(a, c)
BY DEF Set

(* A second operation puts back what the first one replaced. *)
THEOREM GetAndSetUndoes == \A a, b : Set(GetAndSet(a, b).value, GetAndSet(a, b).answer).value = a
BY DEF Set, GetAndSet

(* Two updates are one update with both functions. *)
THEOREM UpdateComposes ==
  ASSUME NEW a, NEW f(_), NEW g(_)
  PROVE Update(Update(a, f).value, g) = Update(a, LAMBDA x : g(f(x)))
BY DEF Update

(* `modify` is enough for all the others. *)
THEOREM ModifyIsAll ==
  ASSUME NEW a, NEW b, NEW f(_), NEW has(_)
  PROVE /\ Get(a) = Modify(a, LAMBDA x : <<x, x>>)
        /\ Set(a, b) = Modify(a, LAMBDA x : <<Nothing, b>>)
        /\ GetAndSet(a, b) = Modify(a, LAMBDA x : <<x, b>>)
        /\ SetAndGet(a, b) = Modify(a, LAMBDA x : <<b, b>>)
        /\ Update(a, f) = Modify(a, LAMBDA x : <<Nothing, f(x)>>)
        /\ GetAndUpdate(a, f) = Modify(a, LAMBDA x : <<x, f(x)>>)
        /\ UpdateAndGet(a, f) = Modify(a, LAMBDA x : <<f(x), f(x)>>)
        /\ UpdateSome(a, has, f) = Modify(a, LAMBDA x : <<Nothing, IF has(x) THEN f(x) ELSE x>>)
        /\ GetAndUpdateSome(a, has, f) = Modify(a, LAMBDA x : <<x, IF has(x) THEN f(x) ELSE x>>)
BY DEF Get, Set, GetAndSet, SetAndGet, Update, GetAndUpdate, UpdateAndGet, UpdateSome, GetAndUpdateSome, Modify

THEOREM UpdateSomeAndGetAgrees ==
  ASSUME NEW a, NEW has(_), NEW f(_)
  PROVE /\ UpdateSomeAndGet(a, has, f).value = UpdateSome(a, has, f).value
        /\ UpdateSomeAndGet(a, has, f).answer = UpdateSome(a, has, f).value
BY DEF UpdateSomeAndGet, UpdateSome

(* Of two that compare with the same old value, only the first one succeeds, *)
(* unless it sets that value again.                                          *)
THEOREM CompareAndSetOnce ==
  \A a, old, new, other :
    LET first == CompareAndSet(a, old, new) IN
    /\ first.answer => first.value = new
    /\ ~first.answer => first.value = a
    /\ first.answer /\ CompareAndSet(first.value, old, other).answer => new = old
BY DEF CompareAndSet
=============================================================================
