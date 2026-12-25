--------------------------- MODULE ScopedRefProofs ---------------------------
(* ScopedRef.tla for any number of generations. *)
EXTENDS ScopedRef, TLAPS

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE ConstantTypes DEF Inv, TypeOK, HoldsLive, NeverReleasedTwice, IncomingIsNew, None
<1>1. ASSUME NEW g \in Generations, Begin(g) PROVE Inv'
  BY <1>1 DEF Begin, Used
<1>2. ASSUME NEW g \in Generations, Release(g) \/ ReleaseAndGiveUp(g) PROVE Inv'
  BY <1>2 DEF Release, ReleaseAndGiveUp, Free
<1>3. CASE Acquire
  BY <1>3 DEF Acquire
<1>4. CASE Fail
  BY <1>4 DEF Fail
<1>5. CASE Replace
  <2>1. incoming \in Generations /\ incoming \in live /\ incoming \notin released \cup failed
    BY <1>5 DEF Replace
  <2>2. TypeOK' /\ NeverReleasedTwice' /\ IncomingIsNew'
    BY <1>5, <2>1 DEF Replace
  <2>3. HoldsLive'
    <3>1. incoming # current
      BY <2>1
    <3> QED BY <1>5, <2>1, <3>1 DEF Replace
  <2> QED BY <2>2, <2>3
<1>6. CASE Close
  BY <1>6 DEF Close
<1>7. CASE GiveUp
  BY <1>7 DEF GiveUp
<1>8. CASE UNCHANGED vars
  BY <1>8 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF Next

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY ConstantTypes DEF Init, Inv, TypeOK, HoldsLive, NeverReleasedTwice, IncomingIsNew, None
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Safety == Spec => MovesOn
<1>1. Inv /\ [Next]_vars => [current' # current => current \in released' /\ current' \in live']_vars
  BY DEF Inv, TypeOK, HoldsLive, IncomingIsNew, NeverReleasedTwice, Next, Begin, Release, ReleaseAndGiveUp, Free, Acquire, Fail, Replace, Close, GiveUp, vars
<1> QED BY <1>1, Inductive, PTL DEF Spec, MovesOn

(* A generation is released by the `set` that replaces it, or else by the    *)
(* owner that closes first.                                                  *)
Replaced(g) == isOpen /\ g = current /\ g \in live /\ incoming \in live

Left(g) == ~isOpen /\ g \in live

LEMMA Goes ==
  ASSUME NEW g
  PROVE Spec /\ WF_vars(Replace) /\ WF_vars(Release(g)) => (Doomed(g) ~> g \in released)
<1> USE DEF Inv, TypeOK, HoldsLive, NeverReleasedTwice, IncomingIsNew, Replaced, Left
<1>1. Doomed(g) => Replaced(g) \/ Left(g)
  BY DEF Doomed
<1>2. Inv /\ Replaced(g) /\ [Next]_vars => Replaced(g)' \/ Left(g)' \/ (g \in released)'
  <2> SUFFICES ASSUME Inv, Replaced(g), [Next]_vars PROVE Replaced(g)' \/ Left(g)' \/ (g \in released)'
    OBVIOUS
  <2>1. incoming # None
    BY ConstantTypes DEF None
  <2>2. CASE Close
    BY <2>2 DEF Close
  <2>3. CASE Replace
    BY <2>3 DEF Replace
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next, Begin, Release, ReleaseAndGiveUp, Free, Acquire, Fail, GiveUp
<1>3. Inv /\ Replaced(g) /\ <<Replace>>_vars => (g \in released)'
  BY DEF Replace
<1>4. Inv /\ Replaced(g) => ENABLED <<Replace>>_vars
  <2> SUFFICES ASSUME Inv, Replaced(g) PROVE ENABLED <<Replace>>_vars
    OBVIOUS
  <2>1. incoming # current
    BY ConstantTypes DEF None
  <2> QED BY <2>1, ExpandENABLED DEF Replace, vars
<1>5. Inv /\ Left(g) /\ [Next]_vars => Left(g)' \/ (g \in released)'
  BY DEF Next, Begin, Release, ReleaseAndGiveUp, Free, Acquire, Fail, Replace, Close, GiveUp, vars
<1>6. Inv /\ Left(g) /\ <<Release(g)>>_vars => (g \in released)'
  BY DEF Release, Free
<1>7. Inv /\ Left(g) => ENABLED <<Release(g)>>_vars
  <2> SUFFICES ASSUME Inv, Left(g) PROVE ENABLED <<Release(g)>>_vars
    OBVIOUS
  <2>1. live \ {g} # live
    OBVIOUS
  <2> QED BY <2>1, ExpandENABLED DEF Release, Free, vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, Inductive, PTL DEF Spec

THEOREM Liveness == FairSpec => ReleasesAll
BY Goes DEF FairSpec, ReleasesAll
=============================================================================
