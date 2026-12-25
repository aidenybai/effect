------------------------- MODULE CacheLookupProofs -------------------------
EXTENDS CacheLookup, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE DEF Inv, TypeOK, AtMostOneCurrent, NoOrphan, NothingPoisoned, OneLookupEach
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW l \in Lookups, NEW c \in Callers, Start(c, l) PROVE Inv'
    BY <2>1 DEF Start, IsIdle
  <2>2. ASSUME NEW l \in Lookups, NEW c \in Callers, Join(c, l) PROVE Inv'
    BY <2>2 DEF Join, IsIdle
  <2>3. ASSUME NEW l \in Lookups, NEW c \in Callers, Leave(c, l) PROVE Inv'
    <3>1. CASE waits[l] = {c}
      BY <2>3, <3>1 DEF Leave
    <3>2. CASE waits[l] # {c}
      <4>1. waits'[l] # {}
        BY <2>3, <3>2 DEF Leave
      <4> QED
        BY <2>3, <3>2, <4>1 DEF Leave
    <3> QED
      BY <3>1, <3>2
  <2>4. ASSUME NEW l \in Lookups, Finish(l) PROVE Inv'
    BY <2>4 DEF Finish
  <2>5. CASE Invalidate
    BY <2>5 DEF Invalidate
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](AtMostOneCurrent /\ NoOrphan /\ NothingPoisoned)
<1>1. Inv => AtMostOneCurrent /\ NoOrphan /\ NothingPoisoned
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Shared == Spec => OneLookupPerKey /\ OnlyAbandonedLookupsStop
<1>1. Inv /\ [Next]_vars =>
        [\A l \in Lookups : phase[l] = "new" /\ phase'[l] # "new" => current = {}]_vars
  BY DEF Inv, TypeOK, NoOrphan, NothingPoisoned, Next, Start, Join, Leave, Finish, Invalidate, vars
<1>2. Inv /\ [Next]_vars =>
        [\A l \in Lookups :
           phase[l] = "running" /\ phase'[l] = "interrupted" => \E c \in Callers : waits[l] = {c}]_vars
  BY DEF Inv, TypeOK, Next, Start, Join, Leave, Finish, Invalidate, vars
<1> QED
  BY <1>1, <1>2, Inductive, PTL DEF Spec, OneLookupPerKey, OnlyAbandonedLookupsStop

(***************************************************************************)
(* One caller and one lookup, about which only their types are known.  The *)
(* reference tlapm doesn't use temporal facts below `NEW c \in Callers`.   *)
(***************************************************************************)
CONSTANTS SomeCaller, SomeLookup

ASSUME SomeType == SomeCaller \in Callers /\ SomeLookup \in Lookups

Waits == SomeCaller \in waits[SomeLookup]

(* Every caller gets an answer, for any number of lookups and callers. *)
THEOREM Liveness == FairSpec => (Waits ~> ~Waits)
<1>1. Inv /\ Waits /\ [Next]_vars => Waits' \/ (~Waits)'
  OBVIOUS
<1>2. Inv /\ Waits /\ <<Finish(SomeLookup)>>_vars => (~Waits)'
  BY SomeType DEF Inv, TypeOK, Finish, Waits
<1>3. Inv /\ Waits => ENABLED <<Finish(SomeLookup)>>_vars
  BY SomeType, ExpandENABLED DEF Inv, TypeOK, NoOrphan, Finish, vars, Waits
<1>4. FairSpec => WF_vars(Finish(SomeLookup))
  BY SomeType DEF FairSpec
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, Inductive, PTL DEF FairSpec, Spec
=============================================================================
