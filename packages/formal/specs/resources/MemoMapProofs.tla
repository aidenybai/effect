--------------------------- MODULE MemoMapProofs ---------------------------
EXTENDS MemoMap, FiniteSetTheorems, TLAPS

LEMMA Finite == ASSUME TypeOK, NEW b \in Builds
                PROVE IsFiniteSet(observers[b]) /\ Cardinality(observers[b]) \in Nat
  BY ScopesType, FS_Subset, FS_CardinalityType DEF TypeOK

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY FS_EmptySet DEF Init, Inv, TypeOK, OpenWhileOwned, OwnersAreOpen, BuiltOnce, EntryIsOpen,
    CountIsRight, WaitersHaveBuild, NewIsClosed
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK, OpenWhileOwned, OwnersAreOpen, BuiltOnce, EntryIsOpen, CountIsRight,
        WaitersHaveBuild, NewIsClosed
  <2>1. ASSUME NEW s \in Scopes, NEW b \in Builds, Start(s, b) PROVE Inv'
    <3>1. Cardinality({s}) = 1
      BY FS_Singleton
    <3>2. CountIsRight'
      BY <2>1, <3>1 DEF Start
    <3> QED
      BY <2>1, <3>2 DEF Start, IsNew
  <2>2. ASSUME NEW s \in Scopes, NEW b \in Builds, Share(s, b) PROVE Inv'
    <3>1. s \notin observers[b] /\ s \notin closed
      BY <2>2 DEF Share, IsNew
    <3>2. Cardinality(observers[b] \cup {s}) = Cardinality(observers[b]) + 1
      BY <3>1, Finite, FS_AddElement
    <3>3. CountIsRight'
      BY <2>2, <3>2 DEF Share
    <3> QED
      BY <2>2, <3>1, <3>3 DEF Share
  <2>3. ASSUME NEW b \in Builds, Succeed(b) PROVE Inv'
    BY <2>3 DEF Succeed
  <2>4. ASSUME NEW b \in Builds, Fail(b) PROVE Inv'
    <3>1. CountIsRight'
      BY <2>4, FS_EmptySet DEF Fail
    <3> QED
      BY <2>4, <3>1 DEF Fail
  <2>5. ASSUME NEW s \in Scopes, NEW b \in Builds, GiveUp(s, b) PROVE Inv'
    <3>1. s \in observers[b] => /\ Cardinality(observers[b] \ {s}) = Cardinality(observers[b]) - 1
                                /\ Cardinality(observers[b] \ {s}) \in Nat
      BY Finite, FS_RemoveElement, FS_CardinalityType
    <3>2. s \notin observers[b] => observers[b] \ {s} = observers[b]
      OBVIOUS
    <3>3. CountIsRight' /\ count' \in [Builds -> Nat]
      BY <2>5, <3>1, <3>2 DEF GiveUp
    <3>4. observers'[b] # {} <=> observers[b] # {} /\ observers[b] # {s}
      BY <2>5 DEF GiveUp
    <3> QED
      BY <2>5, <3>3, <3>4 DEF GiveUp
  <2>6. ASSUME NEW s \in Scopes, Close(s) PROVE Inv'
    <3>1. ASSUME NEW b \in Builds, s \in observers[b]
          PROVE  /\ Cardinality(observers[b] \ {s}) = Cardinality(observers[b]) - 1
                 /\ Cardinality(observers[b] \ {s}) \in Nat
      BY <3>1, Finite, FS_RemoveElement, FS_CardinalityType
    <3>2. ASSUME NEW b \in Builds, s \notin observers[b] PROVE observers[b] \ {s} = observers[b]
      BY <3>2
    <3>3. CountIsRight' /\ count' \in [Builds -> Nat]
      BY <2>6, <3>1, <3>2 DEF Close
    <3>4. \A b \in Builds : observers'[b] # {} <=> observers[b] # {} /\ observers[b] # {s}
      BY <2>6 DEF Close
    <3> QED
      BY <2>6, <3>3, <3>4 DEF Close
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](OpenWhileOwned /\ BuiltOnce /\ CountIsRight /\ WaitersHaveBuild)
<1>1. Inv => OpenWhileOwned /\ BuiltOnce /\ CountIsRight /\ WaitersHaveBuild
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Once == Spec => OpenedOnce
<1>1. Inv /\ [Next]_vars => [\A b \in Builds : phase[b] # "new" /\ ~open[b] => ~open'[b]]_vars
  BY DEF Inv, TypeOK, Next, Start, Share, Succeed, Fail, GiveUp, Close, vars
<1> QED
  BY <1>1, Inductive, PTL DEF Spec, OpenedOnce

(***************************************************************************)
(* One build, about which only its type is known.                          *)
(***************************************************************************)
CONSTANT SomeBuild

ASSUME SomeType == SomeBuild \in Builds

Hangs == waiting[SomeBuild] # {}

(* Nobody waits forever, also when the first requester is interrupted. *)
THEOREM Liveness == FairSpec => (Hangs ~> ~Hangs)
<1>1. Inv /\ Hangs /\ [Next]_vars => Hangs' \/ (~Hangs)'
  OBVIOUS
<1>2. Inv /\ Hangs /\ <<Succeed(SomeBuild) \/ Fail(SomeBuild)>>_vars => (~Hangs)'
  BY SomeType DEF Inv, TypeOK, Succeed, Fail, Hangs
<1>3. Inv /\ Hangs => ENABLED <<Succeed(SomeBuild) \/ Fail(SomeBuild)>>_vars
  <2> SUFFICES ASSUME Inv, Hangs PROVE ENABLED <<Succeed(SomeBuild) \/ Fail(SomeBuild)>>_vars
    OBVIOUS
  <2>1. phase[SomeBuild] = "building" /\ [waiting EXCEPT ![SomeBuild] = {}] # waiting
    BY SomeType DEF Inv, TypeOK, WaitersHaveBuild, Hangs
  <2> QED
    BY <2>1, ExpandENABLED, ZenonT(60) DEF Succeed, Fail, vars
<1>4. FairSpec => WF_vars(Succeed(SomeBuild) \/ Fail(SomeBuild))
  BY SomeType DEF FairSpec
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, Inductive, PTL DEF FairSpec, Spec
=============================================================================
