-------------------------- MODULE McpSessionsProofs --------------------------
EXTENDS McpSessions, FiniteSetTheorems, TLAPS

LEMMA BusyIsSmall ==
  ASSUME serves \in [Slots -> Sessions \cup {0}], NEW r \in Slots, serves[r] = 0
  PROVE  IsFiniteSet(Busy) /\ Cardinality(Busy) <= Limit - 1
<1>1. IsFiniteSet(Slots) /\ Cardinality(Slots) = Limit
  BY FS_Interval, Types DEF Slots
<1> DEFINE Rest == Slots \ {r}
<1> DEFINE Image == {serves[i] : i \in Rest}
<1>2. IsFiniteSet(Rest) /\ Cardinality(Rest) = Limit - 1
  BY <1>1, FS_RemoveElement
<1>3. IsFiniteSet(Image) /\ Cardinality(Image) <= Cardinality(Rest)
  <2> DEFINE f == [i \in Rest |-> serves[i]]
  <2>1. f \in Surjection(Rest, Image)
    BY DEF Surjection
  <2> QED BY <2>1, <1>2, FS_Surjection
<1>4. Busy \subseteq Image
  BY DEF Busy
<1> QED BY <1>2, <1>3, <1>4, FS_Subset, FS_CardinalityType, Types

LEMMA Inductive == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE Types
<1>1. ASSUME NEW r \in Slots, NEW s \in Sessions, NEW gone \in SUBSET known, Initialize(r, s, gone)
      PROVE Inv'
  <2> DEFINE rest == known \ gone
  <2>1. IsFiniteSet(rest) /\ Cardinality(rest) \in Nat
    BY FS_Subset, FS_CardinalityType DEF Inv
  <2>2. s \notin rest
    BY <1>1 DEF Inv, Initialize
  <2>3. IsFiniteSet(known') /\ Cardinality(known') = Cardinality(rest) + 1
    BY <1>1, <2>1, <2>2, FS_AddElement DEF Initialize
  <2>4. Cardinality(known') <= Max \/ Cardinality(known') <= Limit
    <3>1. CASE gone = {} /\ Cardinality(known) < Max
      <4>1. rest = known
        BY <3>1
      <4> HIDE DEF rest
      <4> QED BY <3>1, <4>1, <2>1, <2>3
    <3>2. CASE Cardinality(rest) = Max - 1
      BY <3>2, <2>1, <2>3
    <3>3. CASE gone = known \ Busy
      <4>1. rest \subseteq Busy
        BY <3>3
      <4>2. IsFiniteSet(Busy) /\ Cardinality(Busy) <= Limit - 1
        BY <1>1, BusyIsSmall DEF Inv, Initialize
      <4>3. Cardinality(rest) <= Cardinality(Busy) /\ Cardinality(Busy) \in Nat
        BY <4>1, <4>2, FS_Subset, FS_CardinalityType
      <4> QED BY <4>2, <4>3, <2>1, <2>3
    <3> QED BY <1>1, <3>1, <3>2, <3>3 DEF Initialize
  <2>5. Busy' \subseteq Busy \cup {s}
    BY <1>1 DEF Busy, Initialize, Inv
  <2>6. known' = rest \cup {s} /\ made' = made \cup {s} /\ ended' = ended /\ gone \cap Busy = {}
    BY <1>1 DEF Initialize
  <2>7. s \notin ended \/ s \in ended'
    BY <2>6
  <2>8. ended \subseteq made
    BY DEF Inv
  <2>9. serves' \in [Slots -> Sessions \cup {0}]
    BY <1>1 DEF Initialize, Inv
  <2>10. ended' \cap known' = {}
    BY <1>1, <2>6, <2>8 DEF Inv, Initialize
  <2>11. Busy' \subseteq known' \cup ended'
    BY <2>5, <2>6 DEF Inv
  <2> QED BY <2>3, <2>4, <2>6, <2>9, <2>10, <2>11 DEF Inv
<1>2. ASSUME NEW r \in Slots, NEW s \in Sessions, Post(r, s) PROVE Inv'
  BY <1>2 DEF Inv, Post, Busy
<1>3. ASSUME NEW r \in Slots, Finish(r) PROVE Inv'
  BY <1>3 DEF Inv, Finish, Busy
<1>4. ASSUME NEW s \in Sessions, Terminate(s) PROVE Inv'
  <2>1. IsFiniteSet(known') /\ Cardinality(known') = Cardinality(known) - 1 /\ Cardinality(known) \in Nat
    BY <1>4, FS_RemoveElement, FS_CardinalityType DEF Inv, Terminate
  <2>2. Busy' = Busy
    BY <1>4 DEF Busy, Terminate
  <2> QED BY <1>4, <2>1, <2>2 DEF Inv, Terminate
<1>5. CASE UNCHANGED vars
  BY <1>5 DEF Inv, vars, Busy
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next

THEOREM Safety == Spec => [](KeepsBusy /\ Bounded)
<1>1. Init => Inv
  BY Types, FS_EmptySet DEF Init, Inv, Busy
<1>2. Inv => KeepsBusy /\ Bounded
  BY DEF Inv, KeepsBusy, Bounded, Busy
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec

THEOREM Gone == Spec => StaysGone
<1>1. Init => Inv
  BY Types, FS_EmptySet DEF Init, Inv, Busy
<1>2. Inv /\ [Next]_vars => [(made \ known) \cap known' = {}]_vars
  BY DEF Next, Initialize, Post, Finish, Terminate, Inv, vars
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec, StaysGone
=============================================================================
