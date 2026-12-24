-------------------------- MODULE EditScriptProofs --------------------------
EXTENDS EditScript, SequenceTheorems, TLAPS

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. before \in Seq(Items) /\ after \in Seq(Items)
  <2>1. \A n \in Nat : [1..n -> Items] \subseteq Seq(Items)
    BY SeqDef
  <2> QED BY <2>1 DEF Init, Bounded
<1>2. Len(before) \in Nat /\ Len(after) \in Nat
  BY <1>1, LenProperties
<1> QED BY <1>1, <1>2 DEF Init, Inv, TypeOK, Follows

LEMMA Extends ==
  ASSUME NEW result \in Seq(Items), NEW source \in Seq(Items), NEW count \in 0..Len(source),
         count < Len(source), Follows(result, source, count),
         NEW item, item = source[count + 1]
  PROVE Append(result, item) \in Seq(Items) /\ Follows(Append(result, item), source, count + 1)
<1>1. Len(source) \in Nat /\ count + 1 \in 1..Len(source)
  BY LenProperties
<1>2. item \in Items
  BY <1>1, ElementOfSeq
<1>3. /\ Append(result, item) \in Seq(Items)
      /\ Len(Append(result, item)) = count + 1
      /\ \A k \in 1..count : Append(result, item)[k] = result[k]
      /\ Append(result, item)[count + 1] = item
  BY <1>2, AppendProperties DEF Follows
<1> QED BY <1>1, <1>3 DEF Follows

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, Inv, TypeOK, Follows
<1> SUFFICES ASSUME Inv, Next PROVE Inv'
  BY <1>1
<1>2. Len(before) \in Nat /\ Len(after) \in Nat /\ i \in Nat /\ j \in Nat
  BY LenProperties DEF Inv, TypeOK
<1>3. CASE Equal
  <2>1. applied' \in Seq(Items) /\ Follows(applied', after, j + 1)
    BY <1>3, Extends DEF Equal, Inv, TypeOK
  <2>2. inverted' \in Seq(Items) /\ Follows(inverted', before, i + 1)
    BY <1>3, Extends DEF Equal, Inv, TypeOK
  <2> QED BY <1>2, <1>3, <2>1, <2>2 DEF Equal, Inv, TypeOK, Follows
<1>4. CASE Delete
  <2>1. inverted' \in Seq(Items) /\ Follows(inverted', before, i + 1)
    BY <1>4, Extends DEF Delete, Inv, TypeOK
  <2> QED BY <1>2, <1>4, <2>1 DEF Delete, Inv, TypeOK, Follows
<1>5. CASE Insert
  <2>1. applied' \in Seq(Items) /\ Follows(applied', after, j + 1)
    BY <1>5, Extends DEF Insert, Inv, TypeOK
  <2> QED BY <1>2, <1>5, <2>1 DEF Insert, Inv, TypeOK, Follows
<1> QED BY <1>3, <1>4, <1>5 DEF Next

THEOREM Inductive == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec

THEOREM Correctness == Spec => [](RoundTrip /\ Cost)
<1>1. Inv => RoundTrip /\ Cost
  <2> SUFFICES ASSUME Inv, IsDone PROVE applied = after /\ inverted = before /\ edits = Len(before) + Len(after) - 2 * pairs
    BY DEF RoundTrip, Cost
  <2>1. applied = after
    BY SeqEqual DEF Inv, TypeOK, IsDone, Follows
  <2>2. inverted = before
    BY SeqEqual DEF Inv, TypeOK, IsDone, Follows
  <2>3. edits = Len(before) + Len(after) - 2 * pairs
    BY LenProperties DEF Inv, TypeOK, IsDone
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, Inductive, PTL
=============================================================================
