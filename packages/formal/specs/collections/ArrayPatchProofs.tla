-------------------------- MODULE ArrayPatchProofs --------------------------
EXTENDS ArrayPatch, SequenceTheorems, TLAPS

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. target \in Seq(Items) /\ document \in Seq(Items)
  <2>1. \A n \in Nat : [1..n -> Items] \subseteq Seq(Items)
    BY SeqDef
  <2> QED BY <2>1 DEF Init, Bounded
<1> QED BY <1>1, LenProperties DEF Init, Inv, TypeOK

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, Inv, TypeOK
<1> SUFFICES ASSUME Inv, Next PROVE Inv'
  BY <1>1
<1>2. Len(target) \in Nat /\ Len(document) \in Nat /\ fixed \in Nat
  BY LenProperties DEF Inv, TypeOK
<1>3. CASE Fix
  <2>1. fixed + 1 \in 1..Len(target) /\ fixed + 1 \in 1..Len(document) /\ target[fixed + 1] \in Items
    BY <1>2, <1>3, ElementOfSeq DEF Fix, IsShared, Inv, TypeOK
  <2>2. document' \in Seq(Items) /\ Len(document') = Len(document)
    BY <1>3, <2>1, ExceptSeq DEF Fix, Inv, TypeOK
  <2>3. \A index \in 1..Len(document) :
          document'[index] = IF index = fixed + 1 THEN target[fixed + 1] ELSE document[index]
    BY <1>3, <2>1, ExceptSeq DEF Fix, Inv, TypeOK
  <2> QED BY <1>2, <1>3, <2>1, <2>2, <2>3 DEF Fix, Inv, TypeOK
<1>4. CASE Remove
  <2>1. 1 \in 1..(Len(document) + 1) /\ Len(document) - 1 \in 0..Len(document) /\ fixed <= Len(document) - 1
    BY <1>2, <1>4 DEF Remove, IsShared, Inv
  <2>2. /\ document' \in Seq(Items)
        /\ Len(document') = Len(document) - 1
        /\ \A index \in 1..(Len(document) - 1) : document'[index] = document[index]
    BY <1>2, <1>4, <2>1, SubSeqProperties DEF Remove, Inv, TypeOK
  <2> QED BY <1>2, <1>4, <2>1, <2>2 DEF Remove, Inv, TypeOK
<1>5. CASE Add
  <2>1. fixed = Len(document) /\ Len(document) + 1 \in 1..Len(target)
    BY <1>2, <1>5 DEF Add, IsShared, Inv
  <2>2. target[Len(document) + 1] \in Items
    BY <2>1, ElementOfSeq DEF Inv, TypeOK
  <2>3. /\ document' \in Seq(Items)
        /\ Len(document') = Len(document) + 1
        /\ \A index \in 1..Len(document) : document'[index] = document[index]
        /\ document'[Len(document) + 1] = target[Len(document) + 1]
    BY <1>5, <2>2, AppendProperties DEF Add, Inv, TypeOK
  <2> QED BY <1>2, <1>5, <2>1, <2>3 DEF Add, Inv, TypeOK
<1> QED BY <1>3, <1>4, <1>5 DEF Next

THEOREM Inductive == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec

THEOREM Correctness == Spec => []RoundTrip
<1>1. Inv => RoundTrip
  <2> SUFFICES ASSUME Inv, IsDone PROVE document = target
    BY DEF RoundTrip
  <2>1. fixed = Len(target) /\ fixed = Len(document)
    BY LenProperties DEF Inv, TypeOK, IsDone, IsShared
  <2> QED BY <2>1, SeqEqual DEF Inv, TypeOK
<1> QED BY <1>1, Inductive, PTL
=============================================================================
