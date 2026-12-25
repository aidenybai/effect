----------------------------- MODULE TxQueueProofs -----------------------------
EXTENDS TxQueue, SequenceTheorems, TLAPS

LEMMA MovesHead ==
  ASSUME NEW S, NEW r \in Seq(S), NEW s \in Seq(S), s # <<>>
  PROVE  /\ Head(s) \in S
         /\ Tail(s) \in Seq(S)
         /\ Len(Tail(s)) = Len(s) - 1
         /\ Append(r, Head(s)) \o Tail(s) = r \o s
<1>1. Head(s) \in S /\ Tail(s) \in Seq(S) /\ Len(Tail(s)) = Len(s) - 1
  BY HeadTailProperties
<1>2. Append(r, Head(s)) \o Tail(s) = r \o s
  <2> DEFINE L == Append(r, Head(s)) \o Tail(s)
             R == r \o s
  <2>1. L \in Seq(S) /\ R \in Seq(S)
    BY <1>1
  <2>2. Len(s) > 0
    OBVIOUS
  <2>3. Len(L) = Len(R)
    BY <1>1, <2>2
  <2>4. \A i \in 1..Len(L) : L[i] = R[i]
    BY <1>1, <2>2
  <2> QED BY <2>1, <2>3, <2>4, SeqEqual
<1> QED BY <1>1, <1>2

LEMMA AppendsLast ==
  ASSUME NEW S, NEW r \in Seq(S), NEW s \in Seq(S), NEW m \in S
  PROVE  Append(r \o s, m) = r \o Append(s, m)
<1> DEFINE L == Append(r \o s, m)
           R == r \o Append(s, m)
<1>1. L \in Seq(S) /\ R \in Seq(S)
  OBVIOUS
<1>2. Len(L) = Len(R)
  OBVIOUS
<1>3. \A i \in 1..Len(L) : L[i] = R[i]
  OBVIOUS
<1> QED BY <1>1, <1>2, <1>3, SeqEqual

THEOREM Inductive == Spec => []Inv
<1> USE CapacityPositive DEF Inv, TypeOK, InOrder, Bounded, ClosingHasMessages, DoneIsEmpty
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW m \in Messages, Offer(m) PROVE Inv'
    <3>1. accepted' = removed' \o items'
      BY <2>1, AppendsLast DEF Offer
    <3> QED BY <2>1, <3>1 DEF Offer, HasRoom
  <2>2. ASSUME NEW m \in Messages, Slide(m) PROVE Inv'
    <3>1. items # <<>>
      BY <2>2 DEF Slide, HasRoom
    <3>2. /\ Head(items) \in Messages
          /\ Tail(items) \in Seq(Messages)
          /\ Len(Tail(items)) = Len(items) - 1
          /\ Append(removed, Head(items)) \o Tail(items) = removed \o items
      BY <3>1, MovesHead
    <3>3. removed' \in Seq(Messages)
      BY <2>2, <3>2 DEF Slide
    <3>4. accepted' = removed' \o items'
      BY <2>2, <3>2, <3>3, AppendsLast DEF Slide
    <3>5. Len(items') = Len(items)
      BY <2>2, <3>1, <3>2 DEF Slide
    <3> QED BY <2>2, <3>2, <3>3, <3>4, <3>5 DEF Slide
  <2>3. CASE Take
    <3>1. /\ Head(items) \in Messages
          /\ Tail(items) \in Seq(Messages)
          /\ Len(Tail(items)) = Len(items) - 1
          /\ Append(removed, Head(items)) \o Tail(items) = removed \o items
      BY <2>3, MovesHead DEF Take
    <3> QED BY <2>3, <3>1 DEF Take
  <2>4. CASE TakeAll
    BY <2>4 DEF TakeAll
  <2>5. CASE End
    BY <2>5 DEF End
  <2>6. CASE Discard
    BY <2>6 DEF Discard
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Lifecycle == Spec => Forward /\ RefusesOnceClosed /\ KeepsDone
<1>1. Inv /\ [Next]_vars =>
        /\ [/\ state = "Closing" => state' \in {"Closing", "Done"}
            /\ state = "Done" => state' = "Done"]_vars
        /\ [state # "Open" => accepted' = accepted]_vars
        /\ [state # "Done"]_vars
  BY DEF Next, vars, Offer, Slide, Take, TakeAll, End, Discard, Inv, TypeOK, DoneIsEmpty
<1> QED BY <1>1, Inductive, PTL DEF Spec, Forward, RefusesOnceClosed, KeepsDone

THEOREM Evictions == Spec => OnlySlidingEvicts
<1>1. [Next]_vars => [Strategy # "sliding" /\ accepted' # accepted => removed' = removed]_vars
  BY DEF Next, vars, Offer, Slide, Take, TakeAll, End, Discard
<1> QED BY <1>1, PTL DEF Spec, OnlySlidingEvicts
=============================================================================
