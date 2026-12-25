------------------------ MODULE TxSubscriptionRefProofs ------------------------
EXTENDS TxSubscriptionRef, TLAPS

Proved == INSTANCE TxPubSubProofs WITH
  Messages <- Values, Strategy <- "unbounded", Capacity <- 1, Replay <- 1,
  First <- <<FirstValue>>, isShutdown <- FALSE

LEMMA Assumptions ==
  /\ "unbounded" \in {"bounded", "unbounded", "dropping", "sliding"}
  /\ 1 \in Nat \ {0}
  /\ 1 \in Nat
  /\ <<FirstValue>> \in Seq(Values) /\ 1 <= Len(<<FirstValue>>)
BY FirstValueType

LEMMA PubSubStarts == PubSub!Init => PubSub!Inv
BY Assumptions, Proved!Starts
DEF PubSub!Init, Proved!Init,
    PubSub!Inv, Proved!Inv,
    PubSub!TypeOK, Proved!TypeOK,
    PubSub!StartsInPast, Proved!StartsInPast,
    PubSub!NoGap, Proved!NoGap,
    PubSub!Bounded, Proved!Bounded,
    PubSub!OnlyOpenHolds, Proved!OnlyOpenHolds,
    PubSub!IsOpen, Proved!IsOpen,
    PubSub!Since, Proved!Since

LEMMA PubSubKeeps == PubSub!Inv /\ [PubSub!Next]_(PubSub!vars) => PubSub!Inv'
BY Assumptions, Proved!Keeps
DEF PubSub!Inv, Proved!Inv,
    PubSub!TypeOK, Proved!TypeOK,
    PubSub!StartsInPast, Proved!StartsInPast,
    PubSub!NoGap, Proved!NoGap,
    PubSub!Bounded, Proved!Bounded,
    PubSub!OnlyOpenHolds, Proved!OnlyOpenHolds,
    PubSub!IsOpen, Proved!IsOpen,
    PubSub!Since, Proved!Since,
    PubSub!Next, Proved!Next,
    PubSub!vars, Proved!vars,
    PubSub!Publish, Proved!Publish,
    PubSub!Subscribe, Proved!Subscribe,
    PubSub!Take, Proved!Take,
    PubSub!Leave, Proved!Leave,
    PubSub!Shutdown, Proved!Shutdown,
    PubSub!HasRoom, Proved!HasRoom

LEMMA LastOfConcat ==
  ASSUME NEW S, NEW r \in Seq(S), NEW p \in Seq(S), NEW n \in Nat, n < Len(p),
         r \o <<>> = SubSeq(p, n + 1, Len(p))
  PROVE  r # <<>> /\ r[Len(r)] = p[Len(p)]
<1>1. r = SubSeq(p, n + 1, Len(p))
  OBVIOUS
<1>2. Len(r) = Len(p) - n
  BY <1>1
<1> QED BY <1>1, <1>2

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. PubSub!Inv
    BY PubSubStarts DEF Init
  <2>2. CurrentIsLast
    BY FirstValueType DEF Init, PubSub!Init, CurrentIsLast
  <2>3. SeesEveryValue /\ UpToDate
    BY DEF Init, PubSub!Init, SeesEveryValue, UpToDate, PubSub!IsOpen
  <2> QED BY <2>1, <2>2, <2>3 DEF Inv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. PubSub!Inv'
    BY PubSubKeeps DEF Inv, Next, vars, Write, Subscribe, Take, Leave, PubSub!Next, PubSub!vars
  <2>2. PubSub!TypeOK /\ PubSub!StartsInPast /\ PubSub!TypeOK' /\ PubSub!NoGap'
    BY <2>1 DEF Inv, PubSub!Inv
  <2>3. CurrentIsLast'
    <3>1. CASE UNCHANGED <<value, published>>
      BY <3>1 DEF Inv, CurrentIsLast
    <3>2. ASSUME NEW v \in Values, Write(v) PROVE CurrentIsLast'
      BY <2>2, <3>2 DEF Write, PubSub!Publish, PubSub!TypeOK, CurrentIsLast
    <3> QED BY <3>1, <3>2 DEF Next, vars, Subscribe, Take, Leave,
      PubSub!Subscribe, PubSub!Take, PubSub!Leave
  <2>4. ASSUME NEW s, s \in Subscribers, PubSub!IsOpen(s)' PROVE start'[s] < Len(published')
    <3>1. ASSUME NEW v \in Values, Write(v) PROVE start'[s] < Len(published')
      BY <2>2, <2>4, <3>1 DEF Write, PubSub!Publish, PubSub!TypeOK, PubSub!StartsInPast
    <3>2. ASSUME NEW t \in Subscribers, Subscribe(t) PROVE start'[s] < Len(published')
      BY <2>2, <2>4, <3>2
      DEF Subscribe, PubSub!Subscribe, PubSub!TypeOK, PubSub!StartsInPast, PubSub!IsOpen, Inv, SeesEveryValue
    <3>3. CASE UNCHANGED <<published, start>> /\ PubSub!IsOpen(s)
      BY <2>4, <3>3 DEF Inv, SeesEveryValue
    <3>4. ASSUME NEW t \in Subscribers, Take(t) \/ Leave(t)
          PROVE  UNCHANGED <<published, start>> /\ PubSub!IsOpen(s)
      BY <2>2, <2>4, <3>4 DEF Take, Leave, PubSub!Take, PubSub!Leave, PubSub!IsOpen, PubSub!TypeOK
    <3>5. CASE UNCHANGED vars
      BY <2>4, <3>5 DEF vars, PubSub!IsOpen, Inv, SeesEveryValue
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5 DEF Next
  <2>5. SeesEveryValue'
    BY <2>2, <2>4 DEF SeesEveryValue, PubSub!NoGap, PubSub!Since
  <2>6. UpToDate'
    <3> SUFFICES ASSUME NEW s, s \in Subscribers, PubSub!IsOpen(s)', queue'[s] = <<>>
                 PROVE  gone'[s] # <<>> /\ gone'[s][Len(gone'[s])] = value'
      BY DEF UpToDate
    <3>1. gone'[s] \in Seq(Values) /\ published' \in Seq(Values) /\ start'[s] \in Nat
      BY <2>2 DEF PubSub!TypeOK
    <3>2. start'[s] < Len(published') /\ gone'[s] \o <<>> = SubSeq(published', start'[s] + 1, Len(published'))
      BY <2>5 DEF SeesEveryValue
    <3> QED BY <2>3, <3>1, <3>2, LastOfConcat DEF CurrentIsLast
  <2> QED BY <2>1, <2>3, <2>5, <2>6 DEF Inv
<1> QED BY <1>1, <1>2, PTL DEF Spec
=============================================================================
