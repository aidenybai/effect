---------------------------- MODULE TxPubSubProofs ----------------------------
EXTENDS TxPubSub, SequenceTheorems, TLAPS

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

LEMMA SuffixGrows ==
  ASSUME NEW S, NEW s \in Seq(S), NEW m \in S, NEW n \in Nat, n <= Len(s)
  PROVE  SubSeq(Append(s, m), n + 1, Len(s) + 1) = Append(SubSeq(s, n + 1, Len(s)), m)
<1> DEFINE L == SubSeq(Append(s, m), n + 1, Len(s) + 1)
           R == Append(SubSeq(s, n + 1, Len(s)), m)
<1>1. SubSeq(s, n + 1, Len(s)) \in Seq(S) /\ Len(SubSeq(s, n + 1, Len(s))) = Len(s) - n
  OBVIOUS
<1>2. L \in Seq(S) /\ R \in Seq(S)
  BY <1>1
<1>3. Len(L) = Len(s) + 1 - n /\ Len(R) = Len(s) + 1 - n
  BY <1>1
<1>4. \A i \in 1..Len(L) : L[i] = R[i]
  BY <1>1, <1>3
<1> QED BY <1>2, <1>3, <1>4, SeqEqual

LEMMA EmptyLeft ==
  ASSUME NEW S, NEW s \in Seq(S)
  PROVE  <<>> \o s = s
OBVIOUS

THEOREM Starts == Init => Inv
BY StrategyType, CapacityType, ReplayType, FirstType
DEF Init, Inv, TypeOK, StartsInPast, NoGap, Bounded, OnlyOpenHolds, IsOpen

THEOREM Keeps == Inv /\ [Next]_vars => Inv'
<1> USE StrategyType, CapacityType, ReplayType, FirstType
<1>1. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK, StartsInPast, Bounded, OnlyOpenHolds, IsOpen
  <2>1. ASSUME NEW m \in Messages, Publish(m) PROVE Inv'
    <3>1. published' \in Seq(Messages) /\ Len(published') = Len(published) + 1
      BY <2>1 DEF Publish
    <3>2. ASSUME NEW s, s \in Subscribers
          PROVE  /\ gone'[s] \in Seq(Messages)
                 /\ queue'[s] \in Seq(Messages)
                 /\ Strategy # "unbounded" => Len(queue'[s]) <= Capacity
                 /\ ~IsOpen(s) => queue'[s] = queue[s] /\ gone'[s] = gone[s]
                 /\ Strategy # "dropping" /\ IsOpen(s) =>
                      gone'[s] \o queue'[s] = Append(gone[s] \o queue[s], m)
      <4>1. gone[s] \in Seq(Messages) /\ queue[s] \in Seq(Messages)
        BY <3>2
      <4>2. CASE ~IsOpen(s)
        BY <2>1, <3>2, <4>1, <4>2 DEF Publish
      <4>3. CASE IsOpen(s) /\ HasRoom(s)
        <5>1. gone'[s] = gone[s] /\ queue'[s] = Append(queue[s], m)
          BY <2>1, <3>2, <4>3 DEF Publish
        <5>2. Len(queue'[s]) = Len(queue[s]) + 1 /\ queue'[s] \in Seq(Messages)
          BY <4>1, <5>1
        <5>3. gone'[s] \o queue'[s] = Append(gone[s] \o queue[s], m)
          BY <4>1, <5>1, AppendsLast
        <5>4. Strategy # "unbounded" => Len(queue'[s]) <= Capacity
          BY <4>1, <4>3, <5>2 DEF HasRoom
        <5> QED BY <4>1, <4>3, <5>1, <5>2, <5>3, <5>4
      <4>4. CASE IsOpen(s) /\ ~HasRoom(s) /\ Strategy = "sliding"
        <5>1. /\ gone'[s] = Append(gone[s], Head(queue[s]))
              /\ queue'[s] = Append(Tail(queue[s]), m)
          BY <2>1, <3>2, <4>4 DEF Publish
        <5>2. queue[s] # <<>>
          BY <4>1, <4>4 DEF HasRoom
        <5>3. /\ Head(queue[s]) \in Messages
              /\ Tail(queue[s]) \in Seq(Messages)
              /\ Len(Tail(queue[s])) = Len(queue[s]) - 1
              /\ Append(gone[s], Head(queue[s])) \o Tail(queue[s]) = gone[s] \o queue[s]
          BY <4>1, <5>2, MovesHead
        <5>4. gone'[s] \in Seq(Messages)
          BY <4>1, <5>1, <5>3
        <5>5. gone'[s] \o queue'[s] = Append(gone'[s] \o Tail(queue[s]), m)
          BY <5>1, <5>3, <5>4, AppendsLast
        <5>6. Len(queue'[s]) = Len(queue[s])
          BY <4>1, <5>1, <5>3
        <5> QED BY <3>2, <4>1, <4>4, <5>1, <5>3, <5>4, <5>5, <5>6
      <4>5. CASE IsOpen(s) /\ ~HasRoom(s) /\ Strategy # "sliding"
        <5>1. gone'[s] = gone[s] /\ queue'[s] = queue[s] /\ Strategy # "bounded"
          BY <2>1, <3>2, <4>5 DEF Publish
        <5>2. Strategy = "dropping"
          BY <4>5, <5>1 DEF HasRoom
        <5> QED BY <3>2, <4>1, <4>5, <5>1, <5>2
      <4> QED BY <4>2, <4>3, <4>4, <4>5
    <3>3. gone' \in [Subscribers -> Seq(Messages)] /\ queue' \in [Subscribers -> Seq(Messages)]
      <4>1. gone' = [s \in Subscribers |-> gone'[s]] /\ queue' = [s \in Subscribers |-> queue'[s]]
        BY <2>1 DEF Publish
      <4> QED BY <3>2, <4>1
    <3>4. NoGap'
      <4> SUFFICES ASSUME Strategy # "dropping", NEW s, s \in Subscribers, IsOpen(s)
                   PROVE  gone'[s] \o queue'[s] = Since(s)'
        BY <2>1 DEF NoGap, Publish
      <4>1. Since(s)' = Append(Since(s), m)
        BY <2>1, SuffixGrows DEF Publish, Since
      <4> QED BY <3>2, <4>1 DEF NoGap
    <3> QED BY <2>1, <3>1, <3>2, <3>3, <3>4 DEF Publish
  <2>2. ASSUME NEW t \in Subscribers, Subscribe(t) PROVE Inv'
    <3> DEFINE replayed == SubSeq(published, Len(published) - Replay + 1, Len(published))
    <3>1. replayed \in Seq(Messages) /\ Len(replayed) = Replay
      OBVIOUS
    <3>2. gone[t] = <<>>
      BY <2>2 DEF Subscribe
    <3>3. NoGap'
      <4> SUFFICES ASSUME Strategy # "dropping", NEW s, s \in Subscribers, IsOpen(s)'
                   PROVE  gone'[s] \o queue'[s] = Since(s)'
        BY DEF NoGap
      <4>1. CASE s = t
        <5>1. gone'[s] = <<>> /\ queue'[s] = replayed /\ Since(s)' = replayed
          <6>1. start'[t] = Len(published) - Replay /\ published' = published
            BY <2>2 DEF Subscribe
          <6>2. gone'[t] = <<>> /\ queue'[t] = replayed
            BY <2>2, <3>2 DEF Subscribe
          <6> QED BY <4>1, <6>1, <6>2 DEF Since
        <5> QED BY <3>1, <5>1, EmptyLeft
      <4>2. CASE s # t
        BY <2>2, <4>2 DEF Subscribe, Since, NoGap
      <4> QED BY <4>1, <4>2
    <3>4. TypeOK'
      <4>1. Len(published) - Replay \in Nat
        OBVIOUS
      <4>2. start' \in [Subscribers -> Nat]
        BY <2>2, <4>1 DEF Subscribe
      <4>3. queue' = [queue EXCEPT ![t] = replayed]
        BY <2>2 DEF Subscribe
      <4>4. queue' \in [Subscribers -> Seq(Messages)]
        BY <3>1, <4>3
      <4>5. status' \in [Subscribers -> {"new", "open", "closed"}]
        BY <2>2 DEF Subscribe
      <4> QED BY <2>2, <4>2, <4>4, <4>5 DEF Subscribe
    <3>5. StartsInPast'
      BY <2>2 DEF Subscribe
    <3>6. Bounded'
      <4> SUFFICES ASSUME Strategy # "unbounded", NEW s, s \in Subscribers
                   PROVE  Len(queue'[s]) <= Capacity
        OBVIOUS
      <4>1. queue'[s] = IF s = t THEN replayed ELSE queue[s]
        BY <2>2 DEF Subscribe
      <4> QED BY <3>1, <4>1
    <3>7. OnlyOpenHolds'
      BY <2>2 DEF Subscribe
    <3> QED BY <3>3, <3>4, <3>5, <3>6, <3>7
  <2>3. ASSUME NEW t \in Subscribers, Take(t) PROVE Inv'
    <3>1. /\ Head(queue[t]) \in Messages
          /\ Tail(queue[t]) \in Seq(Messages)
          /\ Len(Tail(queue[t])) = Len(queue[t]) - 1
          /\ Append(gone[t], Head(queue[t])) \o Tail(queue[t]) = gone[t] \o queue[t]
      BY <2>3, MovesHead DEF Take
    <3>2. NoGap'
      <4> SUFFICES ASSUME Strategy # "dropping", NEW s, s \in Subscribers, IsOpen(s)
                   PROVE  gone'[s] \o queue'[s] = Since(s)'
        BY <2>3 DEF Take, NoGap
      <4>1. Since(s)' = Since(s) /\ gone[s] \o queue[s] = Since(s)
        BY <2>3 DEF Take, NoGap, Since
      <4>2. CASE s = t
        BY <2>3, <3>1, <4>1, <4>2 DEF Take
      <4>3. CASE s # t
        BY <2>3, <4>1, <4>3 DEF Take
      <4> QED BY <4>2, <4>3
    <3>3. status[t] = "open"
      BY <2>3 DEF Take
    <3> QED BY <2>3, <3>1, <3>2, <3>3 DEF Take
  <2>4. ASSUME NEW t \in Subscribers, Leave(t) PROVE Inv'
    <3>1. NoGap'
      BY <2>4 DEF Leave, NoGap, Since
    <3>2. gone[t] \o queue[t] \in Seq(Messages)
      OBVIOUS
    <3>3. TypeOK'
      BY <2>4, <3>2 DEF Leave
    <3>4. StartsInPast' /\ Bounded' /\ OnlyOpenHolds'
      BY <2>4 DEF Leave
    <3> QED BY <3>1, <3>3, <3>4
  <2>5. CASE Shutdown
    <3>1. NoGap'
      BY <2>5 DEF Shutdown, NoGap
    <3>2. \A s \in Subscribers : gone[s] \o queue[s] \in Seq(Messages)
      OBVIOUS
    <3>3. TypeOK'
      BY <2>5, <3>2 DEF Shutdown
    <3>4. StartsInPast' /\ Bounded'
      BY <2>5 DEF Shutdown
    <3>5. OnlyOpenHolds'
      <4> SUFFICES ASSUME NEW s, s \in Subscribers PROVE queue'[s] = <<>> /\ (status'[s] = "new" => gone'[s] = <<>>)
        OBVIOUS
      <4>1. gone'[s] = gone[s] \o queue[s] /\ queue'[s] = <<>>
        BY <2>5 DEF Shutdown
      <4>2. status'[s] = "new" => status[s] = "new"
        BY <2>5 DEF Shutdown
      <4>3. status[s] = "new" => gone[s] = <<>> /\ queue[s] = <<>>
        OBVIOUS
      <4> QED BY <4>1, <4>2, <4>3
    <3> QED BY <3>1, <3>3, <3>4, <3>5
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars, NoGap, Since
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1

THEOREM Inductive == Spec => []Inv
BY Starts, Keeps, PTL DEF Spec

THEOREM Drops == Spec => DropsOnlyWhenFull
<1>1. Inv /\ [Next]_vars =>
        [\A m \in Messages : published' = Append(published, m) =>
           \A s \in Subscribers : IsOpen(s) /\ HasRoom(s) => queue'[s] = Append(queue[s], m)]_vars
  <2> SUFFICES ASSUME Inv, Next, NEW m \in Messages, published' = Append(published, m),
                      NEW s, s \in Subscribers, IsOpen(s), HasRoom(s)
               PROVE  queue'[s] = Append(queue[s], m)
    OBVIOUS
  <2>1. published' # published /\ published'[Len(published) + 1] = m
    BY DEF Inv, TypeOK
  <2>2. PICK n \in Messages : Publish(n)
    BY <2>1 DEF Next, Subscribe, Take, Leave, Shutdown
  <2>3. n = m
    BY <2>1, <2>2 DEF Publish, Inv, TypeOK
  <2> QED BY <2>2, <2>3 DEF Publish
<1> QED BY <1>1, Inductive, PTL DEF Spec, DropsOnlyWhenFull

THEOREM Ends == Spec => PublishesNothingOnceShutdown
<1>1. [Next]_vars => [isShutdown => isShutdown' /\ published' = published]_vars
  BY DEF Next, vars, Publish, Subscribe, Take, Leave, Shutdown
<1> QED BY <1>1, PTL DEF Spec, PublishesNothingOnceShutdown
=============================================================================
