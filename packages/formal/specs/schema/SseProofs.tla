------------------------------ MODULE SseProofs ------------------------------
EXTENDS Sse, TLAPS

(* A parser that keeps its state between chunks and never reads a character twice. *)
VARIABLE parser

ParserInit == Init /\ parser = Start

ParserFeed(chunk) ==
  /\ feeds < MaxFeeds
  /\ feeds' = feeds + 1
  /\ text' = text \o chunk
  /\ parser' = Scan(parser, chunk)
  /\ events' = parser'.out

ParserSpec == ParserInit /\ [][\E chunk \in Chunks : ParserFeed(chunk)]_<<vars, parser>>

Splits == INSTANCE ScanProofs WITH Step <- Read

ASSUME ChunksAreTexts == Chunks \subseteq Seq(STRING)

LEMMA SameScan == \A p, t : Splits!Scan(p, t) = Scan(p, t)
BY DEF Splits!Scan, Splits!ScanStates, Scan, ScanStates

LEMMA Append2 ==
  ASSUME NEW p, NEW a \in Seq(STRING), NEW b \in Seq(STRING)
  PROVE  Scan(p, a \o b) = Scan(Scan(p, a), b)
BY Splits!ScanAppend, SameScan

THEOREM SplitInvariance ==
  \A a, b, c, d \in Seq(STRING) : a \o b = c \o d => Scan(Scan(Start, a), b).out = Scan(Scan(Start, c), d).out
BY Append2

ParserInv ==
  /\ text \in Seq(STRING)
  /\ parser = Scan(Start, text)
  /\ events = Events(text)

LEMMA StartsEmpty == Scan(Start, <<>>) = Start /\ Events(<<>>) = <<>>
BY Splits!ScanEmpty, SameScan DEF Events, Start

THEOREM ParserInductive == ParserSpec => []ParserInv
<1>1. ParserInit => ParserInv
  BY StartsEmpty DEF ParserInit, Init, ParserInv
<1>2. ParserInv /\ [\E chunk \in Chunks : ParserFeed(chunk)]_<<vars, parser>> => ParserInv'
  <2>1. ASSUME ParserInv, NEW chunk \in Chunks, ParserFeed(chunk) PROVE ParserInv'
    BY <2>1, ChunksAreTexts, Append2 DEF ParserInv, ParserFeed, Events
  <2>2. ASSUME ParserInv, UNCHANGED <<vars, parser>> PROVE ParserInv'
    BY <2>2 DEF ParserInv, vars
  <2> QED BY <2>1, <2>2
<1>3. QED BY <1>1, <1>2, PTL DEF ParserSpec

THEOREM ParserRefinesSpec == ParserSpec => Spec
<1>1. ParserInit => Init
  BY DEF ParserInit
<1>2. ParserInv /\ ParserInv' /\ [\E chunk \in Chunks : ParserFeed(chunk)]_<<vars, parser>> => [Next]_vars
  BY DEF ParserInv, ParserFeed, Next, Feed, vars
<1>3. QED BY <1>1, <1>2, ParserInductive, PTL DEF ParserSpec, Spec

Inv == text \in Seq(STRING) /\ DependsOnTextAlone

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY StartsEmpty DEF Init, Inv, DependsOnTextAlone
<1>2. Inv /\ [Next]_vars => Inv'
  BY ChunksAreTexts DEF Inv, DependsOnTextAlone, Next, Feed, vars
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

(* What was emitted stays the start of what is emitted. *)
Emitted == [tag : STRING, id : Seq(Seq(STRING)), event : Seq(STRING), data : Seq(STRING)]

ParserType == [
  isFirst : BOOLEAN,
  afterCR : BOOLEAN,
  line : Seq(STRING),
  id : Seq(Seq(STRING)),
  name : Seq(STRING),
  data : Seq(STRING),
  out : Seq(Emitted)
]

Keeps(p, q) == Len(p.out) <= Len(q.out) /\ \A i \in 1..Len(p.out) : q.out[i] = p.out[i]

LEMMA ValueType == ASSUME NEW line \in Seq(STRING) PROVE Value(line) \in Seq(STRING)
<1>1. CASE HasColon(line)
  <2>1. Colon(line) \in 1..Len(line)
    <3> DEFINE P(n) == n \in 1..Len(line) /\ line[n] = ":"
    <3>1. PICK n \in Nat : P(n)
      BY <1>1 DEF HasColon
    <3>2. \E m \in Nat : P(m) /\ \A k \in 0..(m - 1) : ~P(k)
      <4> HIDE DEF P
      <4> QED BY <3>1, Splits!SmallestNatural, Isa
    <3>3. \E m \in 1..Len(line) : line[m] = ":" /\ \A j \in 1..(m - 1) : line[j] # ":"
      BY <3>2
    <3> QED BY <3>3 DEF Colon
  <2>2. SubSeq(line, Colon(line) + 1, Len(line)) \in Seq(STRING)
    BY <2>1
  <2> QED BY <1>1, <2>2 DEF Value
<1>2. CASE ~HasColon(line)
  BY <1>2 DEF Value
<1> QED BY <1>1, <1>2

LEMMA EmptyLineKeeps ==
  ASSUME NEW q \in ParserType PROVE EmptyLine(q) \in ParserType /\ Keeps(q, EmptyLine(q))
<1>1. CASE q.data = <<>>
  BY <1>1 DEF ParserType, EmptyLine, Keeps
<1>2. CASE q.data # <<>>
  <2> DEFINE e == [tag |-> "Event", id |-> q.id, event |-> IF q.name = <<>> THEN Message ELSE q.name,
                   data |-> SubSeq(q.data, 1, Len(q.data) - 1)]
  <2>1. e \in Emitted
    BY <1>2 DEF ParserType, Emitted, Message
  <2>2. EmptyLine(q) = [q EXCEPT !.name = <<>>, !.data = <<>>, !.out = Append(q.out, e)]
    BY <1>2 DEF EmptyLine, ParserType
  <2> HIDE DEF e
  <2> QED BY <2>1, <2>2 DEF ParserType, Keeps
<1> QED BY <1>1, <1>2

LEMMA FieldLineKeeps ==
  ASSUME NEW q \in ParserType PROVE FieldLine(q) \in ParserType /\ Keeps(q, FieldLine(q))
<1> DEFINE v == Value(q.line)
<1>1. v \in Seq(STRING)
  BY ValueType DEF ParserType
<1> HIDE DEF v
<1>2. FieldLine(q) \in {
        [q EXCEPT !.data = q.data \o Append(v, "LF")],
        [q EXCEPT !.name = v],
        [q EXCEPT !.id = <<v>>],
        [q EXCEPT !.out = Append(q.out, [tag |-> "Retry", id |-> q.id, event |-> <<>>, data |-> v])],
        q
      }
  BY DEF FieldLine, ParserType, v
<1>3. [tag |-> "Retry", id |-> q.id, event |-> <<>>, data |-> v] \in Emitted
  BY <1>1 DEF ParserType, Emitted
<1>4. Append(v, "LF") \in Seq(STRING)
  BY <1>1
<1>5. CASE FieldLine(q) = [q EXCEPT !.data = q.data \o Append(v, "LF")]
  BY <1>4, <1>5 DEF ParserType, Keeps
<1>6. CASE FieldLine(q) = [q EXCEPT !.name = v]
  BY <1>1, <1>6 DEF ParserType, Keeps
<1>7. CASE FieldLine(q) = [q EXCEPT !.id = <<v>>]
  BY <1>1, <1>7 DEF ParserType, Keeps
<1>8. CASE FieldLine(q) = [q EXCEPT !.out = Append(q.out, [tag |-> "Retry", id |-> q.id, event |-> <<>>, data |-> v])]
  BY <1>3, <1>8 DEF ParserType, Keeps
<1>9. CASE FieldLine(q) = q
  BY <1>9 DEF ParserType, Keeps
<1> QED BY <1>2, <1>5, <1>6, <1>7, <1>8, <1>9

LEMMA ReadKeeps ==
  ASSUME NEW q \in ParserType, NEW c \in STRING PROVE Read(q, c) \in ParserType /\ Keeps(q, Read(q, c))
<1> DEFINE ended == IF q.line = <<>> THEN EmptyLine(q) ELSE FieldLine(q)
<1>1. ended \in ParserType /\ Keeps(q, ended)
  BY EmptyLineKeeps, FieldLineKeeps
<1>2. EndLine(q, c) = [ended EXCEPT !.line = <<>>, !.afterCR = (c = "CR"), !.isFirst = FALSE]
  BY DEF EndLine
<1> HIDE DEF ended
<1>3. EndLine(q, c) \in ParserType /\ Keeps(q, EndLine(q, c))
  BY <1>1, <1>2 DEF ParserType, Keeps
<1> QED BY <1>3 DEF Read, ParserType, Keeps

LEMMA StartType == Start \in ParserType
BY DEF Start, ParserType

LEMMA ScanKeeps ==
  ASSUME NEW p \in ParserType, NEW t \in Seq(STRING) PROVE Scan(p, t) \in ParserType /\ Keeps(p, Scan(p, t))
<1> DEFINE States == {q \in ParserType : Keeps(p, q)}
<1>1. p \in States
  BY DEF ParserType, Keeps
<1>2. ASSUME NEW q \in States, NEW c \in STRING PROVE Read(q, c) \in States
  <2>1. Read(q, c) \in ParserType /\ Keeps(q, Read(q, c))
    BY ReadKeeps
  <2> QED BY <2>1 DEF ParserType, Keeps
<1> HIDE DEF States
<1>3. Splits!Scan(p, t) \in States
  BY <1>1, <1>2, Splits!ScanInvariant
<1> QED BY <1>3, SameScan DEF States

LEMMA ScanType == ASSUME NEW t \in Seq(STRING) PROVE Scan(Start, t) \in ParserType
BY StartType, ScanKeeps

THEOREM Spec => NeverTakesBack
<1>1. ASSUME Inv, NEW chunk \in Chunks, Feed(chunk) PROVE SubSeq(events', 1, Len(events)) = events
  <2> DEFINE p == Scan(Start, text)
             q == Scan(p, chunk)
  <2>1. text \in Seq(STRING) /\ chunk \in Seq(STRING)
    BY <1>1, ChunksAreTexts DEF Inv
  <2>2. events = p.out /\ events' = q.out
    BY <1>1, <2>1, Append2 DEF Inv, DependsOnTextAlone, Feed, Events
  <2>3. p \in ParserType
    BY <2>1, ScanType
  <2> HIDE DEF p
  <2>4. q \in ParserType /\ Keeps(p, q)
    BY <2>1, <2>3, ScanKeeps
  <2> HIDE DEF q
  <2>5. p.out \in Seq(Emitted) /\ q.out \in Seq(Emitted)
    BY <2>3, <2>4 DEF ParserType
  <2> QED BY <2>2, <2>4, <2>5 DEF Keeps
<1>2. ASSUME Inv, UNCHANGED vars PROVE SubSeq(events', 1, Len(events)) = events
  <2>1. events \in Seq(Emitted)
    BY <1>2, ScanType DEF Inv, DependsOnTextAlone, Events, ParserType
  <2> QED BY <1>2, <2>1 DEF vars
<1>3. Inv /\ [Next]_vars => [SubSeq(events', 1, Len(events)) = events]_vars
  BY <1>1 DEF Next
<1> QED BY <1>3, Inductive, PTL DEF Spec, NeverTakesBack
=============================================================================
