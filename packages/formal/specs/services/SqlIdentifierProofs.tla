------------------------ MODULE SqlIdentifierProofs --------------------------
EXTENDS SqlIdentifier, SequenceTheorems, TLAPS

LEMMA NextPrefix ==
  ASSUME NEW n \in 0..Len(Word), n < Len(Word)
  PROVE  /\ Names(SubSeq(Word, 1, n)) \in Seq(Char \cup {Separator})
         /\ Names(SubSeq(Word, 1, n + 1)) =
              Append(Names(SubSeq(Word, 1, n)), IF Word[n + 1] = Dot THEN Separator ELSE Word[n + 1])
<1> DEFINE small == SubSeq(Word, 1, n)
           large == SubSeq(Word, 1, n + 1)
<1>1. small \in Seq(Char) /\ Len(small) = n /\ \A i \in 1..n: small[i] = Word[i]
  BY Types
<1>2. large \in Seq(Char) /\ Len(large) = n + 1 /\ \A i \in 1..n + 1: large[i] = Word[i]
  BY Types
<1>3. \A i \in 1..Len(Word): Word[i] \in Char
  BY Types
<1> HIDE DEF small, large
<1>4. Names(small) = [i \in 1..n |-> IF Word[i] = Dot THEN Separator ELSE Word[i]]
  BY <1>1 DEF Names
<1>5. Names(large) = [i \in 1..n + 1 |-> IF Word[i] = Dot THEN Separator ELSE Word[i]]
  BY <1>2 DEF Names
<1>6. Names(small) \in Seq(Char \cup {Separator}) /\ Len(Names(small)) = n
  <2>1. \A i \in 1..n: (IF Word[i] = Dot THEN Separator ELSE Word[i]) \in Char \cup {Separator}
    BY <1>3, Types
  <2> QED BY <1>4, <2>1
<1>7. Names(large) = Append(Names(small), IF Word[n + 1] = Dot THEN Separator ELSE Word[n + 1])
  BY <1>4, <1>5, <1>6
<1> QED BY <1>6, <1>7 DEF small, large

LEMMA Written ==
  ASSUME NEW names \in Seq(Char \cup {Separator}), NEW char \in Char
  PROVE  Write([at |-> "inside", names |-> names], char) =
           [at |-> "inside", names |-> Append(names, IF char = Dot THEN Separator ELSE char)]
<1>1. CASE char = Quote
  BY <1>1 DEF Write, Feed, Quote, Dot
<1>2. CASE char = Dot
  BY <1>2 DEF Write, Feed, Quote, Dot
<1>3. CASE char # Quote /\ char # Dot
  BY <1>3 DEF Write, Feed
<1> QED BY <1>1, <1>2, <1>3

THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. database = [at |-> "inside", names |-> <<>>]
    BY DEF Init, Feed
  <2>2. Names(SubSeq(Word, 1, 0)) = <<>>
    BY Types DEF Names
  <2> QED BY <2>1, <2>2, Types DEF Init, Inv, TypeOK, SamePrefix, RoundTrip, Databases, Places
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Types DEF Inv, TypeOK
  <2>1. CASE Read
    <3> DEFINE names == Names(SubSeq(Word, 1, read))
    <3>1. Word[read + 1] \in Char /\ read' = read + 1 /\ read' \in 0..Len(Word) /\ isDone' = FALSE
      BY <2>1 DEF Read
    <3>2. database = [at |-> "inside", names |-> names] /\ names \in Seq(Char \cup {Separator})
      BY <2>1, NextPrefix DEF Read, SamePrefix
    <3>3. database' = [at |-> "inside", names |-> Names(SubSeq(Word, 1, read'))]
      BY <2>1, <3>1, <3>2, NextPrefix, Written DEF Read
    <3>4. database'.names \in Seq(Char \cup {Separator})
      BY <2>1, <3>1, <3>2, <3>3, NextPrefix DEF Read
    <3> QED BY <3>1, <3>3, <3>4 DEF SamePrefix, RoundTrip, Databases, Places
  <2>2. CASE End
    <3>1. database = [at |-> "inside", names |-> Names(Word)]
      BY <2>2 DEF End, SamePrefix
    <3>2. database' = [at |-> "afterQuote", names |-> Names(Word)]
      BY <2>2, <3>1 DEF End, Feed
    <3> QED BY <2>2, <3>1, <3>2 DEF End, SamePrefix, RoundTrip, Databases, Places
  <2>3. CASE UNCHANGED vars
    BY <2>3 DEF vars, SamePrefix, RoundTrip
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM StaysInQuotes == Spec => []EndsThere
<1>1. Inv => EndsThere
  BY DEF Inv, RoundTrip, EndsThere, Feed
<1> QED BY <1>1, Safety, PTL
=============================================================================
