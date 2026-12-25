----------------------- MODULE CommandLineQuoteProofs ------------------------
EXTENDS CommandLineQuote, SequenceTheorems, TLAPS

LEMMA SlashesType == \A n \in Nat: Slashes(n) \in Seq(Char) /\ Len(Slashes(n)) = n
  BY Types DEF Slashes

LEMMA OneMore == \A n \in Nat: Slashes(n + 1) = Slashes(n) \o <<Slash>>
  BY SlashesType DEF Slashes

LEMMA NextPrefix ==
  \A n \in 0..(Len(Word) - 1): SubSeq(Word, 1, n + 1) = SubSeq(Word, 1, n) \o <<Word[n + 1]>>
  BY Types

(* The writer doubles the backslashes before a quote, so the program gets as *)
(* many as there were.                                                       *)
LEMMA DecodeQuote == \A n \in Nat: Decode(2 * n + 1, Quote) = Slashes(n) \o <<Quote>>
<1> SUFFICES ASSUME NEW n \in Nat PROVE Decode(2 * n + 1, Quote) = Slashes(n) \o <<Quote>>
  OBVIOUS
<1>1. (2 * n + 1) \div 2 = n /\ (2 * n + 1) % 2 = 1
  OBVIOUS
<1> QED BY <1>1 DEF Decode

LEMMA DecodeEnd == \A n \in Nat: Decode(2 * n, Quote) = Slashes(n) /\ Closes(2 * n, Quote)
<1> SUFFICES ASSUME NEW n \in Nat PROVE Decode(2 * n, Quote) = Slashes(n) /\ Closes(2 * n, Quote)
  OBVIOUS
<1>1. (2 * n) \div 2 = n /\ (2 * n) % 2 = 0
  OBVIOUS
<1>2. Slashes(n) \o <<>> = Slashes(n)
  BY SlashesType
<1> QED BY <1>1, <1>2 DEF Decode, Closes

THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  BY Types, SlashesType DEF Init, Inv, TypeOK, SamePrefix, RoundTrip, Slashes
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Types DEF Inv, TypeOK, SamePrefix, RoundTrip
  <2>1. CASE ReadSlash
    <3>1. SubSeq(Word, 1, read') = (decoded \o Slashes(run)) \o <<Slash>>
      BY <2>1, NextPrefix DEF ReadSlash
    <3>2. (decoded \o Slashes(run)) \o <<Slash>> = decoded \o (Slashes(run) \o <<Slash>>)
      BY SlashesType, ConcatAssociative
    <3> QED BY <2>1, <3>1, <3>2, OneMore DEF ReadSlash
  <2>2. CASE ReadOther
    <3> DEFINE char == Word[read + 1]
               count == IF char = Quote THEN 2 * run + 1 ELSE run
    <3>1. char \in Char /\ read' = read + 1 /\ read' \in 0..Len(Word)
      BY <2>2 DEF ReadOther
    <3>2. Decode(count, char) = Slashes(run) \o <<char>>
      BY DecodeQuote DEF Decode
    <3>3. ~Closes(count, char)
      BY DEF Closes
    <3>4. decoded' = decoded \o (Slashes(run) \o <<char>>) /\ run' = 0 /\ isClosed' = FALSE
      BY <2>2, <3>2, <3>3 DEF ReadOther, Write, Closes
    <3>5. SubSeq(Word, 1, read') = (decoded \o Slashes(run)) \o <<char>>
      BY <2>2, NextPrefix DEF ReadOther
    <3>6. (decoded \o Slashes(run)) \o <<char>> = decoded \o (Slashes(run) \o <<char>>)
      BY <3>1, SlashesType, ConcatAssociative
    <3>7. decoded' \in Seq(Char)
      BY <3>1, <3>4, SlashesType
    <3>8. decoded' \o Slashes(0) = decoded'
      BY <3>7 DEF Slashes
    <3>9. decoded' \o Slashes(run') = SubSeq(Word, 1, read')
      BY <3>4, <3>5, <3>6, <3>8
    <3> QED BY <3>1, <3>4, <3>7, <3>9
  <2>3. CASE End
    <3>1. decoded' = decoded \o Slashes(run) /\ isClosed' /\ run' = 0 /\ read' = read
      BY <2>3, DecodeEnd DEF End, Write
    <3>2. SubSeq(Word, 1, Len(Word)) = Word
      BY Types
    <3> QED BY <2>3, <3>1, <3>2, SlashesType DEF End
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec
=============================================================================
