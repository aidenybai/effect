----------------------- MODULE PercentEncodingProofs -------------------------
EXTENDS PercentEncoding, SequenceTheorems, TLAPS

LEMMA Prefix ==
  ASSUME NEW n \in 1..Len(Word)
  PROVE  /\ Word[n] \in Byte
         /\ SubSeq(Word, 1, n - 1) \in Seq(Byte)
         /\ Append(SubSeq(Word, 1, n - 1), Word[n]) = SubSeq(Word, 1, n)
  BY Types

LEMMA Heads ==
  ASSUME NEW S, NEW a \in S, NEW b \in S, NEW c \in S
  PROVE  /\ Head(<<a, b, c>>) = a /\ Tail(<<a, b, c>>) = <<b, c>>
         /\ Head(<<a, b>>) = a /\ Tail(<<a, b>>) = <<b>>
         /\ Append(<<a>>, b) = <<a, b>>
  OBVIOUS

THEOREM Invariance == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. SubSeq(Word, 1, 0) = <<>>
    BY Types
  <2> QED BY <2>1, Types DEF Init, Inv, Between
<1>2. ASSUME Inv, [Next]_vars PROVE Inv'
  <2>1. CASE Write
    <3>1. Between
      BY <1>2, <2>1 DEF Write, Inv, Within, Encode
    <3>2. written' \in 1..Len(Word) /\ written' - 1 = written
      BY <1>2, <2>1, Types DEF Write, Inv
    <3>3. Within'
      BY <2>1, <3>1, <3>2 DEF Write, Between, Within
    <3> QED BY <3>2, <3>3 DEF Inv
  <2>2. CASE Read
    <3>1. Within
      BY <1>2, <2>2 DEF Read, Inv, Between
    <3>2. written \in 1..Len(Word) /\ written' = written
      BY <1>2, <2>2, <3>1, Types DEF Read, Inv, Within
    <3> DEFINE byte == Word[written]
    <3>3. byte \in Byte /\ read \in Seq(Byte) /\ Append(read, byte) = SubSeq(Word, 1, written)
      BY <3>1, <3>2, Prefix DEF Within
    <3>4. High(byte) # Percent /\ Low(byte) # Percent /\ Join(High(byte), Low(byte)) = byte
      BY <3>3, Types
    <3> DEFINE Character == Byte \cup {Percent}
    <3>9. Percent \in Character /\ High(byte) \in Character /\ Low(byte) \in Character
      BY <3>3, Types
    <3>10. /\ Head(<<Percent, High(byte), Low(byte)>>) = Percent
           /\ Tail(<<Percent, High(byte), Low(byte)>>) = <<High(byte), Low(byte)>>
           /\ Head(<<High(byte), Low(byte)>>) = High(byte)
           /\ Tail(<<High(byte), Low(byte)>>) = <<Low(byte)>>
           /\ Append(<<Percent>>, High(byte)) = <<Percent, High(byte)>>
      BY <3>9, Heads
    <3>5. CASE digits = <<>> /\ wire = Encode(byte) /\ byte \in Safe
      <4>1. Head(wire) = byte /\ Tail(wire) = <<>> /\ byte # Percent
        BY <3>5, Types DEF Encode
      <4>2. Between'
        BY <2>2, <3>2, <3>3, <3>5, <4>1 DEF Read, Between
      <4> QED BY <3>2, <4>2 DEF Inv
    <3>6. CASE digits = <<>> /\ wire = Encode(byte) /\ byte \notin Safe
      <4>1. Head(wire) = Percent /\ Tail(wire) = <<High(byte), Low(byte)>>
        <5>1. wire = <<Percent, High(byte), Low(byte)>>
          BY <3>6 DEF Encode
        <5> QED BY <3>10, <5>1
      <4>2. digits' = <<Percent>> /\ wire' = <<High(byte), Low(byte)>> /\ read' = read
        BY <2>2, <3>6, <4>1 DEF Read
      <4>3. Within'
        BY <3>1, <3>2, <4>2 DEF Within
      <4> QED BY <3>2, <4>3 DEF Inv
    <3>7. CASE digits = <<Percent>> /\ wire = <<High(byte), Low(byte)>>
      <4>1. digits' = <<Percent, High(byte)>> /\ wire' = <<Low(byte)>> /\ read' = read
        BY <2>2, <3>7, <3>10 DEF Read
      <4>2. Within'
        BY <3>1, <3>2, <4>1 DEF Within
      <4> QED BY <3>2, <4>2 DEF Inv
    <3>8. CASE digits = <<Percent, High(byte)>> /\ wire = <<Low(byte)>>
      <4>1. digits' = <<>> /\ wire' = <<>> /\ read' = Append(read, byte)
        BY <2>2, <3>4, <3>8 DEF Read
      <4>2. Between'
        BY <3>2, <3>3, <4>1 DEF Between
      <4> QED BY <3>2, <4>2 DEF Inv
    <3> QED BY <3>1, <3>5, <3>6, <3>7, <3>8 DEF Within
  <2>3. CASE UNCHANGED vars
    BY <1>2, <2>3 DEF vars, Inv, Between, Within
  <2> QED BY <1>2, <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NoSeparator /\ RoundTrip)
<1>1. Inv => NoSeparator
  <2> SUFFICES ASSUME Inv PROVE NoSeparator
    OBVIOUS
  <2>1. CASE Between
    BY <2>1 DEF Between, NoSeparator
  <2>2. CASE Within
    <3>1. Word[written] \in Byte
      BY <2>2, Types DEF Inv, Within
    <3> QED BY <2>2, <3>1, Types DEF Within, NoSeparator, Encode
  <2> QED BY <2>1, <2>2 DEF Inv
<1>2. Inv => RoundTrip
  <2> SUFFICES ASSUME Inv, written = Len(Word), wire = <<>> PROVE read = Word /\ digits = <<>>
    BY DEF RoundTrip
  <2>1. Between
    BY DEF Inv, Within, Encode
  <2>2. SubSeq(Word, 1, Len(Word)) = Word
    BY Types
  <2> QED BY <2>1, <2>2 DEF Between
<1> QED BY <1>1, <1>2, Invariance, PTL
=============================================================================
