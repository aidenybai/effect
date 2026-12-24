---------------------------- MODULE EscapeProofs ----------------------------
EXTENDS Escape, SequenceTheorems, TLAPS

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. token \in Seq(Characters)
  <2>1. \A n \in Nat : [1..n -> Characters] \subseteq Seq(Characters)
    BY SeqDef
  <2> QED BY <2>1 DEF Init
<1> QED BY <1>1, LenProperties DEF Init, Inv, TypeOK

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, Inv, TypeOK
<1> SUFFICES ASSUME Inv, Next PROVE Inv'
  BY <1>1
<1> DEFINE current == token[written + 1]
<1>2. /\ Len(token) \in Nat /\ Len(escaped) \in Nat /\ written \in Nat /\ token' = token
      /\ written < Len(token) /\ written + 1 \in 1..Len(token) /\ current \in Characters
  <2>1. Len(token) \in Nat /\ Len(escaped) \in Nat /\ written \in Nat /\ token' = token /\ written < Len(token)
    BY LenProperties DEF Next, Start, Finish, Inv, TypeOK
  <2> QED BY <2>1, ElementOfSeq DEF Inv, TypeOK
<1>3. ASSUME NEW character \in Characters, character # Slash, escaped' = Append(escaped, character)
      PROVE escaped' \in Seq(Characters) /\ \A index \in 1..Len(escaped') : escaped'[index] # Slash
  <2>1. escaped \in Seq(Characters) /\ \A index \in 1..Len(escaped) : escaped[index] # Slash
    BY DEF Inv, TypeOK
  <2>2. /\ escaped' \in Seq(Characters) /\ Len(escaped') = Len(escaped) + 1
        /\ \A index \in 1..Len(escaped) : escaped'[index] = escaped[index]
        /\ escaped'[Len(escaped) + 1] = character
    BY <1>3, <2>1, AppendProperties
  <2> QED BY <1>2, <1>3, <2>1, <2>2
<1>4. ASSUME read' = Append(read, current)
      PROVE /\ read' \in Seq(Characters) /\ Len(read') = written + 1
            /\ \A index \in 1..(written + 1) : read'[index] = token[index]
  <2>1. read \in Seq(Characters) /\ Len(read) = written /\ \A index \in 1..written : read[index] = token[index]
    BY DEF Inv, TypeOK
  <2>2. /\ read' \in Seq(Characters) /\ Len(read') = Len(read) + 1
        /\ \A index \in 1..Len(read) : read'[index] = read[index]
        /\ read'[Len(read) + 1] = current
    BY <1>2, <1>4, <2>1, AppendProperties
  <2> QED BY <1>2, <2>1, <2>2
<1>5. CASE Start /\ IsCoded(current)
  <2>1. inCode' = TRUE /\ read' = read /\ written' = written /\ escaped' = Append(escaped, Tilde)
    BY <1>5 DEF Start, Write, Read
  <2>2. escaped' \in Seq(Characters) /\ \A index \in 1..Len(escaped') : escaped'[index] # Slash
    BY <1>3, <2>1, Distinct
  <2> QED BY <1>2, <1>5, <2>1, <2>2 DEF Inv, TypeOK, IsCoded
<1>6. CASE Start /\ ~IsCoded(current)
  <2>1. inCode' = FALSE /\ read' = Append(read, current) /\ written' = written + 1 /\ escaped' = Append(escaped, current)
    BY <1>6 DEF Start, Write, Read, IsCoded, Inv, TypeOK
  <2>2. escaped' \in Seq(Characters) /\ \A index \in 1..Len(escaped') : escaped'[index] # Slash
    BY <1>2, <1>3, <1>6, <2>1 DEF IsCoded
  <2> QED BY <1>2, <1>4, <2>1, <2>2 DEF Inv, TypeOK
<1>7. CASE Finish
  <2>1. IsCoded(current) /\ Decode(Code(current)) = current /\ Code(current) \in Characters /\ Code(current) # Slash
    BY <1>7, Distinct DEF Finish, Inv, IsCoded, Code, Decode
  <2>2. /\ inCode' = FALSE /\ read' = Append(read, current) /\ written' = written + 1
        /\ escaped' = Append(escaped, Code(current))
    BY <1>7, <2>1 DEF Finish, Write, Read
  <2>3. escaped' \in Seq(Characters) /\ \A index \in 1..Len(escaped') : escaped'[index] # Slash
    BY <1>3, <2>1, <2>2
  <2> QED BY <1>2, <1>4, <2>2, <2>3 DEF Inv, TypeOK
<1> QED BY <1>5, <1>6, <1>7 DEF Next

THEOREM Inductive == Spec => []Inv
BY Initial, Preserved, PTL DEF Spec

THEOREM Correctness == Spec => []RoundTrip
<1>1. Inv => RoundTrip
  BY SeqEqual, LenProperties DEF Inv, TypeOK, RoundTrip
<1> QED BY <1>1, Inductive, PTL
=============================================================================
