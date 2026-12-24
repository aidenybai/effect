---------------------------- MODULE LinesProofs ----------------------------
EXTENDS Lines, SequenceTheorems, TLAPS

Types ==
  /\ text \in Seq(Codes) /\ index \in Nat /\ index <= Len(text) /\ done \in BOOLEAN
  /\ line \in Seq(Codes) /\ piece \in Seq(Codes) /\ out \in Seq(Codes)
  /\ done => index = Len(text)
Inv == Types /\ Joined /\ OneLine /\ Whole

LEMMA TextsAreSequences == \A t \in Texts : t \in Seq(Codes)
  BY ConstantsRight DEF Texts

LEMMA Starting ==
  ASSUME NEW t \in Texts, Start(t)
  PROVE  Inv
<1>1. text \in Seq(Codes) /\ Len(text) \in Nat
  BY TextsAreSequences DEF Start
<1>2. SubSeq(text, 1, 0) = <<>> /\ <<>> \in Seq(Codes) /\ Len(<<>>) = 0
  BY <1>1
<1>3. OneLine
  <2>1. piece = line \o <<>> /\ \A j \in 1..Len(line) : FALSE
    BY <1>2 DEF Start
  <2> QED BY <2>1 DEF OneLine
<1> QED BY <1>1, <1>2, <1>3 DEF Start, Inv, Types, Joined, Whole

LEMMA Taking ==
  ASSUME Inv, TakeLine
  PROVE  Inv' /\ index' > index
<1>1. PICK e \in index..Len(text) :
       /\ \A j \in (index + 1)..e : ~IsBreak(text[j])
       /\ e < Len(text) => IsBreak(text[e + 1])
       /\ line' = SubSeq(text, index + 1, e)
       /\ piece' = SubSeq(text, index + 1, e + Width(e))
       /\ out' = out \o SubSeq(text, index + 1, e + Width(e))
       /\ index' = e + Width(e)
  BY DEF TakeLine
<1>2. /\ text \in Seq(Codes) /\ index \in Nat /\ Len(text) \in Nat /\ e \in Nat /\ index <= e /\ e <= Len(text)
      /\ index < Len(text) /\ text' = text /\ done' = done /\ ~done
  BY DEF Inv, Types, TakeLine
<1>3. /\ Width(e) \in 0..2 /\ e + Width(e) <= Len(text) /\ index < e + Width(e)
      /\ (Width(e) = 0 <=> e = Len(text))
      /\ (Width(e) = 2 => text[e + 1] = CR /\ text[e + 2] = LF)
      /\ (Width(e) = 1 => ~(e + 1 < Len(text) /\ text[e + 1] = CR /\ text[e + 2] = LF))
  BY <1>2 DEF Width
<1> DEFINE w == Width(e)  break == SubSeq(text, e + 1, e + w)
<1>4. /\ line' \in Seq(Codes) /\ Len(line') = e - index /\ \A j \in 1..(e - index) : line'[j] = text[index + j]
      /\ piece' \in Seq(Codes) /\ Len(piece') = e + w - index
      /\ \A j \in 1..(e + w - index) : piece'[j] = text[index + j]
      /\ break \in Seq(Codes) /\ Len(break) = w /\ \A j \in 1..w : break[j] = text[e + j]
  <2>1. \A a, b \in Nat : a <= b /\ b <= Len(text) =>
          LET part == SubSeq(text, a + 1, b) IN
          /\ part \in Seq(Codes) /\ Len(part) = b - a
          /\ \A j \in 1..(b - a) : part[j] = text[a + j]
    BY <1>2
  <2>2. w \in Nat /\ e + w \in Nat /\ index <= e + w /\ (e + w) - e = w
    BY <1>2, <1>3
  <2>3. line' = SubSeq(text, index + 1, e) /\ piece' = SubSeq(text, index + 1, e + w)
    BY <1>1
  <2> HIDE DEF w
  <2>4. line' \in Seq(Codes) /\ Len(line') = e - index /\ \A j \in 1..(e - index) : line'[j] = text[index + j]
    BY <1>2, <2>1, <2>3
  <2>5. /\ piece' \in Seq(Codes) /\ Len(piece') = e + w - index
        /\ \A j \in 1..(e + w - index) : piece'[j] = text[index + j]
    BY <1>2, <1>3, <2>1, <2>2, <2>3 DEF w
  <2>6. break \in Seq(Codes) /\ Len(break) = w /\ \A j \in 1..w : break[j] = text[e + j]
    BY <1>2, <1>3, <2>1, <2>2 DEF w
  <2> QED BY <2>4, <2>5, <2>6
<1>5. out' = SubSeq(text, 1, e + w) /\ out' \in Seq(Codes)
  <2>1. out = SubSeq(text, 1, index)
    BY DEF Inv, Joined
  <2>2. SubSeq(text, 1, index) \o SubSeq(text, index + 1, e + w) = SubSeq(text, 1, e + w)
    <3> DEFINE a == SubSeq(text, 1, index)  b == SubSeq(text, index + 1, e + w)  c == SubSeq(text, 1, e + w)
    <3>1. /\ a \in Seq(Codes) /\ Len(a) = index /\ \A j \in 1..index : a[j] = text[j]
          /\ b \in Seq(Codes) /\ Len(b) = e + w - index /\ \A j \in 1..(e + w - index) : b[j] = text[index + j]
          /\ c \in Seq(Codes) /\ Len(c) = e + w /\ \A j \in 1..(e + w) : c[j] = text[j]
      BY <1>2, <1>3
    <3>2. /\ a \o b \in Seq(Codes) /\ Len(a \o b) = e + w
          /\ \A j \in 1..(e + w) : (a \o b)[j] = IF j <= index THEN a[j] ELSE b[j - index]
      BY <1>2, <1>3, <3>1
    <3>3. \A j \in 1..(e + w) : (a \o b)[j] = c[j]
      BY <1>2, <1>3, <3>1, <3>2
    <3> QED BY <3>1, <3>2, <3>3, SeqEqual
  <2> QED BY <1>1, <1>2, <1>3, <2>1, <2>2
<1>6. OneLine'
  <2>1. \A j \in 1..Len(line') : ~IsBreak(line'[j])
    BY <1>1, <1>2, <1>4
  <2>2. piece' = line' \o break
    <3>1. /\ line' \o break \in Seq(Codes) /\ Len(line' \o break) = e + w - index
          /\ \A j \in 1..(e + w - index) : (line' \o break)[j] = IF j <= e - index THEN line'[j] ELSE break[j - (e - index)]
      BY <1>2, <1>3, <1>4
    <3>2. \A j \in 1..(e + w - index) : (line' \o break)[j] = piece'[j]
      BY <1>2, <1>3, <1>4, <3>1
    <3> QED BY <1>4, <3>1, <3>2, SeqEqual
  <2>3. break \in {<<>>, <<CR>>, <<LF>>, <<CR, LF>>}
    <3>1. CASE w = 0
      BY <1>4, <3>1
    <3>2. CASE w = 1
      <4>1. break[1] = CR \/ break[1] = LF
        BY <1>1, <1>3, <1>4, <3>2 DEF IsBreak
      <4> QED BY <1>4, <3>2, <4>1
    <3>3. CASE w = 2
      <4>1. break[1] = CR /\ break[2] = LF
        BY <1>3, <1>4, <3>3
      <4> QED BY <1>4, <3>3, <4>1
    <3> QED BY <1>3, <3>1, <3>2, <3>3
  <2> HIDE DEF break
  <2> QED BY <2>1, <2>2, <2>3 DEF OneLine
<1>7. Whole'
  <2>1. index' = e + w /\ text' = text
    BY <1>1, <1>2
  <2>2. CASE w = 0
    BY <1>2, <1>3, <2>1, <2>2 DEF Whole
  <2>3. CASE w = 1
    <3>1. index' = e + 1 /\ index' + 1 = e + 2
      BY <1>2, <2>1, <2>3
    <3> QED BY <1>2, <1>3, <2>1, <2>3, <3>1 DEF Whole
  <2>4. CASE w = 2
    <3>1. index' = e + 2 /\ text[e + 2] = LF /\ LF # CR
      BY <1>3, <2>1, <2>4 DEF LF, CR
    <3> QED BY <2>1, <3>1 DEF Whole
  <2> QED BY <1>3, <2>2, <2>3, <2>4
<1>8. Types' /\ Joined'
  <2>1. index' = e + w /\ index' \in Nat /\ index' <= Len(text) /\ ~done'
    BY <1>1, <1>2, <1>3
  <2>2. out' = SubSeq(text', 1, index') /\ out' \in Seq(Codes)
    BY <1>2, <1>5, <2>1
  <2>3. Types'
    <3>1. line' \in Seq(Codes) /\ piece' \in Seq(Codes)
      BY <1>4
    <3>2. text' \in Seq(Codes) /\ index' <= Len(text') /\ done' \in BOOLEAN /\ (done' => index' = Len(text'))
      BY <1>2, <2>1 DEF Inv, Types
    <3> QED BY <2>1, <2>2, <3>1, <3>2 DEF Types
  <2> QED BY <2>1, <2>2, <2>3 DEF Joined
<1> QED BY <1>1, <1>2, <1>3, <1>6, <1>7, <1>8 DEF Inv

LEMMA Finishing ==
  ASSUME Inv, Finish
  PROVE  Inv'
<1>1. index = Len(text) /\ UNCHANGED <<text, index, line, piece, out>> /\ done'
  BY DEF Finish, Inv, Types
<1>2. SubSeq(text, 1, Len(text)) = text
  BY DEF Inv, Types
<1> QED BY <1>1, <1>2 DEF Finish, Inv, Types, Joined, OneLine, Whole

THEOREM Safe == Spec => [](Joined /\ OneLine /\ Whole) /\ Advances
<1>1. Init => Inv
  BY Starting DEF Init
<1>2. Inv /\ Again => Inv'
  <2> SUFFICES ASSUME Inv, Again PROVE Inv'
    OBVIOUS
  <2>1. PICK t \in Texts : /\ text' = t /\ index' = 0 /\ line' = <<>> /\ piece' = <<>> /\ out' = <<>>
                           /\ done' = FALSE
    BY DEF Again
  <2>2. text' \in Seq(Codes) /\ Len(text') \in Nat
    BY <2>1, TextsAreSequences
  <2>3. SubSeq(text', 1, 0) = <<>> /\ <<>> \in Seq(Codes) /\ Len(<<>>) = 0
    BY <2>2
  <2>4. OneLine'
    <3>1. piece' = line' \o <<>> /\ \A j \in 1..Len(line') : FALSE
      BY <2>1, <2>3
    <3> QED BY <3>1 DEF OneLine
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Inv, Types, Joined, Whole
<1>3. Inv /\ UNCHANGED vars => Inv'
  BY DEF Inv, Types, Joined, OneLine, Whole, vars
<1>4. Inv /\ [Next]_vars => Inv'
  BY <1>2, <1>3, Taking, Finishing DEF Next
<1>5. Inv /\ [Next]_vars => [~done /\ ~done' => index' > index]_vars
  BY Taking DEF Next, Finish, Again
<1>6. Inv => Joined /\ OneLine /\ Whole
  BY DEF Inv
<1> QED BY <1>1, <1>4, <1>5, <1>6, PTL DEF Spec, Advances
=============================================================================
