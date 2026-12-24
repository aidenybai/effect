----------------------------- MODULE ChunkProofs -----------------------------
EXTENDS Chunk, SequenceTheorems, TLAPS

THEOREM ReverseType == ASSUME NEW S, NEW s \in Seq(S) PROVE Reverse(s) \in Seq(S) /\ Len(Reverse(s)) = Len(s)
<1>1. Len(s) \in Nat /\ \A i \in 1..Len(s) : s[i] \in S /\ Len(s) + 1 - i \in 1..Len(s)
  OBVIOUS
<1> QED BY <1>1 DEF Reverse

THEOREM WindowType ==
  ASSUME NEW S, NEW s \in Seq(S), NEW offset \in Nat, NEW length \in Nat, offset + length <= Len(s)
  PROVE  /\ Window(s, offset, length) \in Seq(S)
         /\ Len(Window(s, offset, length)) = length
         /\ \A i \in 1..length : Window(s, offset, length)[i] = s[offset + i]
<1>1. Len(s) \in Nat
  OBVIOUS
<1>2. \A i \in (offset + 1)..(offset + length) : s[i] \in S
  BY <1>1
<1> QED BY <1>1, <1>2, SubSeqProperties DEF Window

(* take and drop are windows, so what holds for windows holds for both. *)
THEOREM TakeDropAreWindows ==
  ASSUME NEW S, NEW s \in Seq(S), NEW n \in 0..Len(s)
  PROVE  Take(s, n) = Window(s, 0, n) /\ Drop(s, n) = Window(s, n, Len(s) - n)
BY DEF Take, Drop, Window

THEOREM TakeDropType ==
  ASSUME NEW S, NEW s \in Seq(S), NEW n \in 0..Len(s)
  PROVE  /\ Take(s, n) \in Seq(S) /\ Len(Take(s, n)) = n /\ \A i \in 1..n : Take(s, n)[i] = s[i]
         /\ Drop(s, n) \in Seq(S) /\ Len(Drop(s, n)) = Len(s) - n
         /\ \A i \in 1..(Len(s) - n) : Drop(s, n)[i] = s[n + i]
<1>1. Len(s) \in Nat /\ n \in Nat /\ Len(s) - n \in Nat /\ 0 + n <= Len(s) /\ n + (Len(s) - n) <= Len(s) /\ 0 \in Nat
  OBVIOUS
<1>2. /\ Window(s, 0, n) \in Seq(S) /\ Len(Window(s, 0, n)) = n
      /\ \A i \in 1..n : Window(s, 0, n)[i] = s[0 + i]
  BY <1>1, WindowType
<1>3. /\ Window(s, n, Len(s) - n) \in Seq(S) /\ Len(Window(s, n, Len(s) - n)) = Len(s) - n
      /\ \A i \in 1..(Len(s) - n) : Window(s, n, Len(s) - n)[i] = s[n + i]
  BY <1>1, WindowType
<1> QED BY <1>1, <1>2, <1>3, TakeDropAreWindows

THEOREM TypeInvariant == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_chunks => TypeOK'
  <2> SUFFICES ASSUME TypeOK, Next PROVE TypeOK'
    BY DEF TypeOK
  <2>1. \A slot \in Versions : \A value \in Seq(Elements) : Put(slot, value) => TypeOK'
    BY DEF TypeOK, Put
  <2>2. ASSUME NEW self \in Versions, NEW that \in Versions
        PROVE  /\ chunks[self] \o chunks[that] \in Seq(Elements)
               /\ \A piece \in Pieces : chunks[self] \o piece \in Seq(Elements) /\ piece \o chunks[self] \in Seq(Elements)
               /\ Reverse(chunks[self]) \in Seq(Elements)
               /\ \A n \in 0..Len(chunks[self]) :
                    Take(chunks[self], n) \in Seq(Elements) /\ Drop(chunks[self], n) \in Seq(Elements)
    <3>1. chunks[self] \in Seq(Elements) /\ chunks[that] \in Seq(Elements) /\ Len(chunks[self]) \in Nat
      BY DEF TypeOK
    <3>2. ASSUME NEW n \in 0..Len(chunks[self])
          PROVE  Take(chunks[self], n) \in Seq(Elements) /\ Drop(chunks[self], n) \in Seq(Elements)
      BY <3>1, TakeDropType
    <3>3. \A piece \in Pieces : piece \in Seq(Elements)
      <4>1. \A n \in Nat : [1..n -> Elements] \subseteq Seq(Elements)
        BY SeqDef
      <4> QED BY <4>1 DEF Pieces
    <3> QED BY <3>1, <3>2, <3>3, ReverseType
  <2> QED BY <2>1, <2>2 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Isolation == Spec => [][Isolated]_chunks
<1>1. TypeOK /\ [Next]_chunks => [Isolated]_chunks
  BY DEF TypeOK, Next, Put, Isolated
<1> QED BY <1>1, TypeInvariant, PTL DEF Spec

(* appendAll moves the brackets of a concatenation, as its four rotations do. *)
THEOREM Rotations ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S), NEW c \in Seq(S), NEW d \in Seq(S)
  PROVE  /\ (a \o b) \o c = a \o (b \o c)
         /\ (a \o (b \o c)) \o d = a \o (b \o (c \o d))
         /\ (a \o (b \o c)) \o d = (a \o b) \o (c \o d)
         /\ a \o ((b \o c) \o d) = ((a \o b) \o c) \o d
         /\ a \o ((b \o c) \o d) = (a \o b) \o (c \o d)
<1>1. \A x, y, z \in Seq(S) : (x \o y) \o z = x \o (y \o z)
  <2> SUFFICES ASSUME NEW x \in Seq(S), NEW y \in Seq(S), NEW z \in Seq(S) PROVE (x \o y) \o z = x \o (y \o z)
    OBVIOUS
  <2> QED BY ConcatAssociative
<1>2. a \o b \in Seq(S) /\ b \o c \in Seq(S) /\ c \o d \in Seq(S)
  OBVIOUS
<1> QED BY <1>1, <1>2

(* take and drop look for the side of a concatenation that they cut. *)
THEOREM CutConcat ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S), NEW n \in 0..(Len(a) + Len(b))
  PROVE  /\ n > Len(a) => Take(a \o b, n) = a \o Take(b, n - Len(a))
         /\ n <= Len(a) => Take(a \o b, n) = Take(a, n)
         /\ n > Len(a) => Drop(a \o b, n) = Drop(b, n - Len(a))
         /\ n <= Len(a) => Drop(a \o b, n) = Drop(a, n) \o b
<1>1. a \o b \in Seq(S) /\ Len(a \o b) = Len(a) + Len(b) /\ Len(a) \in Nat /\ Len(b) \in Nat
  OBVIOUS
<1>2. \A i \in 1..(Len(a) + Len(b)) : (a \o b)[i] = IF i <= Len(a) THEN a[i] ELSE b[i - Len(a)]
  BY ConcatProperties
<1>3. /\ Take(a \o b, n) \in Seq(S) /\ Len(Take(a \o b, n)) = n
      /\ \A i \in 1..n : Take(a \o b, n)[i] = (a \o b)[i]
  BY <1>1, TakeDropType
<1>4. /\ Drop(a \o b, n) \in Seq(S) /\ Len(Drop(a \o b, n)) = Len(a) + Len(b) - n
      /\ \A i \in 1..(Len(a) + Len(b) - n) : Drop(a \o b, n)[i] = (a \o b)[n + i]
  BY <1>1, TakeDropType
<1>5. ASSUME n > Len(a) PROVE Take(a \o b, n) = a \o Take(b, n - Len(a)) /\ Drop(a \o b, n) = Drop(b, n - Len(a))
  <2> DEFINE m == n - Len(a)
             t == Take(b, m)
             d == Drop(b, m)
  <2>1. m \in 0..Len(b)
    BY <1>1, <1>5
  <2>2. /\ t \in Seq(S) /\ Len(t) = m /\ \A i \in 1..m : t[i] = b[i]
        /\ d \in Seq(S) /\ Len(d) = Len(b) - m /\ \A i \in 1..(Len(b) - m) : d[i] = b[m + i]
    BY <1>1, <2>1, TakeDropType
  <2>3. a \o t \in Seq(S) /\ Len(a \o t) = n
    BY <1>1, <2>1, <2>2
  <2>4. \A i \in 1..n : (a \o t)[i] = IF i <= Len(a) THEN a[i] ELSE t[i - Len(a)]
    BY <1>1, <2>1, <2>2, ConcatProperties
  <2> HIDE DEF t, d
  <2>5. \A i \in 1..n : (a \o t)[i] = Take(a \o b, n)[i]
    BY <1>1, <1>2, <1>3, <2>1, <2>2, <2>4
  <2>6. Take(a \o b, n) = a \o t
    BY <1>3, <2>3, <2>5, SeqEqual
  <2>7. \A i \in 1..(Len(b) - m) : d[i] = Drop(a \o b, n)[i]
    BY <1>1, <1>2, <1>4, <1>5, <2>1, <2>2
  <2>8. Drop(a \o b, n) = d
    BY <1>1, <1>4, <2>1, <2>2, <2>7, SeqEqual
  <2> QED BY <2>6, <2>8 DEF t, d
<1>6. ASSUME n <= Len(a) PROVE Take(a \o b, n) = Take(a, n) /\ Drop(a \o b, n) = Drop(a, n) \o b
  <2> DEFINE t == Take(a, n)
             d == Drop(a, n)
  <2>1. n \in 0..Len(a)
    BY <1>1, <1>6
  <2>2. /\ t \in Seq(S) /\ Len(t) = n /\ \A i \in 1..n : t[i] = a[i]
        /\ d \in Seq(S) /\ Len(d) = Len(a) - n /\ \A i \in 1..(Len(a) - n) : d[i] = a[n + i]
    BY <1>1, <2>1, TakeDropType
  <2>3. d \o b \in Seq(S) /\ Len(d \o b) = Len(a) - n + Len(b)
    BY <1>1, <2>1, <2>2
  <2>4. \A i \in 1..(Len(a) - n + Len(b)) : (d \o b)[i] = IF i <= Len(a) - n THEN d[i] ELSE b[i - (Len(a) - n)]
    BY <1>1, <2>1, <2>2, ConcatProperties
  <2> HIDE DEF t, d
  <2>5. Take(a \o b, n) = t
    BY <1>1, <1>2, <1>3, <2>1, <2>2, SeqEqual
  <2>6. \A i \in 1..(Len(a) - n + Len(b)) : (d \o b)[i] = Drop(a \o b, n)[i]
    BY <1>1, <1>2, <1>4, <2>1, <2>2, <2>4
  <2>7. Drop(a \o b, n) = d \o b
    BY <1>1, <1>4, <2>1, <2>3, <2>6, SeqEqual
  <2> QED BY <2>5, <2>7 DEF t, d
<1> QED BY <1>5, <1>6

(* A slice of a slice is a slice of the same chunk. *)
THEOREM WindowOfWindow ==
  ASSUME NEW S, NEW s \in Seq(S), NEW offset \in Nat, NEW length \in Nat, offset + length <= Len(s), NEW n \in 0..length
  PROVE  /\ Take(Window(s, offset, length), n) = Window(s, offset, n)
         /\ Drop(Window(s, offset, length), n) = Window(s, offset + n, length - n)
<1> DEFINE w == Window(s, offset, length)
<1>1. Len(s) \in Nat /\ offset + n \in Nat /\ length - n \in Nat /\ offset + n + (length - n) <= Len(s)
  OBVIOUS
<1>2. w \in Seq(S) /\ Len(w) = length /\ \A i \in 1..length : w[i] = s[offset + i]
  BY WindowType
<1>3. /\ Take(w, n) \in Seq(S) /\ Len(Take(w, n)) = n /\ \A i \in 1..n : Take(w, n)[i] = w[i]
      /\ Drop(w, n) \in Seq(S) /\ Len(Drop(w, n)) = length - n /\ \A i \in 1..(length - n) : Drop(w, n)[i] = w[n + i]
  <2> HIDE DEF w
  <2>1. n \in 0..Len(w) /\ 0 + n <= Len(w) /\ n + (length - n) <= Len(w) /\ length - n \in Nat
    BY <1>2
  <2> QED BY <1>2, <2>1, TakeDropType
<1>4. /\ Window(s, offset, n) \in Seq(S) /\ Len(Window(s, offset, n)) = n
      /\ \A i \in 1..n : Window(s, offset, n)[i] = s[offset + i]
  BY <1>1, WindowType
<1>5. /\ Window(s, offset + n, length - n) \in Seq(S) /\ Len(Window(s, offset + n, length - n)) = length - n
      /\ \A i \in 1..(length - n) : Window(s, offset + n, length - n)[i] = s[offset + n + i]
  BY <1>1, WindowType
<1> HIDE DEF w
<1>6. Take(w, n) = Window(s, offset, n)
  BY <1>1, <1>2, <1>3, <1>4, SeqEqual
<1>7. Drop(w, n) = Window(s, offset + n, length - n)
  <2>1. \A i \in 1..(length - n) : Drop(w, n)[i] = Window(s, offset + n, length - n)[i]
    BY <1>1, <1>2, <1>3, <1>5
  <2> QED BY <1>3, <1>5, <2>1, SeqEqual
<1> QED BY <1>6, <1>7 DEF w

(* reverse swaps the sides of a concatenation, and undoes itself. *)
THEOREM ReverseConcat ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S)
  PROVE  Reverse(a \o b) = Reverse(b) \o Reverse(a)
<1>1. a \o b \in Seq(S) /\ Len(a \o b) = Len(a) + Len(b) /\ Len(a) \in Nat /\ Len(b) \in Nat
  OBVIOUS
<1>2. \A i \in 1..(Len(a) + Len(b)) : (a \o b)[i] = IF i <= Len(a) THEN a[i] ELSE b[i - Len(a)]
  BY ConcatProperties
<1>3. /\ Reverse(a) \in Seq(S) /\ Len(Reverse(a)) = Len(a) /\ Reverse(b) \in Seq(S) /\ Len(Reverse(b)) = Len(b)
      /\ Reverse(a \o b) \in Seq(S) /\ Len(Reverse(a \o b)) = Len(a) + Len(b)
  BY <1>1, ReverseType
<1>4. Reverse(b) \o Reverse(a) \in Seq(S) /\ Len(Reverse(b) \o Reverse(a)) = Len(a) + Len(b)
  BY <1>1, <1>3
<1>5. \A i \in 1..(Len(a) + Len(b)) :
        (Reverse(b) \o Reverse(a))[i] = IF i <= Len(b) THEN Reverse(b)[i] ELSE Reverse(a)[i - Len(b)]
  BY <1>1, <1>3, ConcatProperties
<1>6. (\A i \in 1..Len(b) : Reverse(b)[i] = b[Len(b) + 1 - i]) /\ (\A i \in 1..Len(a) : Reverse(a)[i] = a[Len(a) + 1 - i])
  BY DEF Reverse
<1>7. \A i \in 1..(Len(a) + Len(b)) : Reverse(a \o b)[i] = (a \o b)[Len(a) + Len(b) + 1 - i]
  BY <1>1 DEF Reverse
<1>8. ASSUME NEW i \in 1..(Len(a) + Len(b)) PROVE Reverse(a \o b)[i] = (Reverse(b) \o Reverse(a))[i]
  <2>1. CASE i <= Len(b)
    <3>1. i \in 1..Len(b) /\ Len(a) + Len(b) + 1 - i \in 1..(Len(a) + Len(b)) /\ ~(Len(a) + Len(b) + 1 - i <= Len(a))
          /\ Len(a) + Len(b) + 1 - i - Len(a) = Len(b) + 1 - i
      BY <1>1, <2>1
    <3> QED BY <1>2, <1>5, <1>6, <1>7, <2>1, <3>1
  <2>2. CASE i > Len(b)
    <3>1. i - Len(b) \in 1..Len(a) /\ Len(a) + Len(b) + 1 - i \in 1..(Len(a) + Len(b)) /\ Len(a) + Len(b) + 1 - i <= Len(a)
          /\ Len(a) + 1 - (i - Len(b)) = Len(a) + Len(b) + 1 - i /\ ~(i <= Len(b))
      BY <1>1, <2>2
    <3> QED BY <1>2, <1>5, <1>6, <1>7, <3>1
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>3, <1>4, <1>8, SeqEqual

THEOREM ReverseReverse == ASSUME NEW S, NEW s \in Seq(S) PROVE Reverse(Reverse(s)) = s
<1>1. Reverse(s) \in Seq(S) /\ Len(Reverse(s)) = Len(s) /\ Reverse(Reverse(s)) \in Seq(S) /\ Len(Reverse(Reverse(s))) = Len(s)
  BY ReverseType
<1>2. ASSUME NEW i \in 1..Len(s) PROVE Reverse(Reverse(s))[i] = s[i]
  <2>1. Len(s) + 1 - i \in 1..Len(s) /\ Len(s) + 1 - (Len(s) + 1 - i) = i
    OBVIOUS
  <2>2. Reverse(Reverse(s))[i] = Reverse(s)[Len(s) + 1 - i]
    BY <1>1 DEF Reverse
  <2> QED BY <2>1, <2>2 DEF Reverse
<1> QED BY <1>1, <1>2, SeqEqual

(* splitAt loses nothing. *)
THEOREM SplitAt == ASSUME NEW S, NEW s \in Seq(S), NEW n \in 0..Len(s) PROVE Take(s, n) \o Drop(s, n) = s
<1>1. Len(s) \in Nat /\ Len(s) - n \in Nat
  OBVIOUS
<1>2. /\ Take(s, n) \in Seq(S) /\ Len(Take(s, n)) = n /\ \A i \in 1..n : Take(s, n)[i] = s[i]
      /\ Drop(s, n) \in Seq(S) /\ Len(Drop(s, n)) = Len(s) - n /\ \A i \in 1..(Len(s) - n) : Drop(s, n)[i] = s[n + i]
  BY <1>1, TakeDropType
<1>3. Take(s, n) \o Drop(s, n) \in Seq(S) /\ Len(Take(s, n) \o Drop(s, n)) = Len(s)
  BY <1>1, <1>2
<1>4. \A i \in 1..Len(s) : (Take(s, n) \o Drop(s, n))[i] = IF i <= n THEN Take(s, n)[i] ELSE Drop(s, n)[i - n]
  BY <1>1, <1>2, ConcatProperties
<1>5. \A i \in 1..Len(s) : (Take(s, n) \o Drop(s, n))[i] = s[i]
  BY <1>1, <1>2, <1>4
<1> QED BY <1>3, <1>5, SeqEqual
=============================================================================
