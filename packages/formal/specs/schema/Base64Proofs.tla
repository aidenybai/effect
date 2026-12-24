----------------------------- MODULE Base64Proofs -----------------------------
EXTENDS Base64, TLAPS

LEMMA AtByte == ASSUME NEW s \in Seq(Byte), NEW i \in Nat, i >= 1 PROVE At(s, i) \in Byte
BY DEF At, Byte

LEMMA SextetType == ASSUME NEW s \in Seq(Byte), NEW k \in Nat, k >= 1 PROVE SextetAt(s, k) \in Sextet
<1> DEFINE group == (k - 1) \div 4
<1>1. group \in Nat
  OBVIOUS
<1>2. /\ At(s, 3 * group + 1) \in Byte /\ At(s, 3 * group + 2) \in Byte /\ At(s, 3 * group + 3) \in Byte
  BY <1>1, AtByte, 3 * group + 1 \in Nat, 3 * group + 2 \in Nat, 3 * group + 3 \in Nat,
     3 * group + 1 >= 1, 3 * group + 2 >= 1, 3 * group + 3 >= 1
<1>3. (k - 1) % 4 \in {0, 1, 2, 3}
  OBVIOUS
<1> QED BY <1>2, <1>3 DEF SextetAt, Byte, Sextet

THEOREM ToSextetsType == \A s \in Seq(Byte) : ToSextets(s) \in Seq(Sextet) /\ Len(ToSextets(s)) = (4 * Len(s) + 2) \div 3
BY SextetType DEF ToSextets

LEMMA Parts ==
  ASSUME NEW n \in Byte
  PROVE  /\ \E h \in 0..63, l \in 0..3 : n = 4 * h + l /\ n \div 4 = h /\ n % 4 = l
         /\ \E h \in 0..15, l \in 0..15 : n = 16 * h + l /\ n \div 16 = h /\ n % 16 = l
         /\ \E h \in 0..3, l \in 0..63 : n = 64 * h + l /\ n \div 64 = h /\ n % 64 = l
<1> n \in Int /\ 0 <= n /\ n <= 255
  BY DEF Byte
<1>1. \E h \in 0..63, l \in 0..3 : n = 4 * h + l /\ n \div 4 = h /\ n % 4 = l
  <2>1. n = 4 * (n \div 4) + (n % 4)
    OBVIOUS
  <2>2. n % 4 \in 0..3
    OBVIOUS
  <2>3. n \div 4 \in 0..63
    OBVIOUS
  <2> QED BY <2>1, <2>2, <2>3
<1>2. \E h \in 0..15, l \in 0..15 : n = 16 * h + l /\ n \div 16 = h /\ n % 16 = l
  <2>1. n = 16 * (n \div 16) + (n % 16)
    OBVIOUS
  <2>2. n % 16 \in 0..15
    OBVIOUS
  <2>3. n \div 16 \in 0..15
    OBVIOUS
  <2> QED BY <2>1, <2>2, <2>3
<1>3. \E h \in 0..3, l \in 0..63 : n = 64 * h + l /\ n \div 64 = h /\ n % 64 = l
  <2>1. n = 64 * (n \div 64) + (n % 64)
    OBVIOUS
  <2>2. n % 64 \in 0..63
    OBVIOUS
  <2>3. n \div 64 \in 0..3
    OBVIOUS
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3

LEMMA Digits ==
  ASSUME NEW a \in Byte, NEW b \in Byte, NEW c \in Byte
  PROVE  /\ (a \div 4) * 4 + ((a % 4) * 16 + b \div 16) \div 16 = a
         /\ (((a % 4) * 16 + b \div 16) % 16) * 16 + ((b % 16) * 4 + c \div 64) \div 4 = b
         /\ (((b % 16) * 4 + c \div 64) % 4) * 64 + (c % 64) = c
<1>1. PICK ah \in 0..63, al \in 0..3 : a = 4 * ah + al /\ a \div 4 = ah /\ a % 4 = al
  BY Parts
<1>2. PICK bh \in 0..15, bl \in 0..15 : b = 16 * bh + bl /\ b \div 16 = bh /\ b % 16 = bl
  BY Parts
<1>3. PICK ch \in 0..3, cl \in 0..63 : c = 64 * ch + cl /\ c \div 64 = ch /\ c % 64 = cl
  BY Parts
<1>4. (al * 16 + bh) \div 16 = al /\ (al * 16 + bh) % 16 = bh
  OBVIOUS
<1>5. (bl * 4 + ch) \div 4 = bl /\ (bl * 4 + ch) % 4 = ch
  OBVIOUS
<1>6. (a \div 4) * 4 + ((a % 4) * 16 + b \div 16) \div 16 = ah * 4 + al
  BY <1>1, <1>2, <1>4
<1>7. (((a % 4) * 16 + b \div 16) % 16) * 16 + ((b % 16) * 4 + c \div 64) \div 4 = bh * 16 + bl
  BY <1>1, <1>2, <1>3, <1>4, <1>5
<1>8. (((b % 16) * 4 + c \div 64) % 4) * 64 + (c % 64) = ch * 64 + cl
  BY <1>2, <1>3, <1>5
<1> QED BY <1>1, <1>2, <1>3, <1>6, <1>7, <1>8

(* The digits of group g, for the digits that ToSextets has and for the zeros after them. *)
LEMMA GroupDigits ==
  ASSUME NEW s \in Seq(Byte), NEW g \in Nat
  PROVE  LET t == ToSextets(s)
             a == At(s, 3 * g + 1)
             b == At(s, 3 * g + 2)
             c == At(s, 3 * g + 3)
         IN  /\ At(t, 4 * g + 1) = a \div 4
             /\ At(t, 4 * g + 2) = (a % 4) * 16 + b \div 16
             /\ At(t, 4 * g + 3) = (b % 16) * 4 + c \div 64
             /\ At(t, 4 * g + 4) = c % 64
<1> DEFINE t == ToSextets(s)
           a == At(s, 3 * g + 1)
           b == At(s, 3 * g + 2)
           c == At(s, 3 * g + 3)
           n == Len(s)
<1>1. n \in Nat /\ Len(t) = (4 * n + 2) \div 3
  BY ToSextetsType
<1>2. a \in Byte /\ b \in Byte /\ c \in Byte
  BY AtByte
<1>3. /\ 3 * g + 1 > n => a = 0
      /\ 3 * g + 2 > n => b = 0
      /\ 3 * g + 3 > n => c = 0
  BY <1>1 DEF At
<1>4. \A k \in 1..Len(t) : t[k] = SextetAt(s, k)
  BY <1>1 DEF ToSextets
<1>5. At(t, 4 * g + 1) = a \div 4
  <2>1. ((4 * g + 1) - 1) \div 4 = g /\ ((4 * g + 1) - 1) % 4 = 0
    OBVIOUS
  <2>2. SextetAt(s, 4 * g + 1) = a \div 4
    BY <2>1 DEF SextetAt
  <2>3. 4 * g + 1 > Len(t) => 3 * g + 1 > n
    BY <1>1
  <2> QED BY <1>1, <1>2, <1>3, <1>4, <2>2, <2>3 DEF At
<1>6. At(t, 4 * g + 2) = (a % 4) * 16 + b \div 16
  <2>1. ((4 * g + 2) - 1) \div 4 = g /\ ((4 * g + 2) - 1) % 4 = 1
    OBVIOUS
  <2>2. SextetAt(s, 4 * g + 2) = (a % 4) * 16 + b \div 16
    BY <2>1 DEF SextetAt
  <2>3. 4 * g + 2 > Len(t) => 3 * g + 1 > n /\ 3 * g + 2 > n
    BY <1>1
  <2> QED BY <1>1, <1>2, <1>3, <1>4, <2>2, <2>3 DEF At
<1>7. At(t, 4 * g + 3) = (b % 16) * 4 + c \div 64
  <2>1. ((4 * g + 3) - 1) \div 4 = g /\ ((4 * g + 3) - 1) % 4 = 2
    OBVIOUS
  <2>2. SextetAt(s, 4 * g + 3) = (b % 16) * 4 + c \div 64
    BY <2>1 DEF SextetAt
  <2>3. 4 * g + 3 > Len(t) => 3 * g + 2 > n /\ 3 * g + 3 > n
    BY <1>1
  <2> QED BY <1>1, <1>2, <1>3, <1>4, <2>2, <2>3 DEF At
<1>8. At(t, 4 * g + 4) = c % 64
  <2>1. ((4 * g + 4) - 1) \div 4 = g /\ ((4 * g + 4) - 1) % 4 = 3
    OBVIOUS
  <2>2. SextetAt(s, 4 * g + 4) = c % 64
    BY <2>1 DEF SextetAt
  <2>3. 4 * g + 4 > Len(t) => 3 * g + 3 > n
    BY <1>1
  <2> QED BY <1>1, <1>2, <1>3, <1>4, <2>2, <2>3 DEF At
<1> QED BY <1>5, <1>6, <1>7, <1>8

THEOREM SextetsRoundTrip == \A s \in Seq(Byte) : FromSextets(ToSextets(s)) = s
<1> SUFFICES ASSUME NEW s \in Seq(Byte) PROVE FromSextets(ToSextets(s)) = s
  OBVIOUS
<1> DEFINE t == ToSextets(s)
<1>1. (3 * Len(t)) \div 4 = Len(s)
  BY ToSextetsType
<1>2. ASSUME NEW i \in 1..Len(s) PROVE ByteAt(t, i) = s[i]
  <2> DEFINE g == (i - 1) \div 3
             a == At(s, 3 * g + 1)
             b == At(s, 3 * g + 2)
             c == At(s, 3 * g + 3)
  <2>1. g \in Nat /\ i \in Nat
    OBVIOUS
  <2>2. a \in Byte /\ b \in Byte /\ c \in Byte
    BY <2>1, AtByte
  <2>3. /\ At(t, 4 * g + 1) = a \div 4
        /\ At(t, 4 * g + 2) = (a % 4) * 16 + b \div 16
        /\ At(t, 4 * g + 3) = (b % 16) * 4 + c \div 64
        /\ At(t, 4 * g + 4) = c % 64
    BY <2>1, GroupDigits
  <2>4. \/ (i - 1) % 3 = 0 /\ i = 3 * g + 1
        \/ (i - 1) % 3 = 1 /\ i = 3 * g + 2
        \/ (i - 1) % 3 = 2 /\ i = 3 * g + 3
    OBVIOUS
  <2>5. s[i] = At(s, i)
    BY DEF At
  <2> HIDE DEF g, a, b, c, t
  <2>6. CASE (i - 1) % 3 = 0 /\ i = 3 * g + 1
    <3>1. ByteAt(t, i) = (a \div 4) * 4 + ((a % 4) * 16 + b \div 16) \div 16
      BY <2>3, <2>6 DEF ByteAt, g
    <3>2. s[i] = a
      BY <2>5, <2>6 DEF a
    <3> QED BY <2>2, <3>1, <3>2, Digits
  <2>7. CASE (i - 1) % 3 = 1 /\ i = 3 * g + 2
    <3>1. ByteAt(t, i) = (((a % 4) * 16 + b \div 16) % 16) * 16 + ((b % 16) * 4 + c \div 64) \div 4
      BY <2>3, <2>7 DEF ByteAt, g
    <3>2. s[i] = b
      BY <2>5, <2>7 DEF b
    <3> QED BY <2>2, <3>1, <3>2, Digits
  <2>8. CASE (i - 1) % 3 = 2 /\ i = 3 * g + 3
    <3>1. ByteAt(t, i) = (((b % 16) * 4 + c \div 64) % 4) * 64 + (c % 64)
      BY <2>3, <2>8 DEF ByteAt, g
    <3>2. s[i] = c
      BY <2>5, <2>8 DEF c
    <3> QED BY <2>2, <3>1, <3>2, Digits
  <2> QED BY <2>4, <2>6, <2>7, <2>8
<1> HIDE DEF t
<1>3. FromSextets(t) = [i \in 1..Len(s) |-> s[i]]
  BY <1>1, <1>2 DEF FromSextets
<1> QED BY <1>3 DEF t

THEOREM NibblesRoundTrip == \A s \in Seq(Byte) : FromNibbles(ToNibbles(s)) = s
<1> SUFFICES ASSUME NEW s \in Seq(Byte) PROVE FromNibbles(ToNibbles(s)) = s
  OBVIOUS
<1> DEFINE t == ToNibbles(s)
<1>1. t \in Seq(Nibble) /\ Len(t) = 2 * Len(s)
  <2>1. ASSUME NEW k \in 1..(2 * Len(s)) PROVE (k + 1) \div 2 \in 1..Len(s)
    OBVIOUS
  <2> QED BY <2>1 DEF ToNibbles, Nibble, Byte
<1>2. ASSUME NEW i \in 1..Len(s) PROVE 16 * t[2 * i - 1] + t[2 * i] = s[i]
  <2>1. /\ 2 * i - 1 \in 1..(2 * Len(s)) /\ 2 * i \in 1..(2 * Len(s))
        /\ ((2 * i - 1) + 1) \div 2 = i /\ (2 * i + 1) \div 2 = i
        /\ (2 * i - 1) % 2 = 1 /\ (2 * i) % 2 = 0
    OBVIOUS
  <2>2. t[2 * i - 1] = s[i] \div 16 /\ t[2 * i] = s[i] % 16
    BY <2>1 DEF ToNibbles
  <2>3. s[i] \in Byte
    OBVIOUS
  <2> QED BY <2>2, <2>3 DEF Byte
<1> HIDE DEF t
<1>3. FromNibbles(t) = [i \in 1..Len(s) |-> s[i]]
  BY <1>1, <1>2 DEF FromNibbles
<1> QED BY <1>3 DEF t
=============================================================================
