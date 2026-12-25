---------------------------- MODULE VarintProofs ----------------------------
EXTENDS Varint, TLAPS

(* What the reader has not added up yet, in units of `scale`. *)
Pending == IF wire = <<>> THEN rest ELSE IF wire[1] >= 128 THEN (wire[1] - 128) + 128 * rest ELSE wire[1]

TypeOK ==
  /\ sent \in Seq(Nat)
  /\ got \in Seq(Nat)
  /\ rest \in Nat
  /\ writing \in BOOLEAN
  /\ wire \in {<<>>} \cup {<<b>> : b \in 0 .. 255}
  /\ value \in Nat
  /\ scale \in Nat

Inv ==
  /\ TypeOK
  /\ wire # <<>> => writing = (wire[1] >= 128)
  /\ Idle => got = sent /\ value = 0 /\ scale = 1
  /\ ~Idle => sent = Append(got, value + Pending * scale)

LEMMA Split == ASSUME NEW r \in Nat PROVE /\ r % 128 \in 0 .. 127 /\ r \div 128 \in Nat
                                          /\ r = (r % 128) + 128 * (r \div 128)
BY Z3

LEMMA Regroup == ASSUME NEW v \in Nat, NEW d \in Nat, NEW r \in Nat, NEW s \in Nat
                 PROVE  v + (d + 128 * r) * s = (v + d * s) + r * (s * 128)
BY Z3

LEMMA Product == ASSUME NEW a \in Nat, NEW b \in Nat PROVE a * b \in Nat
BY Z3

LEMMA InvInit == Init => Inv
BY DEF Init, Inv, TypeOK, Idle

LEMMA InvStart == ASSUME Inv, NEW n \in Number, Start(n) PROVE Inv'
<1>1. n \in Nat BY NumberType
<1>2. TypeOK' BY <1>1 DEF Inv, TypeOK, Start
<1>3. got = sent /\ value = 0 /\ scale = 1 BY DEF Inv, Start, Idle
<1>4. Pending' = n BY DEF Pending, Start
<1>5. value' + Pending' * scale' = n BY <1>1, <1>3, <1>4 DEF Start
<1>6. sent' = Append(got', n) BY <1>3 DEF Start
<1>7. QED BY <1>2, <1>5, <1>6 DEF Inv, Idle, Start

LEMMA InvWrite == ASSUME Inv, Write PROVE Inv'
<1> DEFINE byte == IF rest > 127 THEN (rest % 128) + 128 ELSE rest
<1>1. rest \in Nat /\ rest % 128 \in 0 .. 127 /\ rest \div 128 \in Nat /\ rest = (rest % 128) + 128 * (rest \div 128)
  BY Split DEF Inv, TypeOK
<1>2. byte \in 0 .. 255 /\ (byte >= 128 <=> rest > 127) BY <1>1
<1>3. wire' = <<byte>> /\ wire' # <<>> /\ wire'[1] = byte BY DEF Write
<1>4. TypeOK' BY <1>1, <1>2, <1>3 DEF Inv, TypeOK, Write
<1>5. Pending = rest BY DEF Pending, Write
<1>6. Pending' = rest
  <2>1. CASE rest > 127
    <3>1. byte = (rest % 128) + 128 /\ rest' = rest \div 128 BY <2>1 DEF Write
    <3>2. Pending' = (byte - 128) + 128 * rest' BY <1>2, <1>3, <2>1 DEF Pending
    <3>3. QED BY <1>1, <3>1, <3>2
  <2>2. CASE ~(rest > 127) BY <1>2, <1>3, <2>2 DEF Pending
  <2>3. QED BY <2>1, <2>2
<1>7. ~Idle /\ ~Idle' BY <1>3 DEF Idle, Write
<1>8. sent' = Append(got', value' + Pending' * scale') BY <1>5, <1>6, <1>7 DEF Inv, Write
<1>9. writing' = (wire'[1] >= 128) BY <1>2, <1>3 DEF Write
<1>10. QED BY <1>4, <1>7, <1>8, <1>9 DEF Inv

LEMMA InvRead == ASSUME Inv, Read PROVE Inv'
<1>1. PICK b \in 0 .. 255 : wire = <<b>> BY DEF Inv, TypeOK, Read
<1>2. wire[1] = b /\ wire # <<>> /\ wire' = <<>> BY <1>1 DEF Read
<1>3. ~Idle /\ sent = Append(got, value + Pending * scale) BY <1>2 DEF Idle, Inv
<1>4. writing = (b >= 128) BY <1>2 DEF Inv
<1>5. CASE b >= 128
  <2>1. value' = value + (b - 128) * scale /\ scale' = scale * 128 /\ got' = got BY <1>2, <1>5 DEF Read
  <2>2. (b - 128) \in Nat /\ (b - 128) * scale \in Nat /\ scale * 128 \in Nat BY <1>5, Product DEF Inv, TypeOK
  <2>3. TypeOK' BY <1>2, <2>1, <2>2 DEF Inv, TypeOK, Read
  <2>4. Pending = (b - 128) + 128 * rest /\ Pending' = rest BY <1>2, <1>5 DEF Pending, Read
  <2>5. value + Pending * scale = value' + Pending' * scale'
    BY <2>1, <2>2, <2>4, Regroup DEF Inv, TypeOK
  <2>6. ~Idle' BY <1>4, <1>5 DEF Idle, Read
  <2>7. QED BY <1>2, <1>3, <2>1, <2>3, <2>5, <2>6 DEF Inv, Read
<1>6. CASE ~(b >= 128)
  <2>1. value' = 0 /\ scale' = 1 /\ got' = Append(got, value + b * scale) BY <1>2, <1>6 DEF Read
  <2>2. Pending = b BY <1>2, <1>6 DEF Pending
  <2>3. got' = sent' BY <1>3, <2>1, <2>2 DEF Read
  <2>4. TypeOK' BY <1>2, <2>1, <2>3 DEF Inv, TypeOK, Read
  <2>5. Idle' BY <1>2, <1>4, <1>6 DEF Idle, Read
  <2>6. QED BY <1>2, <2>1, <2>3, <2>4, <2>5 DEF Inv
<1>7. QED BY <1>5, <1>6

THEOREM Safety == Spec => [](Same /\ Behind /\ ByteSized)
<1>1. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
  <2>1. CASE UNCHANGED vars BY <2>1 DEF vars, Inv, TypeOK, Idle, Pending
  <2>2. QED BY <2>1, InvStart, InvWrite, InvRead DEF Next
<1>2. Inv => Same /\ Behind /\ ByteSized
  <2> SUFFICES ASSUME Inv PROVE Same /\ Behind /\ ByteSized OBVIOUS
  <2>1. Same BY DEF Inv, Same
  <2>2. ByteSized BY DEF Inv, TypeOK, ByteSized
  <2>3. Pending \in Nat BY DEF Pending, Inv, TypeOK
  <2>4. value + Pending * scale \in Nat BY <2>3, Product DEF Inv, TypeOK
  <2>5. Behind
    <3>1. \A n \in Nat : /\ Len(Append(got, n)) = Len(got) + 1
                       /\ \A i \in 1 .. Len(got) : Append(got, n)[i] = got[i]
      BY DEF Inv, TypeOK
    <3>2. QED BY <2>4, <3>1 DEF Inv, Behind
  <2>6. QED BY <2>1, <2>2, <2>5
<1>3. QED BY InvInit, <1>1, <1>2, PTL DEF Spec

(* Every byte but the last takes 7 bits off, so a number ends. *)
THEOREM Shrinks == ASSUME Inv, Write PROVE rest' < rest \/ ~writing'
<1>1. rest \in Nat BY DEF Inv, TypeOK
<1>2. rest > 127 => rest \div 128 < rest BY <1>1, Z3
<1>3. QED BY <1>2 DEF Write

THEOREM ZigZagIsBijective ==
  /\ \A n \in Int : ZigZag(n) \in Nat /\ UnZigZag(ZigZag(n)) = n
  /\ \A z \in Nat : UnZigZag(z) \in Int /\ ZigZag(UnZigZag(z)) = z
<1>1. ASSUME NEW n \in Int PROVE ZigZag(n) \in Nat /\ UnZigZag(ZigZag(n)) = n
  <2>1. CASE n >= 0
    <3>1. ZigZag(n) = 2 * n BY <2>1 DEF ZigZag
    <3>2. (2 * n) % 2 = 0 /\ (2 * n) \div 2 = n BY Z3
    <3>3. QED BY <2>1, <3>1, <3>2 DEF UnZigZag
  <2>2. CASE n < 0
    <3>1. ZigZag(n) = -2 * n - 1 BY <2>2 DEF ZigZag
    <3>2. (-2 * n - 1) % 2 = 1 /\ ((-2 * n - 1) + 1) \div 2 = -n BY Z3
    <3>3. QED BY <2>2, <3>1, <3>2 DEF UnZigZag
  <2>3. QED BY <2>1, <2>2
<1>2. ASSUME NEW z \in Nat PROVE UnZigZag(z) \in Int /\ ZigZag(UnZigZag(z)) = z
  <2>1. PICK k \in Nat : z = 2 * k \/ z = 2 * k + 1
    <3>1. z \div 2 \in Nat /\ (z = 2 * (z \div 2) \/ z = 2 * (z \div 2) + 1) BY Z3
    <3>2. QED BY <3>1
  <2>2. CASE z = 2 * k
    <3>1. (2 * k) % 2 = 0 /\ (2 * k) \div 2 = k BY Z3
    <3>2. UnZigZag(z) = k BY <2>2, <3>1 DEF UnZigZag
    <3>3. QED BY <2>2, <3>2 DEF ZigZag
  <2>3. CASE z = 2 * k + 1
    <3>1. (2 * k + 1) % 2 = 1 /\ ((2 * k + 1) + 1) \div 2 = k + 1 BY Z3
    <3>2. UnZigZag(z) = -(k + 1) BY <2>3, <3>1 DEF UnZigZag
    <3>3. QED BY <2>3, <3>2 DEF ZigZag
  <2>4. QED BY <2>1, <2>2, <2>3
<1>3. QED BY <1>1, <1>2

(* The 32 and 64 bits of sint32 and sint64 are enough. *)
THEOREM ZigZagKeepsTheWidth ==
  ASSUME NEW half \in Nat, NEW n \in (-half) .. (half - 1) PROVE ZigZag(n) \in 0 .. (2 * half - 1)
BY Z3 DEF ZigZag
=============================================================================
