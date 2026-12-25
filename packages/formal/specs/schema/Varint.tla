------------------------------- MODULE Varint -------------------------------
(***************************************************************************)
(* The varints of effect/protobuf.  ProtobufWriter cuts a number into     *)
(* groups of 7 bits, the lowest first, and sets the high bit of each byte *)
(* but the last.  ProtobufReader adds the groups up.  There is no length, *)
(* so a stream of numbers only works if the reader stops at the right     *)
(* byte.  The numbers have no bound here, and the real ones have 64 bits. *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Number
ASSUME NumberType == Number \subseteq Nat

VARIABLES sent, got, rest, writing, wire, value, scale
vars == <<sent, got, rest, writing, wire, value, scale>>

Init ==
  /\ sent = <<>>
  /\ got = <<>>
  /\ rest = 0
  /\ writing = FALSE
  /\ wire = <<>>
  /\ value = 0
  /\ scale = 1

Start(n) ==
  /\ ~writing
  /\ wire = <<>>
  /\ sent' = Append(sent, n)
  /\ rest' = n
  /\ writing' = TRUE
  /\ UNCHANGED <<got, wire, value, scale>>

Write ==
  /\ writing
  /\ wire = <<>>
  /\ wire' = <<IF rest > 127 THEN (rest % 128) + 128 ELSE rest>>
  /\ writing' = (rest > 127)
  /\ rest' = IF rest > 127 THEN rest \div 128 ELSE 0
  /\ UNCHANGED <<sent, got, value, scale>>

Read ==
  /\ wire # <<>>
  /\ wire' = <<>>
  /\ IF wire[1] >= 128
     THEN /\ value' = value + (wire[1] - 128) * scale
          /\ scale' = scale * 128
          /\ UNCHANGED got
     ELSE /\ got' = Append(got, value + wire[1] * scale)
          /\ value' = 0
          /\ scale' = 1
  /\ UNCHANGED <<sent, rest, writing>>

Next == (\E n \in Number : Start(n)) \/ Write \/ Read
Spec == Init /\ [][Next]_vars /\ WF_vars(Write) /\ WF_vars(Read)

Idle == ~writing /\ wire = <<>>

(* Nothing is lost or changed, and the reader is at most one number behind. *)
Same == Idle => got = sent
Behind == ~Idle => Len(sent) = Len(got) + 1 /\ \A i \in 1 .. Len(got) : sent[i] = got[i]
ByteSized == wire = <<>> \/ wire[1] \in 0 .. 255
Arrives == []<>Idle

(* The zigzag form of sint32 and sint64. *)
ZigZag(n) == IF n >= 0 THEN 2 * n ELSE -2 * n - 1
UnZigZag(z) == IF z % 2 = 0 THEN z \div 2 ELSE -((z + 1) \div 2)
=============================================================================
