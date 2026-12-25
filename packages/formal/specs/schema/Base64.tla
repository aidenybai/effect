-------------------------------- MODULE Base64 --------------------------------
(***************************************************************************)
(* effect/encoding Base64, Base64Url and Hex, without the alphabets: a     *)
(* sequence of bytes as digits of 6 bits, and as digits of 4 bits.  The    *)
(* padding of Base64 only says how many digits the last group lacks.       *)
(***************************************************************************)
EXTENDS Integers, Sequences

Byte == 0..255
Sextet == 0..63
Nibble == 0..15

(* Past the end, the missing bits are zero. *)
At(s, i) == IF i <= Len(s) THEN s[i] ELSE 0

SextetAt(s, k) ==
  LET group == (k - 1) \div 4
      a == At(s, 3 * group + 1)
      b == At(s, 3 * group + 2)
      c == At(s, 3 * group + 3)
  IN  CASE (k - 1) % 4 = 0 -> a \div 4
        [] (k - 1) % 4 = 1 -> (a % 4) * 16 + b \div 16
        [] (k - 1) % 4 = 2 -> (b % 16) * 4 + c \div 64
        [] (k - 1) % 4 = 3 -> c % 64

ToSextets(s) == [k \in 1..((4 * Len(s) + 2) \div 3) |-> SextetAt(s, k)]

ByteAt(t, i) ==
  LET group == (i - 1) \div 3
      a == At(t, 4 * group + 1)
      b == At(t, 4 * group + 2)
      c == At(t, 4 * group + 3)
      d == At(t, 4 * group + 4)
  IN  CASE (i - 1) % 3 = 0 -> a * 4 + b \div 16
        [] (i - 1) % 3 = 1 -> (b % 16) * 16 + c \div 4
        [] (i - 1) % 3 = 2 -> (c % 4) * 64 + d

FromSextets(t) == [i \in 1..((3 * Len(t)) \div 4) |-> ByteAt(t, i)]

ToNibbles(s) ==
  [k \in 1..(2 * Len(s)) |-> LET byte == s[(k + 1) \div 2] IN IF k % 2 = 1 THEN byte \div 16 ELSE byte % 16]

FromNibbles(t) == [i \in 1..(Len(t) \div 2) |-> 16 * t[2 * i - 1] + t[2 * i]]
=============================================================================
