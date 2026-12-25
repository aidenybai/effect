-------------------------- MODULE PercentEncoding ----------------------------
(* Percent encoding next to the parser of a list `name=value;name=value`, as *)
(* cookies, baggage and forms use it: the writer writes one byte at a time,  *)
(* and the reader gets one character at a time.                              *)
EXTENDS Integers, Sequences

CONSTANTS Byte, Safe, Word, High(_), Low(_), Join(_, _)

Percent == "%"

(* A safe byte is written as itself. The others are written as two digits,   *)
(* which are safe characters, and no byte that is safe is a percent sign.    *)
ASSUME Types ==
  /\ Safe \subseteq Byte
  /\ Percent \notin Safe
  /\ Word \in Seq(Byte)
  /\ \A byte \in Byte: High(byte) \in Safe /\ Low(byte) \in Safe /\ Join(High(byte), Low(byte)) = byte

VARIABLES
  written,  \* the number of bytes that the writer wrote
  wire,     \* characters on their way
  digits,   \* what the reader has of an escape, with its percent sign
  read      \* the bytes that the reader has

vars == <<written, wire, digits, read>>

Encode(byte) == IF byte \in Safe THEN <<byte>> ELSE <<Percent, High(byte), Low(byte)>>

Init == written = 0 /\ wire = <<>> /\ digits = <<>> /\ read = <<>>

Write ==
  /\ wire = <<>>
  /\ written < Len(Word)
  /\ wire' = Encode(Word[written + 1])
  /\ written' = written + 1
  /\ UNCHANGED <<digits, read>>

Read ==
  /\ wire # <<>>
  /\ wire' = Tail(wire)
  /\ UNCHANGED written
  /\ CASE Len(digits) = 0 /\ Head(wire) # Percent -> read' = Append(read, Head(wire)) /\ UNCHANGED digits
       [] Len(digits) = 2 -> read' = Append(read, Join(digits[2], Head(wire))) /\ digits' = <<>>
       [] OTHER -> digits' = Append(digits, Head(wire)) /\ UNCHANGED read

Next == Write \/ Read

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
(* The reader is between two bytes, or it has a part of the last one. *)
Between == wire = <<>> /\ digits = <<>> /\ read = SubSeq(Word, 1, written)
Within ==
  /\ written >= 1
  /\ read = SubSeq(Word, 1, written - 1)
  /\ LET byte == Word[written] IN
       \/ digits = <<>> /\ wire = Encode(byte)
       \/ digits = <<Percent>> /\ wire = <<High(byte), Low(byte)>>
       \/ digits = <<Percent, High(byte)>> /\ wire = <<Low(byte)>>

Inv == written \in 0..Len(Word) /\ (Between \/ Within)

(* The characters on their way are safe, so a separator can't be among them. *)
NoSeparator == \A i \in 1..Len(wire): wire[i] \in Safe \cup {Percent}

RoundTrip == written = Len(Word) /\ wire = <<>> => read = Word /\ digits = <<>>
=============================================================================
