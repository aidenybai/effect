------------------------------ MODULE TarSizes ------------------------------
(***************************************************************************)
(* The arithmetic of effect/encoding/Tar, for numbers of any size: the     *)
(* padding of a body, the length of a PAX record, which counts its own     *)
(* digits, and the octal digits of a header field.                         *)
(***************************************************************************)
EXTENDS Integers, Sequences

(* padding *)
Padding(size) == (512 - (size % 512)) % 512

PaddingIsRight ==
  \A size \in Nat :
    /\ Padding(size) \in 0 .. 511
    /\ (size + Padding(size)) % 512 = 0
    /\ \A less \in Nat : (size + less) % 512 = 0 => Padding(size) <= less

Power[n \in Nat] == IF n = 0 THEN 1 ELSE 10 * Power[n - 1]

(* n is written with d decimal digits *)
HasDigits(n, d) == d \in Nat \ {0} /\ n < Power[d] /\ (d = 1 \/ Power[d - 1] <= n)

(* paxRecord measures twice: `rest + digits(rest + digits(rest))`. *)
RecordLengthIsRight ==
  \A rest, first, second \in Nat :
    /\ HasDigits(rest, first)
    /\ HasDigits(rest + first, second)
    => HasDigits(rest + second, second)

(* writeOctal writes the lowest digit and goes on with the rest; readOctal puts the digits together again. *)
Rest(value) == LET rest[i \in Nat] == IF i = 0 THEN value ELSE rest[i - 1] \div 8 IN rest
Digit(value, i) == Rest(value)[i] % 8
Eight[n \in Nat] == IF n = 0 THEN 1 ELSE 8 * Eight[n - 1]
OctalIsRight ==
  \A value, i \in Nat :
    /\ Digit(value, i) \in 0 .. 7
    /\ Rest(value)[i] = 8 * Rest(value)[i + 1] + Digit(value, i)
    /\ Rest(value)[0] = value
    /\ value < Eight[i] => Rest(value)[i] = 0
=============================================================================
