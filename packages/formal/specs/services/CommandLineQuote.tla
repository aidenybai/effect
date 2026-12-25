-------------------------- MODULE CommandLineQuote ---------------------------
(* How a Windows argument is put in quotes, next to the program that takes  *)
(* the quotes off again. The writer counts backslashes, because what they   *)
(* mean depends on the character after them.                                *)
EXTENDS Integers, Sequences

CONSTANTS Char, Word

Slash == "slash"
Quote == "quote"

ASSUME Types == Word \in Seq(Char) /\ Slash \in Char /\ Quote \in Char

VARIABLES
  read,     \* the number of characters of Word that the writer read
  run,      \* the backslashes that it read and didn't write yet
  decoded,  \* what the program made of the output so far
  isClosed  \* the program saw the closing quote

vars == <<read, run, decoded, isClosed>>

Slashes(count) == [i \in 1..count |-> Slash]

(* The rule of the Microsoft C runtime for count backslashes and then char:  *)
(* before a quote, two of them are one backslash and an odd one escapes the  *)
(* quote; elsewhere they are themselves.                                     *)
Decode(count, char) ==
  IF char = Quote
    THEN Slashes(count \div 2) \o (IF count % 2 = 1 THEN <<Quote>> ELSE <<>>)
    ELSE Slashes(count) \o <<char>>
Closes(count, char) == char = Quote /\ count % 2 = 0

Write(count, char) ==
  /\ decoded' = decoded \o Decode(count, char)
  /\ isClosed' = Closes(count, char)
  /\ run' = 0

Init == read = 0 /\ run = 0 /\ decoded = <<>> /\ isClosed = FALSE

ReadSlash ==
  /\ ~isClosed
  /\ read < Len(Word)
  /\ Word[read + 1] = Slash
  /\ read' = read + 1
  /\ run' = run + 1
  /\ UNCHANGED <<decoded, isClosed>>

ReadOther ==
  /\ ~isClosed
  /\ read < Len(Word)
  /\ Word[read + 1] # Slash
  /\ read' = read + 1
  /\ Write(IF Word[read + 1] = Quote THEN 2 * run + 1 ELSE run, Word[read + 1])

End ==
  /\ ~isClosed
  /\ read = Len(Word)
  /\ Write(2 * run, Quote)
  /\ UNCHANGED read

Next == ReadSlash \/ ReadOther \/ End

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
TypeOK ==
  /\ read \in 0..Len(Word)
  /\ run \in Nat
  /\ decoded \in Seq(Char)
  /\ isClosed \in BOOLEAN

(* The program has the same characters, except for the waiting backslashes, *)
(* and it only sees a closing quote at the end.                             *)
SamePrefix == ~isClosed => decoded \o Slashes(run) = SubSeq(Word, 1, read)

RoundTrip == isClosed => decoded = Word /\ read = Len(Word)

Inv == TypeOK /\ SamePrefix /\ RoundTrip
=============================================================================
