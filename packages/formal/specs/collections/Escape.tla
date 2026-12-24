------------------------------- MODULE Escape -------------------------------
(***************************************************************************)
(* JsonPointer.escapeToken and unescapeToken.  A tilde becomes ~0 and a    *)
(* slash ~1.  The reader knows from the tilde alone that one more          *)
(* character belongs to the code, so it gets back each token, and a slash  *)
(* in the output can only be a separator.                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Characters, Tilde, Slash, Zero, One, MaxLength

ASSUME Distinct ==
  /\ {Tilde, Slash, Zero, One} \subseteq Characters
  /\ Tilde # Slash /\ Tilde # Zero /\ Tilde # One /\ Slash # Zero /\ Slash # One /\ Zero # One

VARIABLES token, written, read, inCode, escaped

vars == <<token, written, read, inCode, escaped>>

Init ==
  /\ token \in UNION {[1..n -> Characters] : n \in 0..MaxLength}
  /\ written = 0 /\ read = <<>> /\ inCode = FALSE /\ escaped = <<>>

IsCoded(character) == character = Tilde \/ character = Slash

Code(character) == IF character = Tilde THEN Zero ELSE One

Decode(character) == IF character = Zero THEN Tilde ELSE Slash

(* The reader sees each character of the output as soon as it is there. *)
Read(character) ==
  IF inCode THEN /\ read' = Append(read, Decode(character)) /\ inCode' = FALSE
  ELSE IF character = Tilde THEN /\ inCode' = TRUE /\ UNCHANGED read
  ELSE /\ read' = Append(read, character) /\ UNCHANGED inCode

Write(character) == escaped' = Append(escaped, character) /\ Read(character)

Start ==
  /\ ~inCode /\ written < Len(token)
  /\ Write(IF IsCoded(token[written + 1]) THEN Tilde ELSE token[written + 1])
  /\ written' = IF IsCoded(token[written + 1]) THEN written ELSE written + 1
  /\ UNCHANGED token

Finish ==
  /\ inCode
  /\ Write(Code(token[written + 1]))
  /\ written' = written + 1
  /\ UNCHANGED token

Next == Start \/ Finish

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ token \in Seq(Characters)
  /\ written \in 0..Len(token)
  /\ read \in Seq(Characters)
  /\ inCode \in BOOLEAN
  /\ escaped \in Seq(Characters)

Inv ==
  /\ TypeOK
  /\ inCode => written < Len(token) /\ IsCoded(token[written + 1])
  /\ Len(read) = written
  /\ \A index \in 1..written : read[index] = token[index]
  /\ \A index \in 1..Len(escaped) : escaped[index] # Slash

RoundTrip == written = Len(token) => read = token /\ ~inCode
=============================================================================
