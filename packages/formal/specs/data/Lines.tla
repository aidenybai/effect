------------------------------- MODULE Lines -------------------------------
(***************************************************************************)
(* The LinesIterator of String.ts, behind linesIterator, which leaves out  *)
(* the line breaks, and linesWithSeparators, which keeps them.             *)
(*                                                                         *)
(* A text is a sequence of characters.  CR and LF break lines, and CR LF   *)
(* is one line break.                                                      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Letters, MaxLength
ASSUME ConstantsRight == MaxLength \in Nat /\ "CR" \notin Letters /\ "LF" \notin Letters

VARIABLES text, index,
          line, piece,  \* the last line, without its line break and with it
          out,          \* all pieces so far, in one text
          done
vars == <<text, index, line, piece, out, done>>

Characters == Letters \cup {"CR", "LF"}
Texts == UNION {[1..n -> Characters] : n \in 0..MaxLength}
IsBreak(c) == c \in {"CR", "LF"}

Start(t) == text = t /\ index = 0 /\ line = <<>> /\ piece = <<>> /\ out = <<>> /\ done = FALSE
Init == \E t \in Texts : Start(t)

(* The length of the line break after the first e characters *)
Width(e) ==
  IF e = Len(text) THEN 0
  ELSE IF e + 1 < Len(text) /\ text[e + 1] = "CR" /\ text[e + 2] = "LF" THEN 2 ELSE 1

TakeLine ==
  /\ index < Len(text)
  /\ \E e \in index..Len(text) :
       /\ \A j \in (index + 1)..e : ~IsBreak(text[j])
       /\ e < Len(text) => IsBreak(text[e + 1])
       /\ line' = SubSeq(text, index + 1, e)
       /\ piece' = SubSeq(text, index + 1, e + Width(e))
       /\ out' = out \o SubSeq(text, index + 1, e + Width(e))
       /\ index' = e + Width(e)
  /\ UNCHANGED <<text, done>>
Finish == index >= Len(text) /\ ~done /\ done' = TRUE /\ UNCHANGED <<text, index, line, piece, out>>
Again == done /\ \E t \in Texts : /\ text' = t /\ index' = 0 /\ line' = <<>> /\ piece' = <<>> /\ out' = <<>>
                                  /\ done' = FALSE
Next == TakeLine \/ Finish \/ Again
Spec == Init /\ [][Next]_vars /\ WF_vars(TakeLine) /\ WF_vars(Finish)

(* The pieces are the text, in order and with nothing left out *)
Joined == out = SubSeq(text, 1, index) /\ (done => out = text)
(* A line has no line break in it, and a piece is a line and at most one line break *)
OneLine ==
  /\ \A j \in 1..Len(line) : ~IsBreak(line[j])
  /\ \E break \in {<<>>, <<"CR">>, <<"LF">>, <<"CR", "LF">>} : piece = line \o break
(* No iterator stops between CR and LF *)
Whole == ~(0 < index /\ index < Len(text) /\ text[index] = "CR" /\ text[index + 1] = "LF")
(* Every step takes something, so the iterator ends *)
Advances == [][~done /\ ~done' => index' > index]_vars
Ends == ~done ~> done
=============================================================================
