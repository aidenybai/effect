---------------------------- MODULE LineFraming ------------------------------
(* Messages that end with a line break, over a connection that cuts the text *)
(* into chunks of any size. The reader keeps the text after the last line.   *)
EXTENDS Integers, Sequences

CONSTANTS Char, Break, Text

ASSUME Types == Text \in Seq(Char)

VARIABLES
  received,  \* the number of characters of Text that have arrived
  start,     \* the number of characters that the reader is done with
  lines      \* the first and last place of each line that it found

vars == <<received, start, lines>>

IsBreak(i) == Text[i] = Break
NoBreak(from, to) == \A i \in from..to: ~IsBreak(i)

Init == received = 0 /\ start = 0 /\ lines = <<>>

Receive ==
  /\ \E n \in received + 1..Len(Text): received' = n
  /\ UNCHANGED <<start, lines>>

TakeLine ==
  /\ \E i \in start + 1..received:
       /\ IsBreak(i)
       /\ NoBreak(start + 1, i - 1)
       /\ lines' = Append(lines, [first |-> start + 1, end |-> i])
       /\ start' = i
  /\ UNCHANGED received

Next == Receive \/ TakeLine

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
Line == [first: 1..Len(Text), end: 1..Len(Text)]

EndOf(list, k) == IF k = 0 THEN 0 ELSE list[k].end

(* The lines of the first n characters, whatever the chunks were. *)
AreLines(list, n) ==
  /\ list \in Seq(Line)
  /\ \A k \in 1..Len(list):
       /\ list[k].first = EndOf(list, k - 1) + 1
       /\ list[k].first <= list[k].end
       /\ IsBreak(list[k].end)
       /\ NoBreak(list[k].first, list[k].end - 1)
  /\ EndOf(list, Len(list)) = n

Inv ==
  /\ received \in 0..Len(Text)
  /\ start \in 0..received
  /\ AreLines(lines, start)

(* The reader waits only when there is no whole line left. *)
IsDone == received = Len(Text) /\ NoBreak(start + 1, Len(Text))
=============================================================================
