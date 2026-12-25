---------------------------------- MODULE Sse ----------------------------------
(***************************************************************************)
(* effect/encoding/Sse makeParser.  text is everything fed so far, as a    *)
(* sequence of characters, and events is what the parser emitted.  events  *)
(* depends on text alone, so the chunks that it came in don't matter.      *)
(*                                                                         *)
(* "LF", "CR" and "BOM" stand for these characters.  An id is <<>> before  *)
(* the first id line, and <<value>> after it.                              *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Chunks, MaxFeeds

VARIABLES feeds, text, events

vars == <<feeds, text, events>>

HasColon(line) == \E i \in 1..Len(line) : line[i] = ":"

Colon(line) == CHOOSE i \in 1..Len(line) : line[i] = ":" /\ \A j \in 1..(i - 1) : line[j] # ":"

Field(line) == IF HasColon(line) THEN SubSeq(line, 1, Colon(line) - 1) ELSE line

Value(line) ==
  IF HasColon(line)
  THEN LET rest == SubSeq(line, Colon(line) + 1, Len(line))
       IN  IF rest # <<>> /\ rest[1] = " " THEN Tail(rest) ELSE rest
  ELSE <<>>

Digits == {"0", "1", "2", "3", "4", "5", "6", "7", "8", "9"}

IsNumber(value) == value # <<>> /\ \A i \in 1..Len(value) : value[i] \in Digits

Message == <<"m", "e", "s", "s", "a", "g", "e">>

EmptyLine(q) ==
  [q EXCEPT
    !.name = <<>>,
    !.data = <<>>,
    !.out = IF q.data = <<>> THEN @ ELSE
      Append(@, [
        tag |-> "Event",
        id |-> q.id,
        event |-> IF q.name = <<>> THEN Message ELSE q.name,
        data |-> SubSeq(q.data, 1, Len(q.data) - 1)
      ])]

FieldLine(q) ==
  LET field == Field(q.line)
      value == Value(q.line)
  IN  CASE field = <<"d", "a", "t", "a">> -> [q EXCEPT !.data = @ \o Append(value, "LF")]
        [] field = <<"e", "v", "e", "n", "t">> -> [q EXCEPT !.name = value]
        [] field = <<"i", "d">> -> [q EXCEPT !.id = <<value>>]
        [] field = <<"r", "e", "t", "r", "y">> /\ IsNumber(value) ->
             [q EXCEPT !.out = Append(@, [tag |-> "Retry", id |-> q.id, event |-> <<>>, data |-> value])]
        [] OTHER -> q

EndLine(q, c) ==
  LET ended == IF q.line = <<>> THEN EmptyLine(q) ELSE FieldLine(q)
  IN  [ended EXCEPT !.line = <<>>, !.afterCR = (c = "CR"), !.isFirst = FALSE]

Read(q, c) ==
  IF q.isFirst /\ c = "BOM" THEN [q EXCEPT !.isFirst = FALSE]
  ELSE IF q.afterCR /\ c = "LF" THEN [q EXCEPT !.afterCR = FALSE]
  ELSE IF c \in {"CR", "LF"} THEN EndLine(q, c)
  ELSE [q EXCEPT !.line = Append(@, c), !.afterCR = FALSE, !.isFirst = FALSE]

Start == [isFirst |-> TRUE, afterCR |-> FALSE, line |-> <<>>, id |-> <<>>, name |-> <<>>, data |-> <<>>, out |-> <<>>]

INSTANCE Scan WITH Step <- Read

Events(t) == Scan(Start, t).out

Init == feeds = 0 /\ text = <<>> /\ events = <<>>

Feed(chunk) ==
  /\ feeds < MaxFeeds
  /\ feeds' = feeds + 1
  /\ text' = text \o chunk
  /\ events' = Events(text')

Next == \E chunk \in Chunks : Feed(chunk)

Spec == Init /\ [][Next]_vars

DependsOnTextAlone == events = Events(text)

NeverTakesBack == [][SubSeq(events', 1, Len(events)) = events]_vars
=============================================================================
