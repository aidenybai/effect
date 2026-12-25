---------------------------- MODULE SqlIdentifier ----------------------------
(* How an SQL identifier is put in quotes, next to the database that reads   *)
(* it. A quote inside is doubled, and a dot ends one name and starts the     *)
(* next. No text can leave the quotes in another way.                        *)
EXTENDS Integers, Sequences

CONSTANTS Char, Word

Quote == "quote"
Dot == "dot"
Separator == "separator"

ASSUME Types == Word \in Seq(Char) /\ Quote \in Char /\ Dot \in Char /\ Separator \notin Char

VARIABLES
  read,      \* the number of characters of Word that the writer read
  database,  \* where the database is, and the names that it read
  isDone

vars == <<read, database, isDone>>

Places == {"outside", "inside", "afterQuote", "ended"}
Databases == [at: Places, names: Seq(Char \cup {Separator})]

(* The database reads one character. After a quote inside a name it needs   *)
(* the next one to know whether the name ended.                             *)
Feed(d, char) ==
  CASE d.at = "outside" /\ char = Quote -> [d EXCEPT !.at = "inside"]
    [] d.at = "inside" /\ char = Quote -> [d EXCEPT !.at = "afterQuote"]
    [] d.at = "inside" /\ char # Quote -> [d EXCEPT !.names = Append(@, char)]
    [] d.at = "afterQuote" /\ char = Quote -> [at |-> "inside", names |-> Append(d.names, Quote)]
    [] d.at = "afterQuote" /\ char = Dot -> [at |-> "outside", names |-> Append(d.names, Separator)]
    [] OTHER -> [d EXCEPT !.at = "ended"]

Write(d, char) ==
  CASE char = Quote -> Feed(Feed(d, Quote), Quote)
    [] char = Dot -> Feed(Feed(Feed(d, Quote), Dot), Quote)
    [] OTHER -> Feed(d, char)

Init == read = 0 /\ database = Feed([at |-> "outside", names |-> <<>>], Quote) /\ isDone = FALSE

Read ==
  /\ ~isDone
  /\ read < Len(Word)
  /\ read' = read + 1
  /\ database' = Write(database, Word[read + 1])
  /\ UNCHANGED isDone

End ==
  /\ ~isDone
  /\ read = Len(Word)
  /\ database' = Feed(database, Quote)
  /\ isDone' = TRUE
  /\ UNCHANGED read

Next == Read \/ End

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
Names(word) == [i \in 1..Len(word) |-> IF word[i] = Dot THEN Separator ELSE word[i]]

TypeOK == read \in 0..Len(Word) /\ database \in Databases /\ isDone \in BOOLEAN

(* The database stays inside the quotes and has the same characters. *)
SamePrefix == ~isDone => database = [at |-> "inside", names |-> Names(SubSeq(Word, 1, read))]

RoundTrip == isDone => database = [at |-> "afterQuote", names |-> Names(Word)]

Inv == TypeOK /\ SamePrefix /\ RoundTrip

(* Whatever follows, except another quote, ends the identifier there. *)
EndsThere ==
  isDone => \A char \in Char \ {Quote, Dot}: Feed(database, char) = [at |-> "ended", names |-> Names(Word)]
=============================================================================
