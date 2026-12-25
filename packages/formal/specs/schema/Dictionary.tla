----------------------------- MODULE Dictionary -----------------------------
(***************************************************************************)
(* The connection dictionary of effect/encoding/SchemaBinary, for one      *)
(* table of strings.  The writer and the reader each build the table from *)
(* the same frames, and a string that comes back is a reference into it.  *)
(* A frame that fails to encode is never sent, so the writer has to take   *)
(* its strings out again.  The reader may lag behind by any number of      *)
(* strings.  There is no bound on the strings, the frames or the limits.   *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Text, WatchLimit, MaxEntries
ASSUME LimitTypes == WatchLimit \in Nat /\ MaxEntries \in Nat

VARIABLES
  sent, wire, tables,        \* what was sent, and the writer's table before and after each string
  frame, draft, draftTables, \* the same with the frame that is being written
  got, table                 \* what the reader has, and its table
vars == <<sent, wire, tables, frame, draft, draftTables, got, table>>

Modes == {"watching", "referencing", "gaveUp"}
Table == [values : Seq(Text), mode : Modes]
Token == [kind : {"plain", "new"}, text : Text] \cup [kind : {"reference"}, index : Nat]

Has(t, x) == \E i \in 1 .. Len(t.values) : t.values[i] = x
IndexOf(t, x) == CHOOSE i \in 1 .. Len(t.values) : t.values[i] = x

Watch(t, x) ==
  IF Has(t, x) THEN [values |-> t.values, mode |-> "referencing"]
  ELSE [values |-> Append(t.values, x),
        mode |-> IF Len(t.values) + 1 >= WatchLimit THEN "gaveUp" ELSE "watching"]
Add(t, x) == IF Len(t.values) >= MaxEntries THEN t ELSE [values |-> Append(t.values, x), mode |-> t.mode]

(* encodeString *)
Written(t, x) ==
  IF t.mode # "referencing" THEN [kind |-> "plain", text |-> x]
  ELSE IF Has(t, x) THEN [kind |-> "reference", index |-> IndexOf(t, x)]
  ELSE [kind |-> "new", text |-> x]
AfterWrite(t, x) ==
  IF t.mode = "gaveUp" THEN t
  ELSE IF t.mode = "watching" THEN Watch(t, x)
  ELSE IF Has(t, x) THEN t ELSE Add(t, x)

(* decodeString, which only has the token *)
ReadText(t, k) == IF k.kind = "reference" THEN t.values[k.index] ELSE k.text
AfterRead(t, k) ==
  IF t.mode = "gaveUp" THEN t
  ELSE IF t.mode = "watching" THEN Watch(t, k.text)
  ELSE IF k.kind = "reference" THEN t ELSE Add(t, k.text)

Last(s) == s[Len(s)]
New == [values |-> <<>>, mode |-> "watching"]

Init ==
  /\ sent = <<>> /\ wire = <<>> /\ tables = <<New>>
  /\ frame = <<>> /\ draft = <<>> /\ draftTables = <<New>>
  /\ got = <<>> /\ table = New

Encode(x) ==
  /\ frame' = Append(frame, x)
  /\ draft' = Append(draft, Written(Last(draftTables), x))
  /\ draftTables' = Append(draftTables, AfterWrite(Last(draftTables), x))
  /\ UNCHANGED <<sent, wire, tables, got, table>>

(* dictCommit *)
Send ==
  /\ sent' = frame
  /\ wire' = draft
  /\ tables' = draftTables
  /\ UNCHANGED <<frame, draft, draftTables, got, table>>

(* dictRollback cuts the table to its old length and puts the old mode back. *)
RolledBack ==
  [values |-> SubSeq(Last(draftTables).values, 1, Len(Last(tables).values)), mode |-> Last(tables).mode]
Fail ==
  /\ frame' = sent
  /\ draft' = wire
  /\ draftTables' = [tables EXCEPT ![Len(tables)] = RolledBack]
  /\ UNCHANGED <<sent, wire, tables, got, table>>

Read ==
  /\ Len(got) < Len(wire)
  /\ LET token == wire[Len(got) + 1]
     IN  /\ got' = Append(got, ReadText(table, token))
         /\ table' = AfterRead(table, token)
  /\ UNCHANGED <<sent, wire, tables, frame, draft, draftTables>>

Next == (\E x \in Text : Encode(x)) \/ Send \/ Fail \/ Read
Spec == Init /\ [][Next]_vars /\ WF_vars(Read)

(* The reader gets the strings that were sent, in order, and its table is the one the writer had. *)
IsPrefix(s, t) == Len(s) <= Len(t) /\ \A i \in 1 .. Len(s) : s[i] = t[i]
ReadsWhatWasSent == IsPrefix(got, sent)
TablesAgree == Len(got) = Len(wire) => table = Last(tables)
=============================================================================
