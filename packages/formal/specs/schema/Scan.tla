--------------------------------- MODULE Scan ---------------------------------
(***************************************************************************)
(* A parser that reads a text one item at a time.  Scan(p, t) is the state *)
(* after the parser reads t from the state p.  The streaming decoders of   *)
(* effect/encoding (Sse, Ndjson, JsonArray, Csv, Xml, Tar) promise         *)
(* the result of such a scan for every split of the text into chunks.      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Step(_, _)

ScanStates(p, t) ==
  LET states[n \in Nat] == IF n = 0 THEN p ELSE Step(states[n - 1], t[n])
  IN  states

Scan(p, t) == ScanStates(p, t)[Len(t)]
=============================================================================
