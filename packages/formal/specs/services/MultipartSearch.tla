--------------------------- MODULE MultipartSearch ---------------------------
(* The search for a boundary in bytes that arrive in pieces of any length.  *)
(* It keeps the end of what it has when that can be the start of a match.   *)
EXTENDS Integers

CONSTANTS
  Byte,
  Text,    \* all the bytes that will ever arrive
  Needle,
  Size     \* the length of Needle

ASSUME Types ==
  /\ Size \in Nat \ {0}
  /\ Text \in [Nat -> Byte]
  /\ Needle \in [0..(Size - 1) -> Byte]

(* The boundary of a multipart body starts with "\r" and has no other one.  *)
(* Without this, Keep can drop a match: see                                 *)
(* repros/bugs/services-multipart-search-split.ts.                          *)
FirstIsUnique == \A i \in 1..(Size - 1): Needle[i] # Needle[0]

VARIABLES
  received,  \* the number of bytes that arrived
  position,  \* the bytes before it are handed out or were part of a match
  found      \* where the reported matches start

vars == <<received, position, found>>

Match(s) == \A i \in 0..(Size - 1): Text[s + i] = Needle[i]
IsWhole(s) == Match(s) /\ position <= s /\ s + Size <= received

Init == received = 0 /\ position = 0 /\ found = {}

Receive(count) ==
  /\ received' = received + count
  /\ UNCHANGED <<position, found>>

(* The first match that is there. *)
Report(s) ==
  /\ IsWhole(s)
  /\ \A earlier \in position..(s - 1): ~Match(earlier)
  /\ found' = found \cup {s}
  /\ position' = s + Size
  /\ UNCHANGED received

(* Byte i of the needle is the last one that arrived, and the first byte of  *)
(* the needle is i bytes before it.                                         *)
Candidate(i) ==
  /\ i \in 0..(Size - 1)
  /\ position <= received - 1 - i
  /\ Text[received - 1] = Needle[i]
  /\ Text[received - 1 - i] = Needle[0]

(* Without a match, it hands out everything before a candidate. *)
Keep ==
  /\ position < received
  /\ \A s \in Nat: ~IsWhole(s)
  /\ \/ \E i \in 0..(Size - 1): Candidate(i) /\ position' = received - 1 - i
     \/ (\A i \in 0..(Size - 1): ~Candidate(i)) /\ position' = received
  /\ UNCHANGED <<received, found>>

Next == (\E count \in Nat: Receive(count)) \/ (\E s \in Nat: Report(s)) \/ Keep

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
TypeOK ==
  /\ received \in Nat
  /\ position \in Nat
  /\ position <= received
  /\ found \in SUBSET Nat

Covered(s) == \E f \in found: f < s /\ s < f + Size

(* A match that it is past was reported, or is inside of a reported one. *)
NothingIsLost == \A s \in Nat: Match(s) /\ s < position => s \in found \/ Covered(s)

FindsOnlyMatches == \A f \in found: Match(f) /\ f + Size <= position

Inv == TypeOK /\ NothingIsLost /\ FindsOnlyMatches
=============================================================================
