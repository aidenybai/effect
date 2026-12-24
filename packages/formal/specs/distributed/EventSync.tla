------------------------------ MODULE EventSync ------------------------------
(***************************************************************************)
(* The journals of effect/eventlog clients that sync with one server. A    *)
(* client writes entries to its journal and uploads them. The server gives *)
(* each new entry the next sequence number and ignores one it has. Clients *)
(* read the server from their cursor on. Any request or answer can get     *)
(* lost, after which the client sends or reads again.                      *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Clients, Entries

VARIABLES journal, pending, cursor, sequence, last, flight

vars == <<journal, pending, cursor, sequence, last, flight>>

(* sequence[e] is the place of e in the log of the server, and 0 when it is not there. *)
Init ==
  /\ journal = [c \in Clients |-> {}]
  /\ pending = [c \in Clients |-> {}]
  /\ cursor = [c \in Clients |-> 0]
  /\ sequence = [e \in Entries |-> 0]
  /\ last = 0
  /\ flight = {}

(* The id of an entry is new, so no other client writes it. *)
Write(c, e) ==
  /\ \A d \in Clients : e \notin journal[d]
  /\ journal' = [journal EXCEPT ![c] = @ \cup {e}]
  /\ pending' = [pending EXCEPT ![c] = @ \cup {e}]
  /\ UNCHANGED <<cursor, sequence, last, flight>>

(* A copy of the upload stays on the way, so the server may see it twice. *)
Upload(c, e) ==
  /\ e \in pending[c]
  /\ flight' = flight \cup {<<c, e>>}
  /\ UNCHANGED <<journal, pending, cursor, sequence, last>>

Receive(c, e) ==
  /\ <<c, e>> \in flight
  /\ IF sequence[e] = 0
       THEN sequence' = [sequence EXCEPT ![e] = last + 1] /\ last' = last + 1
       ELSE UNCHANGED <<sequence, last>>
  /\ UNCHANGED <<journal, pending, cursor, flight>>

(* The server acknowledges what is in its log, new or not. *)
Acknowledge(c, e) ==
  /\ e \in pending[c] /\ sequence[e] > 0
  /\ pending' = [pending EXCEPT ![c] = @ \ {e}]
  /\ UNCHANGED <<journal, cursor, sequence, last, flight>>

(* The client imports the entry after its cursor, and keeps its own copy of one it has. *)
Import(c, e) ==
  /\ sequence[e] = cursor[c] + 1
  /\ journal' = [journal EXCEPT ![c] = @ \cup {e}]
  /\ cursor' = [cursor EXCEPT ![c] = @ + 1]
  /\ UNCHANGED <<pending, sequence, last, flight>>

Next ==
  \E c \in Clients, e \in Entries :
    Write(c, e) \/ Upload(c, e) \/ Receive(c, e) \/ Acknowledge(c, e) \/ Import(c, e)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ journal \in [Clients -> SUBSET Entries]
  /\ pending \in [Clients -> SUBSET Entries]
  /\ cursor \in [Clients -> Nat]
  /\ sequence \in [Entries -> Nat]
  /\ last \in Nat
  /\ flight \subseteq Clients \X Entries

(* No two entries of the log have the same place, so no reader skips one. *)
NoDuplicates ==
  /\ \A e \in Entries : sequence[e] <= last
  /\ \A d, e \in Entries : sequence[d] > 0 /\ sequence[d] = sequence[e] => d = e

NoHoles == \A n \in 1..last : \E e \in Entries : sequence[e] = n

(* An entry that the server does not have is still going to be uploaded. *)
NothingLost ==
  /\ \A c \in Clients, e \in Entries :
       e \in journal[c] /\ sequence[e] = 0 => \E d \in Clients : e \in pending[d]
  /\ \A c \in Clients : pending[c] \subseteq journal[c]
  /\ \A c \in Clients, e \in Entries : <<c, e>> \in flight => e \in journal[c]
  /\ \A e \in Entries : sequence[e] > 0 => \E c \in Clients : e \in journal[c]

(* A client has every entry up to its cursor. *)
CursorIsExact ==
  \A c \in Clients :
    /\ cursor[c] <= last
    /\ \A e \in Entries : sequence[e] \in 1..cursor[c] => e \in journal[c]

Inv == TypeOK /\ NoDuplicates /\ NoHoles /\ NothingLost /\ CursorIsExact

(* When all is uploaded and read, every client has the same entries. *)
Converges ==
  (\A c \in Clients : pending[c] = {} /\ cursor[c] = last) =>
    \A c, d \in Clients : journal[c] = journal[d]
===============================================================================
