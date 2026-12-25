---------------------------- MODULE MessageStorage ----------------------------
(***************************************************************************)
(* The requests of effect/cluster/MessageStorage: they are deduplicated by *)
(* primary key, claimed by runners, answered with chunks that the caller   *)
(* acknowledges one by one, and ended by one exit. Claims lapse at any     *)
(* moment, so two runners may run the same request. Senders and runners    *)
(* retry what they saved, and the constraints of the SQL tables drop the   *)
(* second copy.                                                            *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Keys, Ids, Runners, None

ASSUME Types == None \notin Ids

VARIABLES saved, sentTo, claimed, work, chunks, acked, exits

vars == <<saved, sentTo, claimed, work, chunks, acked, exits>>

(* saved[k] is the id of the request stored for the primary key k, sentTo[i] the ids that callers use for i. *)
Init ==
  /\ saved = [k \in Keys |-> None]
  /\ sentTo = [i \in Ids |-> None]
  /\ claimed = [k \in Keys |-> FALSE]
  /\ work = [r \in Runners |-> [k \in Keys |-> 0]]
  /\ chunks = [k \in Keys |-> 0]
  /\ acked = [k \in Keys |-> 0]
  /\ exits = [k \in Keys |-> 0]

(* A caller sends the request i for the key k. A duplicate is told the id of the first. *)
Save(i, k) ==
  /\ sentTo[i] = None
  /\ saved' = IF saved[k] = None THEN [saved EXCEPT ![k] = i] ELSE saved
  /\ sentTo' = [sentTo EXCEPT ![i] = saved'[k]]
  /\ UNCHANGED <<claimed, work, chunks, acked, exits>>

IsUnprocessed(k) == saved[k] # None /\ exits[k] = 0 /\ chunks[k] = acked[k]

(* A runner reads the request, and continues after the last chunk that was sent. *)
Claim(r, k) ==
  /\ IsUnprocessed(k) /\ ~claimed[k] /\ work[r][k] = 0
  /\ claimed' = [claimed EXCEPT ![k] = TRUE]
  /\ work' = [work EXCEPT ![r][k] = chunks[k] + 1]
  /\ UNCHANGED <<saved, sentTo, chunks, acked, exits>>

(* The claim expires, or the shard of the request moves. *)
Lapse(k) ==
  /\ claimed[k]
  /\ claimed' = [claimed EXCEPT ![k] = FALSE]
  /\ UNCHANGED <<saved, sentTo, work, chunks, acked, exits>>

Crash(r, k) ==
  /\ work' = [work EXCEPT ![r][k] = 0]
  /\ UNCHANGED <<saved, sentTo, claimed, chunks, acked, exits>>

(* The sequence number of a chunk is unique for its request. *)
SaveChunk(r, k) ==
  /\ work[r][k] > 0
  /\ IF work[r][k] = chunks[k] + 1 /\ exits[k] = 0 /\ chunks[k] = acked[k]
       THEN /\ chunks' = [chunks EXCEPT ![k] = @ + 1]
            /\ work' = [work EXCEPT ![r][k] = @ + 1]
       ELSE /\ work' = [work EXCEPT ![r][k] = 0]
            /\ UNCHANGED chunks
  /\ UNCHANGED <<saved, sentTo, claimed, acked, exits>>

Ack(k) ==
  /\ acked[k] < chunks[k]
  /\ acked' = [acked EXCEPT ![k] = chunks[k]]
  /\ UNCHANGED <<saved, sentTo, claimed, work, chunks, exits>>

(* The exit has a unique kind for its request. *)
SaveExit(r, k) ==
  /\ work[r][k] > 0
  /\ exits' = IF exits[k] = 0 THEN [exits EXCEPT ![k] = 1] ELSE exits
  /\ work' = [work EXCEPT ![r][k] = 0]
  /\ UNCHANGED <<saved, sentTo, claimed, chunks, acked>>

(***************************************************************************)
(* The in-memory storage removes the chunks with the exit, as this action  *)
(* does. SqlMessageStorage keeps them:                                     *)
(* repros/bugs/distributed-sql-reset-keeps-chunks.ts                       *)
(***************************************************************************)
Reset(k) ==
  /\ exits[k] = 1
  /\ \A r \in Runners : work[r][k] = 0
  /\ exits' = [exits EXCEPT ![k] = 0]
  /\ chunks' = [chunks EXCEPT ![k] = 0]
  /\ acked' = [acked EXCEPT ![k] = 0]
  /\ claimed' = [claimed EXCEPT ![k] = FALSE]
  /\ UNCHANGED <<saved, sentTo, work>>

Next ==
  \/ \E i \in Ids, k \in Keys : Save(i, k)
  \/ \E k \in Keys : Lapse(k) \/ Ack(k) \/ Reset(k)
  \/ \E r \in Runners, k \in Keys : Claim(r, k) \/ Crash(r, k) \/ SaveChunk(r, k) \/ SaveExit(r, k)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ saved \in [Keys -> Ids \cup {None}]
  /\ sentTo \in [Ids -> Ids \cup {None}]
  /\ claimed \in [Keys -> BOOLEAN]
  /\ work \in [Runners -> [Keys -> Nat]]
  /\ chunks \in [Keys -> Nat]
  /\ acked \in [Keys -> Nat]
  /\ exits \in [Keys -> 0..1]

(* At most one chunk waits for its acknowledgement, so the caller sees 1, 2, 3 ... once each. *)
OneUnacked == \A k \in Keys : acked[k] \in {chunks[k], chunks[k] - 1}

(* What a runner writes next is never past the end of the stored stream. *)
NoGap == \A r \in Runners, k \in Keys : work[r][k] <= chunks[k] + 1

(* Work exists only for a request that was saved. *)
OnlySaved ==
  /\ \A i \in Ids : sentTo[i] # None => \E k \in Keys : saved[k] = sentTo[i]
  /\ \A k \in Keys : saved[k] = None =>
       chunks[k] = 0 /\ acked[k] = 0 /\ exits[k] = 0 /\ ~claimed[k] /\ \A r \in Runners : work[r][k] = 0

Inv == TypeOK /\ OneUnacked /\ NoGap /\ OnlySaved

(* The first request of a key stays the one that all callers wait for. *)
FirstWins == [][\A k \in Keys : saved[k] # None => saved'[k] = saved[k]]_vars

(* Only a reset takes an exit back, and nothing is sent after one. *)
ExitIsLast ==
  [][\A k \in Keys : exits[k] = 1 /\ exits'[k] = 1 => chunks'[k] = chunks[k]]_vars

Short == \A k \in Keys : chunks[k] <= 2
===============================================================================
