---------------------------- MODULE GraphqlSocket ----------------------------
(* The operations of a client that share one graphql-transport-ws connection. *)
(* The first one opens it, an operation subscribes only once the server has   *)
(* acknowledged the connection, and the last one closes it.                   *)
EXTENDS FiniteSets

CONSTANT Operations

VARIABLES
  link,   \* the connection
  state   \* of each operation

vars == <<link, state>>

Links == {"none", "opening", "ready"}

States == {"new", "waiting", "open", "ended", "failed"}

Active(o) == state[o] \in {"waiting", "open"}

IsLast(o) == \A other \in Operations \ {o}: ~Active(other)

Init ==
  /\ link = "none"
  /\ state = [o \in Operations |-> "new"]

Start(o) ==
  /\ state[o] = "new"
  /\ IF link = "ready"
       THEN /\ state' = [state EXCEPT ![o] = "open"]
            /\ UNCHANGED link
       ELSE /\ state' = [state EXCEPT ![o] = "waiting"]
            /\ link' = "opening"

Acknowledge ==
  /\ link = "opening"
  /\ link' = "ready"
  /\ state' = [o \in Operations |-> IF state[o] = "waiting" THEN "open" ELSE state[o]]

(* The server completes an operation, or its caller stops it. *)
End(o) ==
  /\ Active(o)
  /\ state' = [state EXCEPT ![o] = "ended"]
  /\ link' = IF IsLast(o) THEN "none" ELSE link

(* The connection closes, sends something invalid, or isn't acknowledged in time. *)
Lose ==
  /\ link # "none"
  /\ link' = "none"
  /\ state' = [o \in Operations |-> IF Active(o) THEN "failed" ELSE state[o]]

Answer == Acknowledge \/ Lose

Next ==
  \/ \E o \in Operations: Start(o) \/ End(o)
  \/ Answer

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(link = "opening" /\ Answer)
-----------------------------------------------------------------------------
TypeOK ==
  /\ link \in Links
  /\ state \in [Operations -> States]

Inv ==
  /\ TypeOK
  \* Nobody subscribes before the acknowledgement, and nobody waits after it.
  /\ \A o \in Operations: state[o] = "open" => link = "ready"
  /\ \A o \in Operations: state[o] = "waiting" => link = "opening"
  \* A connection that nobody uses is closed.
  /\ link # "none" => \E o \in Operations: Active(o)

(* An operation that is over stays over. *)
Final == [][\A o \in Operations: state[o] \in {"ended", "failed"} => state'[o] = state[o]]_vars

Waits(o) == o \in Operations /\ state[o] = "waiting"

(* No operation waits for ever. *)
Settles == \A o \in Operations: Waits(o) ~> ~Waits(o)
=============================================================================
