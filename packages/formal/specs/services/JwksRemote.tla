----------------------------- MODULE JwksRemote ------------------------------
(* A key set that is fetched on first use and used for TimeToLive. Callers    *)
(* share one request. An unknown key fetches the set again, and after a       *)
(* failure nobody fetches, for as long as Cooldown since the last request.    *)
EXTENDS Integers

CONSTANTS Callers, Kids, TimeToLive, Cooldown

ASSUME Times == TimeToLive \in Nat \ {0} /\ Cooldown \in Nat

VARIABLES
  now,
  keys,        \* the last set
  until,       \* when it expires; the start for no set
  isFetching,
  lastAttempt, \* when the last request started
  hasFailed,   \* the last request that ended failed
  isClosed,
  wanted,      \* the key that a caller asked for
  answer       \* what it got

vars == <<now, keys, until, isFetching, lastAttempt, hasFailed, isClosed, wanted, answer>>

Answers == {"none", "waiting", "found", "missing", "unavailable"}

IsFresh == now < until

IsCooling == now - lastAttempt < Cooldown

Init ==
  /\ now = 0
  /\ keys = {}
  /\ until = 0
  /\ isFetching = FALSE
  /\ lastAttempt = -Cooldown
  /\ hasFailed = FALSE
  /\ isClosed = FALSE
  /\ wanted \in [Callers -> Kids]
  /\ answer = [c \in Callers |-> "none"]

(* A caller that needs no request, or that joins the one in flight. *)
Ask(c, kid) ==
  /\ answer[c] # "waiting"
  /\ wanted' = [wanted EXCEPT ![c] = kid]
  /\ \/ /\ isClosed
        /\ answer' = [answer EXCEPT ![c] = "unavailable"]
     \/ /\ ~isClosed /\ IsFresh /\ kid \in keys
        /\ answer' = [answer EXCEPT ![c] = "found"]
     \/ /\ ~isClosed /\ ~(IsFresh /\ kid \in keys) /\ isFetching
        /\ answer' = [answer EXCEPT ![c] = "waiting"]
     \/ /\ ~isClosed /\ IsFresh /\ kid \notin keys /\ ~isFetching /\ IsCooling
        /\ answer' = [answer EXCEPT ![c] = "missing"]
     \/ /\ ~isClosed /\ ~IsFresh /\ ~isFetching /\ hasFailed /\ IsCooling
        /\ answer' = [answer EXCEPT ![c] = "unavailable"]
  /\ UNCHANGED <<now, keys, until, isFetching, lastAttempt, hasFailed, isClosed>>

(* The caller starts a request and waits for it. *)
Fetch(c, kid) ==
  /\ answer[c] # "waiting"
  /\ ~isClosed
  /\ ~isFetching
  /\ ~(IsFresh /\ kid \in keys)
  /\ IsCooling => ~IsFresh /\ ~hasFailed
  /\ wanted' = [wanted EXCEPT ![c] = kid]
  /\ answer' = [answer EXCEPT ![c] = "waiting"]
  /\ isFetching' = TRUE
  /\ lastAttempt' = now
  /\ UNCHANGED <<now, keys, until, hasFailed, isClosed>>

Succeed(set) ==
  /\ isFetching
  /\ isFetching' = FALSE
  /\ keys' = set
  /\ until' = now + TimeToLive
  /\ hasFailed' = FALSE
  /\ answer' = [c \in Callers |->
       IF answer[c] # "waiting" THEN answer[c] ELSE IF wanted[c] \in set THEN "found" ELSE "missing"]
  /\ UNCHANGED <<now, lastAttempt, isClosed, wanted>>

(* Also when it takes too long. *)
Fail ==
  /\ isFetching
  /\ isFetching' = FALSE
  /\ hasFailed' = TRUE
  /\ answer' = [c \in Callers |-> IF answer[c] = "waiting" THEN "unavailable" ELSE answer[c]]
  /\ UNCHANGED <<now, keys, until, lastAttempt, isClosed, wanted>>

(* The request goes on for the others and for the next caller. *)
Interrupt(c) ==
  /\ answer[c] = "waiting"
  /\ answer' = [answer EXCEPT ![c] = "none"]
  /\ UNCHANGED <<now, keys, until, isFetching, lastAttempt, hasFailed, isClosed, wanted>>

Close ==
  /\ ~isClosed
  /\ isClosed' = TRUE
  /\ isFetching' = FALSE
  /\ answer' = [c \in Callers |-> IF answer[c] = "waiting" THEN "unavailable" ELSE answer[c]]
  /\ hasFailed' \in {hasFailed, isFetching}
  /\ UNCHANGED <<now, keys, until, lastAttempt, wanted>>

Tick ==
  /\ now' = now + 1
  /\ UNCHANGED <<keys, until, isFetching, lastAttempt, hasFailed, isClosed, wanted, answer>>

End == Fail \/ \E set \in SUBSET Kids: Succeed(set)

Next ==
  \/ \E c \in Callers, kid \in Kids: Ask(c, kid) \/ Fetch(c, kid)
  \/ \E c \in Callers: Interrupt(c)
  \/ End
  \/ Close
  \/ Tick

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(End)
-----------------------------------------------------------------------------
TypeOK ==
  /\ now \in Nat
  /\ keys \in SUBSET Kids
  /\ until \in Nat
  /\ isFetching \in BOOLEAN
  /\ lastAttempt \in Int
  /\ hasFailed \in BOOLEAN
  /\ isClosed \in BOOLEAN
  /\ wanted \in [Callers -> Kids]
  /\ answer \in [Callers -> Answers]

Inv ==
  /\ TypeOK
  /\ until <= now + TimeToLive
  /\ lastAttempt <= now
  /\ isClosed => ~isFetching
  /\ \A c \in Callers: answer[c] = "waiting" => isFetching

(* A caller only gets a key that is in a set which hasn't expired. *)
Current ==
  [][\A c \in Callers: answer'[c] = "found" /\ (answer[c] # "found" \/ wanted'[c] # wanted[c]) =>
      wanted'[c] \in keys' /\ now' < until' /\ until' <= now' + TimeToLive]_vars

(* Two requests are Cooldown apart, unless the first one's set has already expired. *)
Spaced ==
  [][~isFetching /\ isFetching' => now - lastAttempt >= Cooldown \/ (~hasFailed /\ now >= until)]_vars

(* No caller starts a request while one is in flight. *)
Shared == [][isFetching /\ isFetching' => lastAttempt' = lastAttempt]_vars

Waits(c) == c \in Callers /\ answer[c] = "waiting"

(* Every caller gets an answer, since the request has a timeout. *)
Ends == \A c \in Callers: Waits(c) ~> ~Waits(c)
-----------------------------------------------------------------------------
(* For the model checker *)
Bound == now <= 5
=============================================================================
