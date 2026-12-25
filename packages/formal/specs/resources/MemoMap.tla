------------------------------ MODULE MemoMap ------------------------------
(***************************************************************************)
(* How the MemoMap of effect/Layer shares the builds of one layer between  *)
(* scopes.  observers[b] are the scopes that own build b, count[b] is the  *)
(* number that the memo map keeps, waiting[b] are the requesters that wait *)
(* for b to end, and entry holds the build in the map, if there is one.    *)
(* What b acquired is released when open[b] ends.                          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Builds, Scopes

ASSUME ScopesType == IsFiniteSet(Scopes)

VARIABLES phase, open, observers, count, waiting, entry, closed

vars == <<phase, open, observers, count, waiting, entry, closed>>

Init ==
  /\ phase = [b \in Builds |-> "new"]
  /\ open = [b \in Builds |-> FALSE]
  /\ observers = [b \in Builds |-> {}]
  /\ count = [b \in Builds |-> 0]
  /\ waiting = [b \in Builds |-> {}]
  /\ entry = {}
  /\ closed = {}

IsNew(s) == s \notin closed /\ \A b \in Builds : s \notin observers[b] /\ s \notin waiting[b]

Start(s, b) ==
  /\ IsNew(s)
  /\ entry = {}
  /\ phase[b] = "new"
  /\ phase' = [phase EXCEPT ![b] = "building"]
  /\ open' = [open EXCEPT ![b] = TRUE]
  /\ observers' = [observers EXCEPT ![b] = {s}]
  /\ count' = [count EXCEPT ![b] = 1]
  /\ waiting' = [waiting EXCEPT ![b] = {s}]
  /\ entry' = {b}
  /\ UNCHANGED closed

Share(s, b) ==
  /\ IsNew(s)
  /\ b \in entry
  /\ observers' = [observers EXCEPT ![b] = @ \cup {s}]
  /\ count' = [count EXCEPT ![b] = @ + 1]
  /\ waiting' = [waiting EXCEPT ![b] = IF phase[b] = "building" THEN @ \cup {s} ELSE @]
  /\ UNCHANGED <<phase, open, entry, closed>>

Succeed(b) ==
  /\ phase[b] = "building"
  /\ phase' = [phase EXCEPT ![b] = "built"]
  /\ waiting' = [waiting EXCEPT ![b] = {}]
  /\ UNCHANGED <<open, observers, count, entry, closed>>

(* Everybody who waits gets the failure, also when the first requester was  *)
(* interrupted, and gives the build up.                                     *)
Fail(b) ==
  /\ phase[b] = "building"
  /\ phase' = [phase EXCEPT ![b] = "failed"]
  /\ waiting' = [waiting EXCEPT ![b] = {}]
  /\ observers' = [observers EXCEPT ![b] = {}]
  /\ count' = [count EXCEPT ![b] = 0]
  /\ open' = [open EXCEPT ![b] = FALSE]
  /\ entry' = entry \ {b}
  /\ UNCHANGED closed

(* A requester is interrupted while it waits for a build that another one runs. *)
GiveUp(s, b) ==
  /\ s \in waiting[b]
  /\ waiting' = [waiting EXCEPT ![b] = @ \ {s}]
  /\ observers' = [observers EXCEPT ![b] = @ \ {s}]
  /\ count' = [count EXCEPT ![b] = IF s \in observers[b] THEN @ - 1 ELSE @]
  /\ open' = [open EXCEPT ![b] = @ /\ observers[b] # {s}]
  /\ entry' = {c \in entry : c = b => observers[b] # {s}}
  /\ UNCHANGED <<phase, closed>>

(* The last scope to close ends the build, and a later request starts anew. *)
Close(s) ==
  /\ s \notin closed
  /\ closed' = closed \cup {s}
  /\ observers' = [b \in Builds |-> observers[b] \ {s}]
  /\ count' = [b \in Builds |-> IF s \in observers[b] THEN count[b] - 1 ELSE count[b]]
  /\ open' = [b \in Builds |-> open[b] /\ observers[b] # {s}]
  /\ entry' = {b \in entry : observers[b] # {s}}
  /\ UNCHANGED <<phase, waiting>>

Next ==
  \/ \E s \in Scopes : Close(s)
  \/ \E b \in Builds :
       \/ Succeed(b) \/ Fail(b)
       \/ \E s \in Scopes : Start(s, b) \/ Share(s, b) \/ GiveUp(s, b)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ \A b \in Builds : WF_vars(Succeed(b) \/ Fail(b))

TypeOK ==
  /\ phase \in [Builds -> {"new", "building", "built", "failed"}]
  /\ open \in [Builds -> BOOLEAN]
  /\ observers \in [Builds -> SUBSET Scopes]
  /\ count \in [Builds -> Nat]
  /\ waiting \in [Builds -> SUBSET Scopes]
  /\ entry \in SUBSET Builds
  /\ closed \in SUBSET Scopes

(* What a build acquired is open exactly while an open scope owns it. *)
OpenWhileOwned == \A b \in Builds : open[b] <=> observers[b] # {}

OwnersAreOpen == \A b \in Builds : observers[b] \cap closed = {}

(* Two builds of one layer are never open at once. *)
BuiltOnce == \A b, c \in Builds : open[b] /\ open[c] => b = c

EntryIsOpen == \A b \in Builds : b \in entry <=> open[b]

CountIsRight == \A b \in Builds : count[b] = Cardinality(observers[b])

WaitersHaveBuild ==
  \A b \in Builds : waiting[b] # {} => phase[b] = "building"

NewIsClosed ==
  \A b \in Builds : phase[b] \in {"new", "failed"} => ~open[b]

Inv ==
  /\ TypeOK /\ OpenWhileOwned /\ OwnersAreOpen /\ BuiltOnce
  /\ EntryIsOpen /\ CountIsRight /\ WaitersHaveBuild /\ NewIsClosed

OpenedOnce == [][\A b \in Builds : phase[b] # "new" /\ ~open[b] => ~open'[b]]_vars

NobodyHangs == \A b \in Builds : waiting[b] # {} ~> waiting[b] = {}
=============================================================================
