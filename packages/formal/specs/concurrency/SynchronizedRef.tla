--------------------------- MODULE SynchronizedRef ---------------------------
(***************************************************************************)
(* effect/SynchronizedRef. The value is the set of the updates that went   *)
(* into it: update i reads the value and writes it back with i added.      *)
(*                                                                         *)
(*   value      what the ref holds                                         *)
(*   running    the update that runs, or None                              *)
(*   saw[i]     the value that update i read                               *)
(*   waiting    updates that wait for their turn                           *)
(*   succeeded  updates that reported success                              *)
(*   dropped    updates that failed, changed nothing or were interrupted   *)
(***************************************************************************)
EXTENDS Naturals

CONSTANT Updates

ASSUME ConstantTypes == Updates \subseteq Nat \ {0}

VARIABLES value, running, saw, waiting, succeeded, dropped

vars == <<value, running, saw, waiting, succeeded, dropped>>

None == 0

Arrived == waiting \cup succeeded \cup dropped \cup {running}

Init ==
  /\ value = {} /\ running = None
  /\ saw = [i \in Updates |-> {}]
  /\ waiting = {} /\ succeeded = {} /\ dropped = {}

Wait(i) ==
  /\ i \notin Arrived
  /\ running # None \/ waiting # {}
  /\ waiting' = waiting \cup {i}
  /\ UNCHANGED <<value, running, saw, succeeded, dropped>>

(* An update that takes a while starts. *)
Start(i) ==
  /\ i \notin Arrived \/ i \in waiting
  /\ running = None
  /\ running' = i
  /\ saw' = [saw EXCEPT ![i] = value]
  /\ waiting' = waiting \ {i}
  /\ UNCHANGED <<value, succeeded, dropped>>

Finish ==
  /\ running # None
  /\ value' = saw[running] \cup {running}
  /\ succeeded' = succeeded \cup {running}
  /\ running' = None
  /\ UNCHANGED <<saw, waiting, dropped>>

(* The running update fails, decides to change nothing, or is interrupted. *)
Abandon ==
  /\ running # None
  /\ dropped' = dropped \cup {running}
  /\ running' = None
  /\ UNCHANGED <<value, saw, waiting, succeeded>>

(* An update that takes no time. *)
Update(i) ==
  /\ i \notin Arrived \/ i \in waiting
  /\ running = None
  /\ saw' = [saw EXCEPT ![i] = value]
  /\ value' = value \cup {i}
  /\ succeeded' = succeeded \cup {i}
  /\ waiting' = waiting \ {i}
  /\ UNCHANGED <<running, dropped>>

(* A waiting update is interrupted. *)
Leave(i) ==
  /\ i \in waiting
  /\ waiting' = waiting \ {i}
  /\ dropped' = dropped \cup {i}
  /\ UNCHANGED <<value, running, saw, succeeded>>

Next ==
  \/ \E i \in Updates : Wait(i) \/ Start(i) \/ Update(i) \/ Leave(i)
  \/ Finish
  \/ Abandon

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------

TypeOK ==
  /\ value \subseteq Updates
  /\ running \in Updates \cup {None}
  /\ saw \in [Updates -> SUBSET Updates]
  /\ waiting \subseteq Updates /\ succeeded \subseteq Updates /\ dropped \subseteq Updates
  /\ waiting \cap (succeeded \cup dropped) = {}
  /\ succeeded \cap dropped = {}
  /\ running \notin waiting \cup succeeded \cup dropped

(* No update gets lost, and only the successful ones have an effect. *)
NoLostUpdate == value = succeeded

(* Nothing changes the value while an update runs. *)
Exclusive == running # None => saw[running] = value

SawFinished == \A i \in Updates : saw[i] \subseteq succeeded

(* Of two updates, one saw the other: they ran one after the other. *)
Serial ==
  \A i, j \in succeeded : i # j => (i \in saw[j] <=> j \notin saw[i])

Inv == TypeOK /\ NoLostUpdate /\ Exclusive /\ SawFinished /\ Serial

(* The value changes only by one update, which hadn't been applied before. *)
OneAtATime ==
  [][value' = value \/ \E i \in Updates \ value : value' = value \cup {i}]_vars
=============================================================================
