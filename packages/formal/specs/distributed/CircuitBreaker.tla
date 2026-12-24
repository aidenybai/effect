---------------------------- MODULE CircuitBreaker ----------------------------
(***************************************************************************)
(* effect/persistence/CircuitBreaker with a policy of consecutive          *)
(* failures. A call is "counted" when it was admitted by the closed        *)
(* circuit, "probe" when it was the trial call of the half-open one, and   *)
(* "stale" when the circuit changed since. The source tells them apart by  *)
(* the generation of the admission.                                        *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Calls, Failures, OpenFor

ASSUME Bounds == Failures \in Nat /\ Failures >= 1 /\ OpenFor \in Nat /\ OpenFor >= 1

VARIABLES mode, left, streak, calls

vars == <<mode, left, streak, calls>>

InFlight == {"counted", "probe", "stale"}

Init ==
  /\ mode = "Closed"
  /\ left = 0
  /\ streak = 0
  /\ calls = [c \in Calls |-> "idle"]

Tick ==
  /\ left > 0
  /\ left' = left - 1
  /\ UNCHANGED <<mode, streak, calls>>

Admit(c) ==
  /\ calls[c] = "idle"
  /\ \/ /\ mode = "Closed"
        /\ calls' = [calls EXCEPT ![c] = "counted"]
        /\ UNCHANGED <<mode, left, streak>>
     \/ /\ mode = "Open" /\ left = 0
        /\ mode' = "HalfOpen"
        /\ calls' = [calls EXCEPT ![c] = "probe"]
        /\ UNCHANGED <<left, streak>>
     \/ /\ mode = "HalfOpen" /\ \A d \in Calls : calls[d] # "probe"
        /\ calls' = [calls EXCEPT ![c] = "probe"]
        /\ UNCHANGED <<mode, left, streak>>

(* The calls in flight can no longer change the circuit. *)
Outdate(c) ==
  calls' = [d \in Calls |-> IF d = c \/ calls[d] = "idle" THEN "idle" ELSE "stale"]

Open(c) ==
  /\ mode' = "Open"
  /\ left' = OpenFor
  /\ streak' = 0
  /\ Outdate(c)

End(c) == calls' = [calls EXCEPT ![c] = "idle"]

Success(c) ==
  \/ calls[c] = "stale" /\ End(c) /\ UNCHANGED <<mode, left, streak>>
  \/ calls[c] = "counted" /\ End(c) /\ streak' = 0 /\ UNCHANGED <<mode, left>>
  \/ calls[c] = "probe" /\ mode' = "Closed" /\ Outdate(c) /\ streak' = 0 /\ UNCHANGED left

Failure(c) ==
  \/ calls[c] = "stale" /\ End(c) /\ UNCHANGED <<mode, left, streak>>
  \/ /\ calls[c] = "counted" /\ streak + 1 < Failures
     /\ End(c) /\ streak' = streak + 1 /\ UNCHANGED <<mode, left>>
  \/ calls[c] = "counted" /\ streak + 1 >= Failures /\ Open(c)
  \/ calls[c] = "probe" /\ Open(c)

Interrupt(c) == calls[c] \in InFlight /\ End(c) /\ UNCHANGED <<mode, left, streak>>

Next == Tick \/ \E c \in Calls : Admit(c) \/ Success(c) \/ Failure(c) \/ Interrupt(c)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ mode \in {"Closed", "Open", "HalfOpen"}
  /\ left \in 0..OpenFor
  /\ streak \in 0..(Failures - 1)
  /\ calls \in [Calls -> InFlight \cup {"idle"}]

(* The half-open circuit runs one trial call at a time. *)
OneProbe == \A c, d \in Calls : calls[c] = "probe" /\ calls[d] = "probe" => c = d

(* Only the current state of the circuit has calls that count. *)
CurrentCalls ==
  \A c \in Calls :
    /\ calls[c] = "probe" => mode = "HalfOpen"
    /\ calls[c] = "counted" => mode = "Closed"

OnlyOpenWaits == mode # "Open" => left = 0

Inv == TypeOK /\ OneProbe /\ CurrentCalls /\ OnlyOpenWaits

(* No call starts while the circuit is open. *)
OpenRejects ==
  [][mode = "Open" /\ left > 0 =>
       \A c \in Calls : calls[c] = "idle" => calls'[c] = "idle"]_vars

(* The circuit closes only after a trial call. *)
ClosesByProbe ==
  [][mode # "Closed" /\ mode' = "Closed" => \E c \in Calls : calls[c] = "probe"]_vars
===============================================================================
