------------------------------ MODULE TestClock ------------------------------
(***************************************************************************)
(* TestClock.  An adjust moves the time from one due sleeper to the next,  *)
(* lets each of them run, and returns at its target.  A sleeper that wakes *)
(* can start another sleep before the time moves on.                       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Sleepers, Durations

ASSUME DurationsArePositive == Durations \subseteq Nat \ {0}
Idle == -1

VARIABLES state, at, now, target

vars == <<state, at, now, target>>

Init ==
  /\ state = [s \in Sleepers |-> "new"]
  /\ at = [s \in Sleepers |-> 0]
  /\ now = 0
  /\ target = Idle

Asleep(s) == state[s] = "asleep"

Sleep(s, duration) ==
  /\ state[s] = "new"
  /\ state' = [state EXCEPT ![s] = "asleep"]
  /\ at' = [at EXCEPT ![s] = now + duration]
  /\ UNCHANGED <<now, target>>

Interrupt(s) ==
  /\ Asleep(s)
  /\ state' = [state EXCEPT ![s] = "gone"]
  /\ UNCHANGED <<at, now, target>>

Adjust(duration) ==
  /\ target = Idle
  /\ target' = now + duration
  /\ UNCHANGED <<state, at, now>>

Awaken(s, time) ==
  \/ state' = [state EXCEPT ![s] = "awake"] /\ UNCHANGED at
  \/ \E u \in Sleepers, duration \in Durations :
       /\ state[u] = "new"
       /\ state' = [state EXCEPT ![s] = "awake", ![u] = "asleep"]
       /\ at' = [at EXCEPT ![u] = time + duration]

(* The time moves to the earliest sleeper, once those before it have run.  *)
(* The sleeper runs at once, or a few hops later.                          *)
Advance ==
  /\ target # Idle
  /\ \E s \in Sleepers :
       /\ Asleep(s) /\ at[s] <= target
       /\ \A u \in Sleepers : Asleep(u) => at[u] > now /\ at[s] <= at[u]
       /\ now' = at[s]
       /\ UNCHANGED <<state, at>> \/ Awaken(s, at[s])
  /\ UNCHANGED target

Wake(s) ==
  /\ Asleep(s) /\ at[s] = now
  /\ Awaken(s, now)
  /\ UNCHANGED <<now, target>>

Return ==
  /\ target # Idle
  /\ \A s \in Sleepers : Asleep(s) => at[s] > target
  /\ now' = target
  /\ target' = Idle
  /\ UNCHANGED <<state, at>>

Next ==
  \/ \E s \in Sleepers : Interrupt(s) \/ Wake(s) \/ \E duration \in Durations : Sleep(s, duration)
  \/ \E duration \in Durations : Adjust(duration)
  \/ Advance
  \/ Return

Spec ==
  /\ Init /\ [][Next]_vars
  /\ WF_vars(Advance) /\ WF_vars(Return) /\ \A s \in Sleepers : WF_vars(Wake(s))

TypeOK ==
  /\ state \in [Sleepers -> {"new", "asleep", "awake", "gone"}]
  /\ at \in [Sleepers -> Nat]
  /\ now \in Nat
  /\ target \in Nat \cup {Idle}

NeverEarly == \A s \in Sleepers : state[s] = "awake" => at[s] <= now

(* The time never passes a sleeper that didn't run. *)
NeverLate == \A s \in Sleepers : Asleep(s) => at[s] >= now /\ (target = Idle => at[s] > now)

BeforeTarget == target # Idle => now <= target

Inv == TypeOK /\ NeverEarly /\ NeverLate /\ BeforeTarget

(* Sleepers wake by time. *)
InOrder ==
  [][\A s, u \in Sleepers : Asleep(s) /\ state'[s] = "awake" /\ Asleep(u) => at[s] <= at[u]]_vars

TimeGrows == [][now' >= now]_vars

Bounded == now <= 6

AdjustReturns == target # Idle ~> target = Idle
=============================================================================
