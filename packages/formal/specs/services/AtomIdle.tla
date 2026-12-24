------------------------------ MODULE AtomIdle -------------------------------
(* How AtomRegistry forgets the atoms that nobody uses. Each has a time to   *)
(* live. Timers are shared: the time of removal is rounded up to a multiple  *)
(* of Resolution, and all atoms with the same time go together.              *)
EXTENDS Integers

CONSTANTS
  Atom,
  Ttl,
  Resolution,
  Steps        \* how far the clock can move at once

ASSUME Types ==
  /\ Ttl \in [Atom -> Nat]
  /\ Resolution \in Nat \ {0}
  /\ Steps \subseteq Nat \ {0}

VARIABLES
  now,
  state,
  since,  \* when an atom was last used
  due     \* when it is removed

vars == <<now, state, since, due>>

(* setNodeTimeout *)
RoundDown(n) == n - (n % Resolution)
RoundUp(n) == RoundDown(n + Resolution - 1)
Bucket(ttl, time) ==
  RoundDown(time + RoundUp(ttl)) + Resolution

Init ==
  /\ now \in Nat
  /\ state = [a \in Atom |-> "absent"]
  /\ since = [a \in Atom |-> 0]
  /\ due = [a \in Atom |-> 0]

(* A read or a subscriber keeps an atom, and creates it if it's gone. *)
Use(a) ==
  /\ state[a] # "used"
  /\ state' = [state EXCEPT ![a] = "used"]
  /\ UNCHANGED <<now, since, due>>

Release(a) ==
  /\ state[a] = "used"
  /\ state' = [state EXCEPT ![a] = "idle"]
  /\ since' = [since EXCEPT ![a] = now]
  /\ due' = [due EXCEPT ![a] = Bucket(Ttl[a], now)]
  /\ UNCHANGED now

(* No timer is late. *)
InTime(time) == \A a \in Atom: state[a] = "idle" => time <= due[a]

Pass == \E step \in Steps:
  /\ InTime(now + step)
  /\ now' = now + step
  /\ UNCHANGED <<state, since, due>>

Sweep(a) ==
  /\ state[a] = "idle"
  /\ InTime(due[a])
  /\ now' = due[a]
  /\ state' = [b \in Atom |-> IF state[b] = "idle" /\ due[b] = due[a] THEN "absent" ELSE state[b]]
  /\ UNCHANGED <<since, due>>

Next == Pass \/ \E a \in Atom: Use(a) \/ Release(a) \/ Sweep(a)

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
TypeOK ==
  /\ now \in Nat
  /\ state \in [Atom -> {"absent", "used", "idle"}]
  /\ since \in [Atom -> Nat]
  /\ due \in [Atom -> Nat]

Rounded ==
  \A a \in Atom: state[a] = "idle" =>
    /\ now <= due[a]
    /\ since[a] + Ttl[a] < due[a]
    /\ due[a] <= since[a] + Ttl[a] + 2 * Resolution

Inv == TypeOK /\ Rounded

(* An atom lives for its whole time after the last use, and not much longer. *)
KeptLongEnough ==
  [][\A a \in Atom: state[a] = "idle" /\ state'[a] = "absent" =>
       /\ now' > since[a] + Ttl[a]
       /\ now' <= since[a] + Ttl[a] + 2 * Resolution]_vars
=============================================================================
