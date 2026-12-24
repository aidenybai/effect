------------------------------ MODULE Bracket --------------------------------
(***************************************************************************)
(* Nested resources of one fiber: Effect.acquireUseRelease, and            *)
(* Effect.acquireRelease in a scope.  The fiber holds the resources        *)
(* 1..level.  It acquires the next one in an uninterruptible region, and   *)
(* releases the last one first.  acquired and released count what happened *)
(* to each resource.                                                       *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Depth

ASSUME DepthNat == Depth \in Nat

VARIABLES level, mode, pending, acquired, released

vars == <<level, mode, pending, acquired, released>>

Resources == 1..Depth

Init ==
  /\ level = 0
  /\ mode = "use"
  /\ pending = FALSE
  /\ acquired = [r \in Resources |-> 0]
  /\ released = [r \in Resources |-> 0]

Unwind(held) == IF held = 0 THEN "done" ELSE "release"

Acquire ==
  /\ mode = "use"
  /\ level < Depth
  /\ mode' = "acquire"
  /\ UNCHANGED <<level, pending, acquired, released>>

Acquired ==
  /\ mode = "acquire"
  /\ level' = level + 1
  /\ acquired' = [acquired EXCEPT ![level + 1] = @ + 1]
  /\ mode' = IF pending THEN "release" ELSE "use"
  /\ UNCHANGED <<pending, released>>

AcquireFails ==
  /\ mode = "acquire"
  /\ mode' = Unwind(level)
  /\ UNCHANGED <<level, pending, acquired, released>>

Leave ==
  /\ mode = "use"
  /\ mode' = Unwind(level)
  /\ UNCHANGED <<level, pending, acquired, released>>

Release ==
  /\ mode = "release"
  /\ level' = level - 1
  /\ released' = [released EXCEPT ![level] = @ + 1]
  /\ mode' \in (IF pending THEN {} ELSE {"use"}) \cup {Unwind(level - 1)}
  /\ UNCHANGED <<pending, acquired>>

Interrupt ==
  /\ mode # "done"
  /\ pending' = TRUE
  /\ mode' = IF mode = "use" THEN Unwind(level) ELSE mode
  /\ UNCHANGED <<level, acquired, released>>

Next == Acquire \/ Acquired \/ AcquireFails \/ Leave \/ Release \/ Interrupt

Spec == Init /\ [][Next]_vars /\ WF_vars(Acquired \/ AcquireFails) /\ WF_vars(Release)

TypeOK ==
  /\ level \in 0..Depth
  /\ mode \in {"use", "acquire", "release", "done"}
  /\ pending \in BOOLEAN
  /\ acquired \in [Resources -> Nat]
  /\ released \in [Resources -> Nat]
  /\ mode = "acquire" => level < Depth
  /\ mode = "release" => level > 0

(* What is held is what was acquired and not released yet. *)
Balanced ==
  \A r \in Resources : acquired[r] = released[r] + (IF r <= level THEN 1 ELSE 0)

NothingHeld == mode = "done" => level = 0

(* An interrupt never leaves a fiber in the use of a resource. *)
Prompt == pending => mode # "use"

Inv == TypeOK /\ Balanced /\ NothingHeld /\ Prompt

(* The fiber ends with each acquired resource released exactly once per acquisition. *)
NothingLeaks == mode = "done" => acquired = released

Interrupts == pending ~> mode = "done"

(* Bounds the model, not the proofs. *)
Bounded == \A r \in Resources : acquired[r] <= 2
=============================================================================
