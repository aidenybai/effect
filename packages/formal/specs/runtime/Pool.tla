-------------------------------- MODULE Pool ---------------------------------
(***************************************************************************)
(* Effect.forEach and Effect.all with concurrency.  The pool starts the    *)
(* items 0, 1, .. in order, and next is the first that hasn't started.     *)
(* limit is the concurrency, or 0 before the pool starts.  One step ends   *)
(* the items in ended and starts new ones in their place.  failed says     *)
(* that an item failed or that the pool was interrupted.                   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANT Count

ASSUME CountNat == Count \in Nat

VARIABLES limit, next, running, done, failed, returned

vars == <<limit, next, running, done, failed, returned>>

Items == 0..(Count - 1)

Init ==
  /\ limit = 0
  /\ next = 0
  /\ running = {}
  /\ done = {}
  /\ failed = FALSE
  /\ returned = FALSE

Step(to, ended, fails) ==
  /\ limit # 0
  /\ ~returned
  /\ to \in next..Count
  /\ failed => to = next
  /\ ended \in SUBSET (running \cup next..(to - 1))
  /\ next' = to
  /\ running' = (running \cup next..(to - 1)) \ ended
  /\ done' = done \cup ended
  /\ failed' = (failed \/ fails)
  /\ limit' = limit
  /\ Cardinality(running') <= limit
  /\ returned' = (running' = {})
  /\ failed' \/ to = Count \/ Cardinality(running') = limit

Start(concurrency) ==
  /\ limit = 0
  /\ limit' = concurrency
  /\ next' = IF Count < concurrency THEN Count ELSE concurrency
  /\ running' = 0..(next' - 1)
  /\ returned' = (running' = {})
  /\ UNCHANGED <<done, failed>>

Next ==
  \/ \E concurrency \in 1..(Count + 1) : Start(concurrency)
  \/ \E to \in 0..Count, ended \in SUBSET Items, fails \in BOOLEAN : Step(to, ended, fails)

End(i) == i \in running /\ \E to \in 0..Count : Step(to, {i}, FALSE)

Spec == Init /\ [][Next]_vars /\ \A i \in Items : WF_vars(End(i))

TypeOK ==
  /\ limit \in Nat
  /\ next \in 0..Count
  /\ running \in SUBSET Items
  /\ done \in SUBSET Items
  /\ failed \in BOOLEAN
  /\ returned \in BOOLEAN
  /\ limit = 0 => next = 0

(* Each item that started either runs or is done, and no item starts twice. *)
InOrder ==
  /\ running \cup done = 0..(next - 1)
  /\ running \cap done = {}

NeverTooMany == Cardinality(running) <= limit

(* The pool returns after its last fiber, and with every item done unless one failed. *)
Complete ==
  returned => /\ running = {}
              /\ failed \/ done = Items

Inv == TypeOK /\ InOrder /\ Complete

Finishes == limit # 0 ~> returned
=============================================================================
