--------------------------- MODULE FiberCollection ---------------------------
(***************************************************************************)
(* FiberMap, FiberSet and FiberHandle.  Each fiber goes to its key, where  *)
(* it replaces and interrupts the fiber before it.  A FiberSet has a key   *)
(* for every fiber, and a FiberHandle has one key.  failure is the fiber   *)
(* whose failure join returns, or Nobody.                                  *)
(***************************************************************************)
CONSTANTS Fibers, Keys, Nobody

ASSUME NobodyNotFiber == Nobody \notin Fibers

VARIABLES key, fiber, held, status, failure

vars == <<key, fiber, held, status, failure>>

Init ==
  /\ key \in [Fibers -> Keys]
  /\ fiber = [f \in Fibers |-> "new"]
  /\ held = [k \in Keys |-> Nobody]
  /\ status = "open"
  /\ failure = Nobody

Live(f) == fiber[f] \in {"running", "asked"}

Run(f) ==
  /\ status = "open"
  /\ fiber[f] = "new"
  /\ fiber' = [g \in Fibers |->
                IF g = f THEN "running" ELSE IF g = held[key[f]] THEN "asked" ELSE fiber[g]]
  /\ held' = [held EXCEPT ![key[f]] = f]
  /\ UNCHANGED <<key, status, failure>>

(* FiberMap.remove, and the clear of all three. *)
Remove(keys) ==
  /\ status = "open"
  /\ fiber' = [g \in Fibers |-> IF \E k \in keys : held[k] = g THEN "asked" ELSE fiber[g]]
  /\ UNCHANGED <<key, held, status, failure>>

(* The collection lets go of a fiber once it ended.  The last one ends a close. *)
End(f) ==
  /\ Live(f)
  /\ \E ending \in {"succeeded", "failed", "interrupted"} :
       /\ (ending = "interrupted") <=> (fiber[f] = "asked")
       /\ fiber' = [fiber EXCEPT ![f] = ending]
       /\ failure' = IF ending = "failed" /\ failure = Nobody THEN f ELSE failure
  /\ held' = [k \in Keys |-> IF held[k] = f THEN Nobody ELSE held[k]]
  /\ status' = IF status = "closing" /\ \A g \in Fibers \ {f} : ~Live(g) THEN "closed" ELSE status
  /\ UNCHANGED key

Close ==
  /\ status = "open"
  /\ fiber' = [f \in Fibers |-> IF fiber[f] = "running" THEN "asked" ELSE fiber[f]]
  /\ held' = [k \in Keys |-> Nobody]
  /\ status' = IF \E f \in Fibers : Live(f) THEN "closing" ELSE "closed"
  /\ UNCHANGED <<key, failure>>

Next ==
  \/ \E f \in Fibers : Run(f) \/ End(f)
  \/ \E keys \in SUBSET Keys : Remove(keys)
  \/ Close

Spec == Init /\ [][Next]_vars /\ \A f \in Fibers : WF_vars(End(f))

TypeOK ==
  /\ key \in [Fibers -> Keys]
  /\ fiber \in [Fibers -> {"new", "running", "asked", "succeeded", "failed", "interrupted"}]
  /\ held \in [Keys -> Fibers \cup {Nobody}]
  /\ status \in {"open", "closing", "closed"}
  /\ failure \in Fibers \cup {Nobody}

(* No fiber runs once the close has returned. *)
ClosedIsEmpty == status = "closed" => \A f \in Fibers : ~Live(f)

(* Every fiber that nobody interrupted is the one under its key. *)
RunningIsHeld == \A f \in Fibers : fiber[f] = "running" => status = "open" /\ held[key[f]] = f

OnePerKey ==
  \A f, g \in Fibers : fiber[f] = "running" /\ fiber[g] = "running" /\ key[f] = key[g] => f = g

HeldIsLive == \A k \in Keys : held[k] # Nobody => Live(held[k]) /\ key[held[k]] = k

FailureFailed ==
  /\ failure # Nobody => fiber[failure] = "failed"
  /\ failure = Nobody => \A f \in Fibers : fiber[f] # "failed"

Inv == TypeOK /\ ClosedIsEmpty /\ RunningIsHeld /\ OnePerKey /\ HeldIsLive /\ FailureFailed

FirstFailureWins == [][failure # Nobody => failure' = failure]_vars

NothingStartsAfterClose == [][status # "open" => \A f \in Fibers : fiber'[f] = "new" <=> fiber[f] = "new"]_vars

Closes == status = "closing" ~> status = "closed"
=============================================================================
