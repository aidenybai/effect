----------------------------- MODULE AtomRefList -----------------------------
(* The listeners of an AtomRef are a doubly linked list. Listener n is the   *)
(* n-th one ever, and 0 stands for null. A new listener goes to the front.   *)
EXTENDS Integers

CONSTANT Value

VARIABLES
  count,
  head,
  next,
  prev,
  active,  \* who subscribed and didn't unsubscribe
  value,
  known    \* what each listener was told last, or saw when it subscribed

vars == <<count, head, next, prev, active, value, known>>

Init ==
  /\ count = 0
  /\ head = 0
  /\ next = [l \in 1..0 |-> 0]
  /\ prev = [l \in 1..0 |-> 0]
  /\ active = {}
  /\ value \in Value
  /\ known = [l \in 1..0 |-> value]

Subscribe ==
  LET new == count + 1 IN
  /\ count' = new
  /\ next' = [l \in 1..new |-> IF l = new THEN head ELSE next[l]]
  /\ prev' = [l \in 1..new |-> IF l = new THEN 0 ELSE IF l = head THEN new ELSE prev[l]]
  /\ head' = new
  /\ active' = active \cup {new}
  /\ known' = [l \in 1..new |-> IF l = new THEN value ELSE known[l]]
  /\ UNCHANGED value

(* Only the first call. The links of a listener that is gone are out of date, *)
(* see repros/bugs/services-atom-ref-unsubscribe.ts.                          *)
Unsubscribe(l) ==
  /\ l \in active
  /\ head' = IF head = l THEN next[l] ELSE head
  /\ next' = [k \in 1..count |-> IF k = prev[l] THEN next[l] ELSE next[k]]
  /\ prev' = [k \in 1..count |-> IF k = next[l] THEN prev[l] ELSE prev[k]]
  /\ active' = active \ {l}
  /\ UNCHANGED <<count, value, known>>

(* The listeners that a walk from the head along the links meets. *)
IsClosed(S) == head \in S /\ \A l \in S \ {0}: next[l] \in S
Walk == {l \in 1..count: \A S \in SUBSET (0..count): IsClosed(S) => l \in S}

Set(v) ==
  /\ v # value
  /\ value' = v
  /\ known' = [l \in 1..count |-> IF l \in Walk THEN v ELSE known[l]]
  /\ UNCHANGED <<count, head, next, prev, active>>

Next ==
  \/ Subscribe
  \/ \E l \in 1..count: Unsubscribe(l)
  \/ \E v \in Value: Set(v)

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
TypeOK ==
  /\ count \in Nat
  /\ head \in 0..count
  /\ next \in [1..count -> 0..count]
  /\ prev \in [1..count -> 0..count]
  /\ active \in SUBSET (1..count)
  /\ value \in Value
  /\ known \in [1..count -> Value]

(* n is the next active listener below l. *)
IsNext(l, n) ==
  /\ n \in active \cup {0}
  /\ n < l
  /\ \A k \in active: k < l => k <= n

IsPrev(l, p) ==
  /\ p \in active \cup {0}
  /\ p # 0 => l < p
  /\ \A k \in active: l < k => p # 0 /\ p <= k

Linked ==
  /\ IsNext(count + 1, head)
  /\ \A l \in active: IsNext(l, next[l]) /\ IsPrev(l, prev[l])

(* Every subscriber knows the current value. *)
UpToDate == \A l \in active: known[l] = value

Inv == TypeOK /\ Linked /\ UpToDate

WalkIsActive == Walk = active

(* For the model checker *)
Bound == count <= 4

(* A listener that unsubscribed hears nothing anymore. *)
Silent == [][\A l \in 1..count: l \notin active => known'[l] = known[l] /\ l \notin active']_vars
=============================================================================
