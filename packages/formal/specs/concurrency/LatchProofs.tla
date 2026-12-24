---------------------------- MODULE LatchProofs -----------------------------
(* Latch.tla for any number of fibers and calls. *)
EXTENDS Latch, TLAPS

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE DEF Inv, TypeOK, NobodyWaitsAtAnOpenLatch, NobodyLeftBehind, NobodyEarly
<1>1. ASSUME NEW f, Await(f) PROVE Inv'
  <2>1. Arrived' = Arrived \cup {f} /\ since'[f] = calls /\ \A g \in Arrived : since'[g] = since[g]
    BY <1>1 DEF Await, Arrived
  <2>2. since' \in [Arrived' -> Nat]
    BY <1>1, <2>1 DEF Await, Arrived
  <2> QED BY <1>1, <2>1, <2>2 DEF Await
<1>2. ASSUME NEW o \in BOOLEAN, LetGo(o) PROVE Inv'
  BY <1>2 DEF LetGo, Arrived
<1>3. CASE OpenUnsafe
  BY <1>3 DEF OpenUnsafe, Arrived
<1>4. CASE Close
  BY <1>4 DEF Close, Arrived
<1>5. CASE Wake
  BY <1>5 DEF Wake, Arrived
<1>6. ASSUME NEW f, Interrupt(f) PROVE Inv'
  BY <1>6 DEF Interrupt, Arrived
<1>7. CASE UNCHANGED vars
  BY <1>7 DEF vars, Arrived
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, NobodyWaitsAtAnOpenLatch, NobodyLeftBehind, NobodyEarly, Arrived
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Safety == Spec => PassesProperly
<1>1. Inv /\ [Next]_vars => [\A f \in passed' \ passed : isOpen' \/ since'[f] < calls']_vars
  <2> SUFFICES ASSUME Inv, Next, NEW f \in passed', f \notin passed PROVE isOpen' \/ since'[f] < calls'
    BY DEF vars
  <2> USE DEF Inv, TypeOK, NobodyLeftBehind, NobodyEarly
  <2>1. ASSUME NEW g, Await(g) PROVE isOpen'
    BY <2>1 DEF Await
  <2>2. ASSUME NEW o \in BOOLEAN, LetGo(o) PROVE FALSE
    BY <2>2 DEF LetGo
  <2>3. CASE OpenUnsafe
    BY <2>3 DEF OpenUnsafe
  <2>4. CASE Close
    BY <2>4 DEF Close
  <2>5. CASE Wake
    BY <2>5 DEF Wake
  <2>6. ASSUME NEW g, Interrupt(g) PROVE FALSE
    BY <2>6 DEF Interrupt
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1, Inductive, PTL DEF Spec, PassesProperly

THEOREM Liveness == FairSpec => Progress
<1> SUFFICES ASSUME NEW f \in Fibers PROVE FairSpec => (f \in waking ~> ~(f \in waking))
  BY DEF Progress
<1>1. f \in waking /\ <<Wake>>_vars => (~(f \in waking))'
  BY DEF Wake
<1>2. f \in waking => ENABLED <<Wake>>_vars
  BY ExpandENABLED DEF Wake, vars
<1> QED BY <1>1, <1>2, PTL DEF FairSpec
=============================================================================
