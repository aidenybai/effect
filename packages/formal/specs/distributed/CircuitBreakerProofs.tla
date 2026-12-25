------------------------- MODULE CircuitBreakerProofs -------------------------
EXTENDS CircuitBreaker, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE Bounds DEF InFlight, OneProbe, CurrentCalls, OnlyOpenWaits
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. CASE Tick
    BY <2>1 DEF Tick
  <2>2. ASSUME NEW c \in Calls, Admit(c) PROVE Inv'
    BY <2>2 DEF Admit
  <2>3. ASSUME NEW c \in Calls, Success(c) PROVE Inv'
    BY <2>3 DEF Success, End, Outdate
  <2>4. ASSUME NEW c \in Calls, Failure(c) PROVE Inv'
    BY <2>4 DEF Failure, End, Open, Outdate
  <2>5. ASSUME NEW c \in Calls, Interrupt(c) PROVE Inv'
    BY <2>5 DEF Interrupt, End
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](OneProbe /\ CurrentCalls)
<1>1. Inv => OneProbe /\ CurrentCalls
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Steps == Spec => OpenRejects /\ ClosesByProbe
<1> USE Bounds DEF InFlight, Inv, TypeOK, vars, Next, Tick, Admit, Success, Failure, Interrupt, End, Open, Outdate,
      CurrentCalls
<1>1. Inv /\ [Next]_vars =>
        [mode = "Open" /\ left > 0 => \A c \in Calls : calls[c] = "idle" => calls'[c] = "idle"]_vars
  OBVIOUS
<1>2. Inv /\ [Next]_vars =>
        [mode # "Closed" /\ mode' = "Closed" => \E c \in Calls : calls[c] = "probe"]_vars
  OBVIOUS
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec, OpenRejects, ClosesByProbe
===============================================================================
