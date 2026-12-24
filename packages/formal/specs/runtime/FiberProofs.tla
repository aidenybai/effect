----------------------------- MODULE FiberProofs -----------------------------
EXTENDS Fiber, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE DEF Inv, TypeOK, Notified, Prompt, Honest, Exits
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW o \in Observers, Observe(o) PROVE Inv'
    BY <2>1 DEF Observe
  <2>2. ASSUME NEW o \in Observers, Forget(o) PROVE Inv'
    BY <2>2 DEF Forget
  <2>3. CASE Interrupt
    BY <2>3 DEF Interrupt, End
  <2>4. CASE Mask
    BY <2>4 DEF Mask
  <2>5. CASE Unmask
    BY <2>5 DEF Unmask, End
  <2>6. CASE Finish
    BY <2>6 DEF Finish, End
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Once == Spec => EndsOnce /\ CalledOnce
<1>1. Inv /\ [Next]_vars => [exit # "none" => exit' = exit]_vars
  BY DEF Next, Observe, Forget, Interrupt, Mask, Unmask, Finish, End, vars
<1>2. Inv /\ [Next]_vars
      => [\A o \in Observers : observers[o] \in {"called", "removed"} => observers'[o] = observers[o]]_vars
  BY DEF Inv, TypeOK, Next, Observe, Forget, Interrupt, Mask, Unmask, Finish, End, vars
<1> QED BY <1>1, <1>2, Inductive, PTL DEF Spec, EndsOnce, CalledOnce

THEOREM InterruptsEnd == Spec => Interrupts
<1> DEFINE P == Inv /\ pending /\ exit = "none"
           Q == exit = "interrupted"
<1> USE DEF Inv, TypeOK, Notified, Prompt, Honest, Exits
<1>1. P /\ [Next]_vars => P' \/ Q'
  BY DEF Next, Observe, Forget, Interrupt, Mask, Unmask, Finish, End, vars
<1>2. P /\ <<Next /\ Unmask>>_vars => Q'
  BY DEF Unmask, End
<1>3. P => ENABLED <<Unmask>>_vars
  BY ExpandENABLED DEF Unmask, End, vars
<1>4. Inv /\ pending => P \/ Q
  OBVIOUS
<1> QED BY <1>1, <1>2, <1>3, <1>4, Inductive, PTL DEF Spec, Interrupts
=============================================================================
