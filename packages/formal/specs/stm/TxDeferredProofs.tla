--------------------------- MODULE TxDeferredProofs ---------------------------
EXTENDS TxDeferred, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE UnsetIsNoValue DEF Inv, TypeOK, Agreement
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Next, vars, Complete, Await, Return, Interrupt
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Once == Spec => SetOnce
<1>1. [Next]_vars => [value # Unset => value' = value]_vars
  BY DEF Next, vars, Complete, Await, Return, Interrupt
<1> QED BY <1>1, PTL DEF Spec, SetOnce

THEOREM Progress == FairSpec => WakesUp
<1> SUFFICES ASSUME NEW f, f \in Fibers PROVE FairSpec => (Ready(f) ~> ~Ready(f))
  BY DEF WakesUp
<1>1. Ready(f) /\ [Next]_vars => Ready(f)' \/ ~Ready(f)'
  OBVIOUS
<1>2. Inv /\ Ready(f) /\ <<Return(f)>>_vars => ~Ready(f)'
  BY DEF Ready, Return, Inv, TypeOK
<1>3. Inv /\ Ready(f) => ENABLED <<Return(f)>>_vars
  BY ExpandENABLED DEF Ready, Return, Inv, TypeOK, vars
<1>4. FairSpec => WF_vars(Return(f))
  BY DEF FairSpec
<1>5. FairSpec => Spec
  BY DEF FairSpec
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, Inductive, PTL DEF Spec
=============================================================================
