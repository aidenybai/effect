---------------------------- MODULE PoolProofs ----------------------------
EXTENDS Pool, FiniteSetTheorems, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE DEF Phases, TypeOK, NoUseAfterRelease, Exclusive, OneItemEach, BoundedSize, Active
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>2. Cardinality({}) = 0
    BY FS_EmptySet
  <2> QED
    BY <2>2, Sizes DEF Init, Inv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Next
    BY <2>1 DEF Inv, Next, Lifetime, Lending, OneEach
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF Inv, vars
  <2> QED
    BY <2>1, <2>2
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](NoUseAfterRelease /\ Exclusive /\ OneItemEach /\ BoundedSize)
<1>1. Inv => NoUseAfterRelease /\ Exclusive /\ OneItemEach /\ BoundedSize
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Released == Spec => ReleasedOnce
<1>1. [Next]_vars => [\A i \in Items : phase[i] = "released" => phase'[i] = "released"]_vars
  BY DEF Next, Lifetime, vars
<1> QED
  BY <1>1, PTL DEF Spec, ReleasedOnce

THEOREM NoLateLoans == Spec => NoLoanFromClosedPool /\ NoLoanOfBrokenItem
<1>1. [Next]_vars => [closed => \A i \in Items : users'[i] \subseteq users[i]]_vars
  BY DEF Next, Lending, vars
<1>2. Inv /\ [Next]_vars => [\A i \in broken : users'[i] \subseteq users[i]]_vars
  BY DEF Next, Lending, vars, Inv, TypeOK
<1> QED
  BY <1>1, <1>2, Inductive, PTL DEF Spec, NoLoanFromClosedPool, NoLoanOfBrokenItem
=============================================================================
