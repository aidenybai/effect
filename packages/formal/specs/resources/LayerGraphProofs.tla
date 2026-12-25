-------------------------- MODULE LayerGraphProofs --------------------------
EXTENDS LayerGraph, NaturalsInduction, TLAPS

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, DependenciesAreOpen, KeptWhileRunning, Phases
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF vars, Inv, TypeOK, DependenciesAreOpen, KeptWhileRunning
  <2>2. CASE Next
    <3>1. TypeOK' /\ KeptWhileRunning'
      BY <2>2 DEF Next, Lifetime, Inv, TypeOK, KeptWhileRunning
    <3>2. ASSUME NEW l \in Layers, NEW d \in Needs[l], phase'[l] = "open" PROVE phase'[d] = "open"
      <4>1. d \in Layers
        BY GraphType
      <4>2. Lifetime(l) /\ Lifetime(d)
        BY <2>2, <4>1 DEF Next
      <4>3. CASE phase[l] = "new"
        BY <3>2, <4>2, <4>3 DEF Lifetime
      <4>4. CASE phase[l] = "open"
        <5>1. phase[d] = "open"
          BY <4>4 DEF Inv, DependenciesAreOpen
        <5>2. ~IsUnused(d)
          BY <3>2 DEF IsUnused
        <5>3. phase'[d] \in Phases
          BY <3>1, <4>1 DEF TypeOK
        <5> QED
          BY <4>2, <5>1, <5>2, <5>3 DEF Lifetime, Phases
      <4>5. CASE phase[l] = "released"
        BY <3>2, <4>2, <4>5 DEF Lifetime
      <4> QED
        BY <4>3, <4>4, <4>5 DEF Inv, TypeOK, Phases
    <3> QED
      BY <3>1, <3>2 DEF Inv, DependenciesAreOpen
  <2> QED
    BY <2>1, <2>2
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](DependenciesAreOpen /\ KeptWhileRunning)
<1>1. Inv => DependenciesAreOpen /\ KeptWhileRunning
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Once == Spec => ReleasedOnce
<1>1. [Next]_vars => [\A l \in Layers : phase[l] = "released" => phase'[l] = "released"]_vars
  BY DEF Next, Lifetime, vars
<1> QED
  BY <1>1, PTL DEF Spec, ReleasedOnce

(* By induction on the number of layers made after an open one. *)
THEOREM NeverBlocks == CanAlwaysRelease
<1> DEFINE P(n) == \A l \in Layers : N - l = n /\ phase[l] = "open" => \E k \in Layers : IsLast(k)
<1>1. ASSUME NEW n \in Nat, \A m \in 0..(n - 1) : P(m) PROVE P(n)
  <2> SUFFICES ASSUME NEW l \in Layers, N - l = n, phase[l] = "open" PROVE \E k \in Layers : IsLast(k)
    OBVIOUS
  <2>1. CASE IsLast(l)
    BY <2>1
  <2>2. CASE ~IsLast(l)
    <3>1. PICK k \in Layers : l \in Needs[k] /\ phase[k] = "open"
      BY <2>2 DEF IsLast
    <3>2. l < k /\ N - k \in 0..(n - 1)
      BY <3>1, GraphType DEF Layers
    <3> QED
      BY <1>1, <3>1, <3>2
  <2> QED
    BY <2>1, <2>2
<1> HIDE DEF P
<1>2. \A n \in Nat : P(n)
  BY <1>1, GeneralNatInduction, Isa
<1>3. \A l \in Layers : N - l \in Nat
  BY GraphType DEF Layers
<1> QED
  BY <1>2, <1>3 DEF P, CanAlwaysRelease
=============================================================================
