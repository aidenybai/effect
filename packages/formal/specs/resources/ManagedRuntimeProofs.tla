------------------------ MODULE ManagedRuntimeProofs ------------------------
EXTENDS ManagedRuntime, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE DEF Inv, TypeOK, RunsWithServices, NobodyWaitsForNothing, KeptUntilDisposed, LayerPhases, RunPhases
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Next
    <3>1. TypeOK' /\ KeptUntilDisposed'
      BY <2>1 DEF Next, BuildStep
    <3>2. ASSUME NEW r \in Runs, run'[r] = "running" PROVE layer' = "built"
      <4>1. RunStep(r) /\ BuildStep
        BY <2>1 DEF Next
      <4>2. CASE run[r] = "running"
        BY <3>2, <4>1, <4>2 DEF BuildStep
      <4>3. CASE run[r] # "running"
        BY <3>2, <4>1, <4>3 DEF RunStep
      <4> QED
        BY <4>2, <4>3
    <3>3. ASSUME NEW r \in Runs, run'[r] = "waiting" PROVE layer' = "building"
      BY <2>1, <3>3 DEF Next, RunStep
    <3> QED
      BY <3>1, <3>2, <3>3
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars
  <2> QED
    BY <2>1, <2>2
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](RunsWithServices /\ NobodyWaitsForNothing /\ KeptUntilDisposed)
<1>1. Inv => RunsWithServices /\ NobodyWaitsForNothing /\ KeptUntilDisposed
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Steps == Spec => BuiltOnce /\ NothingStartsAfterDisposal
<1>1. Inv /\ [Next]_vars =>
        [layer # "new" => layer' # "new" /\ (layer = "released" => layer' = "released")]_vars
  BY DEF Inv, TypeOK, LayerPhases, Next, BuildStep, vars
<1>2. Inv /\ [Next]_vars => [disposed => \A r \in Runs : run[r] # "running" => run'[r] # "running"]_vars
  BY DEF Inv, TypeOK, Next, RunStep, vars
<1> QED
  BY <1>1, <1>2, Inductive, PTL DEF Spec, BuiltOnce, NothingStartsAfterDisposal
=============================================================================
