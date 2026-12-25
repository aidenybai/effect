------------------------ MODULE PromptTruncationProofs ------------------------
EXTENDS PromptTruncation, NaturalsInduction, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE Types DEF Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Next, Take, Stop, vars
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM KeepsLongest == Spec => []Longest
<1>1. Inv => Longest
  <2> SUFFICES ASSUME Inv, isDone, NEW k \in 1..Count PROVE Cost[k] <= Limit <=> k <= kept
    BY DEF Longest
  <2> USE Types DEF Inv
  <2>1. CASE k <= kept
    <3>1. Cost[k] <= Cost[kept] /\ Cost[kept] <= Limit
      BY <2>1
    <3> QED BY <2>1, <3>1
  <2>2. CASE k > kept
    <3>1. Cost[kept + 1] <= Cost[k] /\ Cost[kept + 1] > Limit
      BY <2>2
    <3> QED BY <2>2, <3>1
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, Safety, PTL

AtMost(n) == Inv /\ Count - kept <= n

(* Every step keeps a message or is the last one. *)
THEOREM Termination == Spec => Finishes
<1> DEFINE P(n) == Spec => (AtMost(n) ~> isDone)
<1>0. Inv => isDone \/ ENABLED <<Next>>_vars
  BY Types, ExpandENABLED DEF Inv, Next, Take, Stop, vars
<1>1. P(0)
  <2>1. AtMost(0) /\ [Next]_vars => AtMost(0)' \/ isDone'
    BY Types DEF AtMost, Inv, Next, Take, Stop, vars
  <2>2. AtMost(0) /\ <<Next>>_vars => isDone'
    BY Types DEF AtMost, Inv, Next, Take, Stop, vars
  <2>3. AtMost(0) => isDone \/ ENABLED <<Next>>_vars
    BY <1>0 DEF AtMost
  <2> QED BY <2>1, <2>2, <2>3, PTL DEF Spec
<1>2. ASSUME NEW n, n \in Nat PROVE P(n) => P(n + 1)
  <2>1. AtMost(n + 1) /\ [Next]_vars => AtMost(n + 1)' \/ isDone'
    BY <1>2, Types DEF AtMost, Inv, Next, Take, Stop, vars
  <2>2. AtMost(n + 1) /\ <<Next>>_vars => AtMost(n)' \/ isDone'
    BY <1>2, Types DEF AtMost, Inv, Next, Take, Stop, vars
  <2>3. AtMost(n + 1) => isDone \/ ENABLED <<Next>>_vars
    BY <1>0 DEF AtMost
  <2>4. Spec => (AtMost(n + 1) ~> AtMost(n) \/ isDone)
    BY <2>1, <2>2, <2>3, PTL DEF Spec
  <2> QED BY <2>4, PTL
<1>3. \A n \in Nat : P(n)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, NatInduction, Isa
<1>4. Inv => AtMost(Count)
  BY Types DEF AtMost, Inv
<1>5. P(Count)
  <2> HIDE DEF P
  <2> QED BY <1>3, Types
<1>6. Init => Inv
  BY Types DEF Init, Inv
<1> QED BY <1>4, <1>5, <1>6, PTL DEF Spec, Finishes
=============================================================================
