------------------------ MODULE SecuritySchemesProofs ------------------------
EXTENDS SecuritySchemes, NaturalsInduction, TLAPS

LEMMA Inductive == Init /\ [][Next]_vars => []Inv
<1> USE Schemes DEF Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Next, Accept, Deny, vars
<1> QED BY <1>1, <1>2, PTL

THEOREM Safety == Spec => []Inv /\ []Guarded /\ []Served
<1>1. Inv => Guarded /\ Served
  BY Schemes DEF Inv, Guarded, Served
<1> QED BY <1>1, Inductive, PTL DEF Spec

(* An open request with n schemes left to try. *)
Left(n) == answer = "none" /\ Count - next = n

(* An open request with n + 1 schemes left to try. *)
More(n) == n \in Nat /\ Left(n + 1)

LEMMA Enabled == Inv /\ answer = "none" => ENABLED <<Next>>_vars
<1> SUFFICES ASSUME Inv, answer = "none" PROVE ENABLED <<Next>>_vars
  OBVIOUS
<1>1. next \in Int /\ next + 1 # next /\ next <= Count
  BY DEF Inv
<1>2. runs \in Nat /\ runs + 1 # runs
  BY DEF Inv
<1> QED BY <1>1, <1>2, ExpandENABLED DEF Next, Accept, Deny, vars

LEMMA Last == Spec => (Left(0) ~> answer # "none")
<1>1. Inv /\ Left(0) /\ <<Next>>_vars => (answer # "none")'
  BY Schemes DEF Inv, Left, Next, Accept, Deny
<1>2. Inv /\ Left(0) => ENABLED <<Next>>_vars
  BY Enabled DEF Left
<1>3. Left(0) /\ [Next]_vars => Left(0)' \/ <<Next>>_vars
  BY DEF Left, vars
<1>4. Spec => []Inv
  BY Inductive DEF Spec
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec

LEMMA Step == ASSUME NEW n PROVE Spec => (More(n) ~> Left(n) \/ answer # "none")
<1>1. Inv /\ More(n) /\ <<Next>>_vars => Left(n)' \/ (answer # "none")'
  BY Schemes DEF Inv, More, Left, Next, Accept, Deny
<1>2. Inv /\ More(n) => ENABLED <<Next>>_vars
  BY Enabled DEF More, Left
<1>3. More(n) /\ [Next]_vars => More(n)' \/ <<Next>>_vars
  BY DEF More, Left, vars
<1>4. Spec => []Inv
  BY Inductive DEF Spec
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec

LEMMA Tries == \A n \in Nat: Spec => (Left(n) ~> answer # "none")
<1> DEFINE Q(n) == Spec => (Left(n) ~> answer # "none")
<1>1. Q(0)
  BY Last
<1>2. ASSUME NEW n, n \in Nat PROVE Q(n) => Q(n + 1)
  <2>1. Left(n + 1) => More(n)
    BY <1>2 DEF More
  <2>2. Spec => (More(n) ~> Left(n) \/ answer # "none")
    BY Step
  <2> QED BY <2>1, <2>2, PTL
<1> HIDE DEF Q
<1>3. \A n \in Nat: Q(n)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF Q

THEOREM Liveness == Spec => Answers
<1>1. Init => Left(Count - 1)
  BY Schemes DEF Init, Left
<1>2. Spec => (Left(Count - 1) ~> answer # "none")
  <2> DEFINE Q(n) == Spec => (Left(n) ~> answer # "none")
  <2>1. \A n \in Nat: Q(n)
    BY Tries
  <2> HIDE DEF Q
  <2>2. Q(Count - 1)
    BY <2>1, Schemes
  <2> QED BY <2>2 DEF Q
<1> QED BY <1>1, <1>2, PTL DEF Spec, Answers
=============================================================================
