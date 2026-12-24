----------------------------- MODULE ThrottleProofs ---------------------------
EXTENDS Throttle, TLAPS

LEMMA Distribute ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW k \in Int
  PROVE  (a + b) * k = a * k + b * k
OBVIOUS

LEMMA Product == ASSUME NEW a \in Int, NEW b \in Int PROVE a * b \in Int
OBVIOUS

LEMMA Monotone ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW k \in Nat, a <= b PROVE a * k <= b * k
OBVIOUS

(* The heart of the proof: a step that emits, whatever the strategy.       *)
LEMMA EmitKeeps ==
  ASSUME Inv, strategy' = strategy,
         NEW t \in Nat, NEW c \in Nat, NEW at \in Nat,
         t >= last, at >= t, Ready(t), c <= Max,
         Emit(t, c, at),
         \/ at = t /\ credit' >= 0
         \/ Units * (at - t) + credit' = 0
  PROVE  Inv'
<1> USE Constants DEF Max
<1> DEFINE n == Len(log)
           rest == Available(t) - c * Duration
<1>1. /\ log \in Seq(Nat \X Nat) /\ n \in Nat /\ total \in Nat /\ last \in Nat /\ credit \in Int
      /\ log' \in Seq(Nat \X Nat) /\ Len(log') = n + 1 /\ log'[n + 1] = <<at, total>>
      /\ \A i \in 1..n : log'[i] = log[i] /\ log[i] \in Nat \X Nat
      /\ last' = t /\ total' = total + c /\ credit' = rest
  BY DEF Inv, TypeOK, Emit
<1>2. /\ c * Duration \in Int /\ Units * (t - last) \in Int /\ Max * Duration \in Int
      /\ Units * (at - t) \in Int /\ Units * (t - at) = -(Units * (at - t))
  BY <1>1, Product
<1>3. /\ Available(t) \in Int
      /\ Available(t) <= Max * Duration
      /\ Available(t) <= credit + Units * (t - last)
  BY <1>1, <1>2 DEF Available
<1>4. TypeOK'
  <2>1. strategy' = strategy /\ dropped' = dropped
    BY DEF Emit
  <2> QED BY <1>1, <1>2, <1>3, <2>1 DEF Inv, TypeOK
<1>5. Totals'
  BY <1>1 DEF Inv, Totals
<1>6. Paid'
  <2>1. Units * 0 = 0
    OBVIOUS
  <2> SUFFICES at >= last' /\ credit' + Units * (at - last') >= 0
    BY <1>1 DEF Paid
  <2> QED BY <1>1, <1>2, <1>3, <2>1
<1>7. Budget'
  <2> SUFFICES ASSUME NEW i \in 1..(n + 1)
               PROVE  (total' - log'[i][2]) * Duration + credit'
                        <= Max * Duration + Units * (t - log'[i][1])
    BY <1>1 DEF Budget
  <2>1. CASE i = n + 1
    <3>1. (total' - log'[i][2]) * Duration = c * Duration
      BY <1>1, <2>1
    <3>2. Units * (t - log'[i][1]) = -(Units * (at - t))
      BY <1>1, <1>2, <2>1
    <3>3. CASE at = t /\ credit' >= 0
      BY <1>1, <1>2, <1>3, <3>1, <3>2, <3>3
    <3>4. CASE Units * (at - t) + credit' = 0
      <4>1. c * Duration <= Max * Duration
        BY Monotone
      <4> QED BY <1>1, <1>2, <1>3, <3>1, <3>2, <3>4, <4>1
    <3> QED BY <3>3, <3>4
  <2>2. CASE i \in 1..n
    <3> DEFINE b == log[i][2]
               e == log[i][1]
    <3>1. b \in Nat /\ e \in Nat /\ log'[i][2] = b /\ log'[i][1] = e
      BY <1>1, <2>2
    <3>2. (total - b) * Duration + credit <= Max * Duration + Units * (last - e)
      BY <2>2 DEF Inv, Budget
    <3>3. (total' - b) * Duration = (total - b) * Duration + c * Duration
      <4>1. total' - b = (total - b) + c /\ total - b \in Int
        BY <1>1, <3>1
      <4> QED BY <4>1, Distribute
    <3>4. Units * (t - e) = Units * (last - e) + Units * (t - last)
      BY <1>1, <3>1
    <3>5. (total - b) * Duration \in Int /\ Units * (last - e) \in Int
      BY <1>1, <3>1, Product
    <3> HIDE DEF b, e
    <3> QED BY <1>1, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5
  <2> QED BY <2>1, <2>2, <1>1
<1> QED BY <1>4, <1>5, <1>6, <1>7 DEF Inv

THEOREM Inductive == Spec => []Inv
<1> USE Constants
<1>1. Init => Inv
  BY Product DEF Init, Inv, TypeOK, Budget, Paid, Totals
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Start
    BY <2>1 DEF Start, Inv, TypeOK, Budget, Paid, Totals
  <2>2. ASSUME NEW t \in Nat, NEW c \in Nat, t >= last, Ready(t), Enforce(t, c) PROVE Inv'
    <3>1. CASE /\ dropped' = Append(dropped, <<t, c>>)
               /\ UNCHANGED <<strategy, last, credit, total, log>>
      BY <2>2, <3>1 DEF Inv, TypeOK, Budget, Paid, Totals
    <3>2. CASE c * Duration <= Available(t) /\ Emit(t, c, t)
      <4>1. /\ c * Duration \in Int /\ Max * Duration \in Int /\ Max \in Nat
            /\ Units * (t - last) \in Int /\ credit \in Int
        BY Product DEF Max, Inv, TypeOK
      <4>2. Available(t) \in Int /\ Available(t) <= Max * Duration
        BY <4>1 DEF Available
      <4>3. credit' = Available(t) - c * Duration /\ strategy' = strategy
        BY <3>2 DEF Emit
      <4>4. credit' >= 0
        BY <3>2, <4>1, <4>2, <4>3
      <4>5. c <= Max
        <5>1. c * Duration <= Max * Duration
          BY <3>2, <4>1, <4>2
        <5>2. ASSUME c > Max PROVE FALSE
          <6>1. (Max + 1) * Duration <= c * Duration
            BY <4>1, <5>2, Monotone
          <6>2. (Max + 1) * Duration = Max * Duration + 1 * Duration
            BY <4>1, Distribute
          <6> QED BY <4>1, <5>1, <6>1, <6>2
        <5> QED BY <5>2, <4>1
      <4> QED BY <2>2, <3>2, <4>3, <4>4, <4>5, EmitKeeps
    <3> QED BY <2>2, <3>1, <3>2 DEF Enforce
  <2>3. ASSUME NEW t \in Nat, NEW c \in Nat, t >= last, Ready(t), Shape(t, c) PROVE Inv'
    <3>1. PICK wait \in Nat :
            /\ \/ wait = 0 /\ Available(t) - c * Duration >= 0
               \/ Available(t) - c * Duration + Units * wait = 0
            /\ Emit(t, c, t + wait)
      BY <2>3 DEF Shape
    <3>2. credit' = Available(t) - c * Duration /\ strategy' = strategy /\ c <= Max
      BY <2>3, <3>1 DEF Shape, Emit
    <3>3. (t + wait) - t = wait /\ t + wait \in Nat /\ t + wait >= t
      OBVIOUS
    <3>4. Units * wait \in Int /\ Available(t) - c * Duration \in Int
      <4>1. credit \in Int /\ last \in Nat /\ Max \in Nat
        BY DEF Inv, TypeOK, Max
      <4>2. Units * (t - last) \in Int /\ Max * Duration \in Int /\ c * Duration \in Int
        BY <4>1, Product
      <4> QED BY <4>1, <4>2, Product DEF Available
    <3>5. \/ t + wait = t /\ credit' >= 0
          \/ Units * ((t + wait) - t) + credit' = 0
      BY <3>1, <3>2, <3>3, <3>4
    <3> QED BY <2>3, <3>1, <3>2, <3>3, <3>5, EmitKeeps
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars, Inv, TypeOK, Budget, Paid, Totals
  <2>5. ASSUME NEW t \in 0..Horizon, NEW c \in 0..MaxCost PROVE t \in Nat /\ c \in Nat
    OBVIOUS
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next, Arrive
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []Bandwidth
<1>1. ASSUME Inv PROVE Bandwidth
  <2> USE Constants
  <2> SUFFICES ASSUME NEW i \in 1..Len(log)
               PROVE  (total - log[i][2]) * Duration
                        <= Max * Duration + Units * (log[Len(log)][1] - log[i][1])
    BY DEF Bandwidth
  <2> DEFINE e == log[Len(log)][1]
             a == log[i][1]
             b == log[i][2]
  <2>1. e \in Nat /\ a \in Nat /\ b \in Nat /\ last \in Nat /\ total \in Nat /\ credit \in Int
    BY <1>1 DEF Inv, TypeOK
  <2>2. credit + Units * (e - last) >= 0
    BY <1>1 DEF Inv, TypeOK, Paid
  <2>3. (total - b) * Duration + credit <= Max * Duration + Units * (last - a)
    BY <1>1 DEF Inv, Budget
  <2>4. Units * (e - a) = Units * (e - last) + Units * (last - a)
    BY <2>1
  <2>5. /\ (total - b) * Duration \in Int /\ Max * Duration \in Int
        /\ Units * (e - last) \in Int /\ Units * (last - a) \in Int
    BY <2>1, Product DEF Max
  <2> HIDE DEF a, b, e
  <2>6. (total - b) * Duration <= Max * Duration + Units * (e - a)
    BY <2>1, <2>2, <2>3, <2>4, <2>5
  <2> QED BY <2>6 DEF a, b, e
<1> QED BY <1>1, Inductive, PTL
===============================================================================
