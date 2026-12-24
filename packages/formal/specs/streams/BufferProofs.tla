----------------------------- MODULE BufferProofs -----------------------------
EXTENDS Buffer, TLAPS

(* A take moves elements from the buffer to the consumer, and loses none.  *)
LEMMA TakeKeeps ==
  ASSUME NEW q \in Seq(Nat), out \in Seq(Nat), Take(q)
  PROVE  /\ out' \in Seq(Nat) /\ queue' \in Seq(Nat)
         /\ Len(queue') <= Len(q)
         /\ out' \o queue' = out \o q
<1>1. PICK n \in 0..Len(q) :
        /\ out' = out \o SubSeq(q, 1, n)
        /\ queue' = SubSeq(q, n + 1, Len(q))
  BY DEF Take
<1>2. /\ SubSeq(q, 1, n) \in Seq(Nat) /\ Len(SubSeq(q, 1, n)) = n
      /\ \A i \in 1..n : SubSeq(q, 1, n)[i] = q[i]
  OBVIOUS
<1>3. /\ queue' \in Seq(Nat) /\ Len(queue') = Len(q) - n
      /\ \A i \in 1..(Len(q) - n) : queue'[i] = q[n + i]
  BY <1>1
<1>4. /\ out' \in Seq(Nat) /\ Len(out') = Len(out) + n
      /\ \A i \in 1..Len(out) : out'[i] = out[i]
      /\ \A i \in 1..n : out'[Len(out) + i] = q[i]
  BY <1>1, <1>2
<1>5. /\ out' \o queue' \in Seq(Nat) /\ out \o q \in Seq(Nat)
      /\ Len(out' \o queue') = Len(out) + Len(q)
      /\ Len(out \o q) = Len(out) + Len(q)
  BY <1>3, <1>4
<1>6. ASSUME NEW i \in 1..(Len(out) + Len(q)) PROVE (out' \o queue')[i] = (out \o q)[i]
  <2>1. CASE i <= Len(out)
    BY <2>1, <1>3, <1>4
  <2>2. CASE i > Len(out) /\ i <= Len(out) + n
    <3>1. (out' \o queue')[i] = out'[Len(out) + (i - Len(out))]
      BY <2>2, <1>3, <1>4
    <3>2. (out \o q)[i] = q[i - Len(out)]
      BY <2>2
    <3> QED BY <3>1, <3>2, <2>2, <1>4
  <2>3. CASE i > Len(out) + n
    <3>1. (out' \o queue')[i] = queue'[i - Len(out) - n]
      BY <2>3, <1>3, <1>4
    <3>2. (out \o q)[i] = q[n + (i - Len(out) - n)]
      BY <2>3
    <3>3. i - Len(out) - n \in 1..(Len(q) - n)
      BY <2>3
    <3> QED BY <3>1, <3>2, <3>3, <1>3
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>3, <1>4, <1>5, <1>6

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY Constants DEF Init, Inv, TypeOK, Bounded, Ordered, SuspendKeepsAll, DroppingKeepsTheFirst,
     SlidingKeepsTheLast, ClosedInv, DoneInv, Kept
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Constants
  <2>1. ASSUME NEW s \in Strategies, Start(s) PROVE Inv'
    BY <2>1 DEF Start, Inv, TypeOK, Bounded, Ordered, SuspendKeepsAll, DroppingKeepsTheFirst,
       SlidingKeepsTheLast, ClosedInv, DoneInv, Kept
  <2>2. ASSUME Work, pulled' = pulled, Take(queue) PROVE Inv'
    <3>1. /\ out' \in Seq(Nat) /\ queue' \in Seq(Nat)
          /\ Len(queue') <= Len(queue)
          /\ Kept' = Kept
      BY <2>2, TakeKeeps DEF Inv, TypeOK, Kept
    <3>2. TypeOK' /\ ClosedInv' /\ DoneInv' /\ Bounded'
      BY <2>2, <3>1 DEF Work, Inv, TypeOK, ClosedInv, DoneInv, Bounded
    <3>3. (Ordered /\ SuspendKeepsAll /\ DroppingKeepsTheFirst /\ SlidingKeepsTheLast)'
      BY <2>2, <3>1 DEF Work, Inv, Ordered, SuspendKeepsAll, DroppingKeepsTheFirst,
         SlidingKeepsTheLast
    <3> QED BY <3>2, <3>3 DEF Inv
  <2>3. ASSUME Work, pulled < Elements, strategy = "suspend" => Len(queue) <= Capacity,
               pulled' = pulled + 1, Take(Accept(pulled + 1))
        PROVE  Inv'
    <3> DEFINE x == pulled + 1
               q == Accept(x)
               new == out \o q
    <3>0. /\ out \in Seq(Nat) /\ queue \in Seq(Nat) /\ x \in Nat /\ pulled \in Nat
          /\ strategy \in Strategies /\ strategy' = strategy
          /\ Kept \in Seq(Nat) /\ Len(Kept) = Len(out) + Len(queue)
      BY <2>3 DEF Work, Inv, TypeOK, Kept
    <3>1. q \in Seq(Nat) /\ Len(q) <= Capacity + (IF strategy = "suspend" THEN 1 ELSE 0)
      BY <2>3, <3>0 DEF Accept, Inv, Bounded
    <3>2. /\ out' \in Seq(Nat) /\ queue' \in Seq(Nat)
          /\ Len(queue') <= Len(q)
          /\ Kept' = new
      BY <2>3, <3>0, <3>1, TakeKeeps DEF Kept
    <3>3. TypeOK' /\ ClosedInv' /\ DoneInv' /\ Bounded'
      BY <2>3, <3>0, <3>1, <3>2 DEF Work, Inv, TypeOK, ClosedInv, DoneInv, Bounded, Strategies
    <3>4. CASE strategy = "suspend" \/ Len(queue) < Capacity
      <4>1. new = Append(Kept, x)
        BY <3>0, <3>4 DEF Accept, Kept
      <4>2. /\ Len(new) = Len(Kept) + 1
            /\ new[Len(Kept) + 1] = x
            /\ \A i \in 1..Len(Kept) : new[i] = Kept[i]
        BY <3>0, <4>1
      <4>3. Ordered'
        BY <2>3, <3>0, <3>2, <4>2 DEF Inv, Ordered
      <4>4. SuspendKeepsAll'
        BY <2>3, <3>0, <3>2, <4>2 DEF Inv, SuspendKeepsAll
      <4>5. DroppingKeepsTheFirst'
        <5>1. ASSUME strategy = "dropping", x <= Capacity PROVE Len(Kept) = pulled
          <6>1. Len(Kept) >= pulled
            BY <5>1, <3>0 DEF Inv, DroppingKeepsTheFirst
          <6>2. ASSUME Len(Kept) > pulled PROVE FALSE
            <7>1. CASE pulled = 0
              BY <7>1, <6>2, <3>0 DEF Inv, Ordered
            <7>2. CASE pulled > 0
              <8>1. Kept[pulled] = pulled /\ Kept[pulled + 1] > Kept[pulled]
                BY <7>2, <6>2, <5>1, <3>0 DEF Inv, DroppingKeepsTheFirst, Ordered
              <8>2. Kept[pulled + 1] \in 1..pulled
                BY <6>2, <3>0 DEF Inv, Ordered
              <8> QED BY <8>1, <8>2, <3>0
            <7> QED BY <7>1, <7>2, <3>0
          <6> QED BY <6>1, <6>2, <3>0
        <5> QED BY <2>3, <3>0, <3>2, <4>2, <5>1 DEF Inv, DroppingKeepsTheFirst
      <4>6. SlidingKeepsTheLast'
        <5> SUFFICES ASSUME strategy = "sliding", NEW k \in 0..pulled, k < Capacity
                     PROVE  k < Len(new) /\ new[Len(new) - k] = x - k
          BY <2>3, <3>0, <3>2 DEF SlidingKeepsTheLast
        <5>1. CASE k = 0
          BY <5>1, <4>2, <3>0
        <5>2. CASE k > 0
          <6>1. k - 1 < Len(Kept) /\ Kept[Len(Kept) - (k - 1)] = pulled - (k - 1)
            BY <5>2, <3>0 DEF Inv, SlidingKeepsTheLast
          <6> QED BY <5>2, <6>1, <4>2, <3>0
        <5> QED BY <5>1, <5>2
      <4> QED BY <3>3, <4>3, <4>4, <4>5, <4>6 DEF Inv
    <3>5. CASE strategy = "dropping" /\ Len(queue) >= Capacity
      <4>1. new = Kept
        BY <3>0, <3>5 DEF Accept, Kept
      <4>2. DroppingKeepsTheFirst'
        <5>1. Len(Kept) >= Capacity
          BY <3>0, <3>5
        <5>2. ASSUME pulled < Capacity PROVE FALSE
          <6>1. CASE pulled = 0
            BY <6>1, <5>1, <3>0 DEF Inv, Ordered
          <6>2. CASE pulled > 0
            <7>1. Kept[pulled] = pulled /\ Kept[pulled + 1] > Kept[pulled]
              BY <6>2, <5>1, <5>2, <3>5, <3>0 DEF Inv, DroppingKeepsTheFirst, Ordered
            <7>2. Kept[pulled + 1] \in 1..pulled
              BY <5>1, <5>2, <3>0 DEF Inv, Ordered
            <7> QED BY <7>1, <7>2, <3>0
          <6> QED BY <6>1, <6>2, <3>0
        <5> QED BY <2>3, <3>0, <3>2, <4>1, <5>2 DEF Inv, DroppingKeepsTheFirst
      <4>3. Ordered'
        BY <2>3, <3>0, <3>2, <4>1 DEF Inv, Ordered
      <4> QED BY <3>0, <3>3, <3>5, <4>2, <4>3 DEF Inv, SuspendKeepsAll, SlidingKeepsTheLast
    <3>6. CASE strategy = "sliding" /\ Len(queue) >= Capacity
      <4> DEFINE m == Len(out)
                 l == Len(Kept)
      <4>1. q = Append(Tail(queue), x) /\ Len(queue) >= 1
        BY <3>0, <3>6 DEF Accept
      <4>2. /\ Tail(queue) \in Seq(Nat) /\ Len(Tail(queue)) = Len(queue) - 1
            /\ \A i \in 1..(Len(queue) - 1) : Tail(queue)[i] = queue[i + 1]
        BY <3>0, <4>1
      <4>3. /\ Len(q) = Len(queue) /\ q[Len(queue)] = x
            /\ \A i \in 1..(Len(queue) - 1) : q[i] = queue[i + 1]
        BY <3>0, <4>1, <4>2
      <4>4. /\ Len(new) = l /\ new[l] = x /\ l >= 1
            /\ \A i \in 1..m : new[i] = Kept[i]
        BY <3>0, <3>1, <4>1, <4>3 DEF Kept
      <4>5. ASSUME NEW i \in (m + 1)..(l - 1) PROVE new[i] = Kept[i + 1]
        <5>1. new[i] = q[i - m] /\ i - m \in 1..(Len(queue) - 1)
          BY <3>0, <3>1, <4>3
        <5>2. Kept[i + 1] = queue[(i - m) + 1]
          BY <3>0 DEF Kept
        <5> QED BY <5>1, <5>2, <4>3
      <4>6. Ordered'
        <5>1. ASSUME NEW i \in 1..l PROVE new[i] \in 1..x
          BY <3>0, <4>4, <4>5 DEF Inv, Ordered
        <5>2. ASSUME NEW i \in 1..l, NEW j \in 1..l, i < j PROVE new[i] < new[j]
          <6>1. CASE j = l
            <7>1. new[i] \in 1..pulled
              BY <5>2, <6>1, <3>0, <4>4, <4>5 DEF Inv, Ordered
            <7> QED BY <7>1, <6>1, <4>4, <3>0
          <6>2. CASE j < l
            BY <5>2, <6>2, <3>0, <4>4, <4>5 DEF Inv, Ordered
          <6> QED BY <6>1, <6>2, <3>0
        <5> QED BY <2>3, <3>2, <4>4, <5>1, <5>2 DEF Ordered
      <4>7. SlidingKeepsTheLast'
        <5> SUFFICES ASSUME NEW k \in 0..pulled, k < Capacity
                     PROVE  k < Len(new) /\ new[Len(new) - k] = x - k
          BY <2>3, <3>0, <3>2 DEF SlidingKeepsTheLast
        <5>1. CASE k = 0
          BY <5>1, <4>4, <3>0
        <5>2. CASE k > 0
          <6>1. k - 1 < l /\ Kept[l - (k - 1)] = pulled - (k - 1)
            BY <5>2, <3>0, <3>6 DEF Inv, SlidingKeepsTheLast
          <6>2. l - k \in (m + 1)..(l - 1)
            BY <5>2, <3>0, <3>6
          <6> QED BY <5>2, <6>1, <6>2, <4>4, <4>5, <3>0
        <5> QED BY <5>1, <5>2
      <4> QED BY <3>0, <3>3, <3>6, <4>6, <4>7 DEF Inv, SuspendKeepsAll, DroppingKeepsTheFirst
    <3> QED BY <3>0, <3>4, <3>5, <3>6 DEF Strategies, Inv, TypeOK
  <2>4. ASSUME Interrupt PROVE Inv'
    BY <2>4 DEF Interrupt, Inv, TypeOK, Bounded, Ordered, SuspendKeepsAll, DroppingKeepsTheFirst,
       SlidingKeepsTheLast, ClosedInv, DoneInv, Kept
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars, Inv, TypeOK, Bounded, Ordered, SuspendKeepsAll, DroppingKeepsTheFirst,
       SlidingKeepsTheLast, ClosedInv, DoneInv, Kept
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next, Work
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](Ordered /\ Backpressure /\ Delivered)
<1>1. ASSUME Inv PROVE Ordered /\ Backpressure /\ Delivered
  <2>1. Len(Kept) = Len(out) + Len(queue) /\ Len(out) \in Nat /\ Len(queue) \in Nat
    BY <1>1 DEF Inv, TypeOK, Kept
  <2>2. ASSUME queue = <<>> PROVE Kept = out
    BY <1>1, <2>2 DEF Inv, TypeOK, Kept
  <2>3. Backpressure
    BY <1>1, <2>1, Constants DEF Inv, TypeOK, Bounded, SuspendKeepsAll, Backpressure
  <2>4. Delivered
    BY <1>1, <2>2, Constants DEF Inv, TypeOK, DoneInv, SuspendKeepsAll, DroppingKeepsTheFirst,
       SlidingKeepsTheLast, Delivered
  <2> QED BY <1>1, <2>3, <2>4 DEF Inv
<1> QED BY <1>1, Inductive, PTL
===============================================================================
