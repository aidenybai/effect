------------------------------ MODULE TimedProofs -----------------------------
EXTENDS Timed, TLAPS

(* A step that emits the range from First to `last` at time `at`.          *)
LEMMA EmitKeeps ==
  ASSUME Inv, NEW at \in Nat, NEW ts \in Seq(Nat), NEW f \in Nat,
         kind \in {"debounce", "groupedWithin"}, kind' = kind, ~done, done' \in BOOLEAN,
         times' = ts, Len(ts) \in {n, n + 1}, \A i \in 1..n : ts[i] = times[i],
         \A i, j \in 1..Len(ts) : i <= j => ts[i] <= ts[j],
         \A i \in 1..Len(ts) : ts[i] <= at,
         Seen < Len(ts),
         f = (IF kind = "debounce" THEN Len(ts) ELSE Seen + 1),
         at <= ts[f] + Duration,
         log' = Append(log, <<at, f, Len(ts)>>),
         kind = "debounce" => Len(ts) = n,
         done' \/ at = ts[f] + Duration \/ (kind = "groupedWithin" /\ Len(ts) - Seen = Size),
         kind = "groupedWithin" => Len(ts) - Seen <= Size
  PROVE  Inv'
<1> USE Constants DEF n
<1> DEFINE m == Len(log)
           N == Len(ts)
<1>1. /\ log \in Seq(Nat \X Nat \X Nat) /\ m \in Nat /\ n \in Nat /\ N \in Nat
      /\ log' \in Seq(Nat \X Nat \X Nat) /\ Len(log') = m + 1 /\ log'[m + 1] = <<at, f, N>>
      /\ \A i \in 1..m : log'[i] = log[i] /\ log[i] \in Nat \X Nat \X Nat
      /\ times \in Seq(Nat)
  BY DEF Inv, TypeOK
<1>2. /\ Seen \in Nat /\ (m > 0 => Seen = log[m][3]) /\ (m = 0 => Seen = 0)
      /\ \A i \in 1..m : log[i][3] <= Seen
  BY <1>1 DEF Seen, Inv, Ordered, Ranges
<1>3. /\ f \in 1..N /\ Seen < f /\ Seen <= n
  BY <1>1, <1>2 DEF Inv, Ranges
<1>4. Seen' = N /\ ~Pending' /\ n' = N
  BY <1>1 DEF Seen, Pending
<1>5. TypeOK' /\ Sorted' /\ NoneIsNothing' /\ NothingLeft' /\ Early'
  BY <1>1, <1>4 DEF Inv, TypeOK, Sorted, NoneIsNothing, NothingLeft, Early
<1>6. Ranges'
  BY <1>1, <1>3 DEF Inv, Ranges
<1>7. Ordered'
  BY <1>1, <1>2, <1>3 DEF Inv, Ordered
<1>8. ASSUME kind = "groupedWithin" PROVE Contiguous'
  <2>1. ASSUME NEW i \in 1..(m + 1)
        PROVE  log'[i][2] = 1 \/ \E j \in 1..(i - 1) : log'[j][3] + 1 = log'[i][2]
    <3>1. CASE i = m + 1
      <4>1. CASE m = 0
        BY <1>1, <1>2, <1>8, <3>1, <4>1
      <4>2. CASE m > 0
        <5>1. m \in 1..(i - 1) /\ log'[m][3] + 1 = log'[i][2]
          BY <1>1, <1>2, <1>8, <3>1, <4>2
        <5> QED BY <5>1
      <4> QED BY <4>1, <4>2, <1>1
    <3>2. CASE i \in 1..m
      <4>1. log[i][2] = 1 \/ \E j \in 1..(i - 1) : log[j][3] + 1 = log[i][2]
        BY <1>8, <3>2 DEF Inv, Contiguous
      <4> QED BY <1>1, <3>2, <4>1
    <3> QED BY <3>1, <3>2, <1>1
  <2>2. \A i \in 1..(m + 1) : log'[i][3] - log'[i][2] < Size
    BY <1>1, <1>2, <1>8 DEF Inv, Contiguous
  <2> QED BY <1>1, <2>1, <2>2 DEF Contiguous
<1>9. ASSUME kind = "groupedWithin" PROVE InTime'
  <2>1. ASSUME NEW i \in 1..(m + 1), NEW x \in log'[i][2]..log'[i][3]
        PROVE  log'[i][1] <= times'[x] + Duration
    <3>1. CASE i = m + 1
      BY <1>1, <1>3, <1>9, <3>1
    <3>2. CASE i \in 1..m
      <4>1. x \in log[i][2]..log[i][3] /\ x \in 1..n
        BY <1>1, <3>2 DEF Inv, Ranges
      <4> QED BY <1>1, <1>9, <3>2, <4>1 DEF Inv, InTime
    <3> QED BY <3>1, <3>2, <1>1
  <2>2. ASSUME NEW i \in 1..(m + 1)
        PROVE  \/ log'[i][3] - log'[i][2] = Size - 1
               \/ log'[i][1] = times'[log'[i][2]] + Duration
               \/ done' /\ i = m + 1
    <3>1. CASE i = m + 1
      BY <1>1, <1>2, <1>9, <3>1
    <3>2. CASE i \in 1..m
      <4>1. log[i][2] \in 1..n
        BY <1>1, <3>2 DEF Inv, Ranges
      <4> QED BY <1>1, <1>9, <3>2, <4>1 DEF Inv, InTime
    <3> QED BY <3>1, <3>2, <1>1
  <2> QED BY <1>1, <1>4, <2>1, <2>2 DEF InTime
<1>10. ASSUME kind = "debounce" PROVE Paused'
  <2>1. ASSUME NEW i \in 1..(m + 1)
        PROVE  /\ log'[i][2] = log'[i][3]
               /\ \/ log'[i][1] = times'[log'[i][2]] + Duration
                  \/ done' /\ i = m + 1
               /\ log'[i][3] < N => times'[log'[i][3] + 1] >= log'[i][1]
    <3>1. CASE i = m + 1
      BY <1>1, <1>10, <3>1
    <3>2. CASE i \in 1..m
      <4>1. log[i][2] \in 1..n /\ log[i][3] \in 1..n
        BY <1>1, <3>2 DEF Inv, Ranges
      <4> QED BY <1>1, <1>10, <3>2, <4>1 DEF Inv, Paused
    <3> QED BY <3>1, <3>2, <1>1
  <2>2. ASSUME NEW x \in 1..N
        PROVE  \/ \E i \in 1..(m + 1) : log'[i][2] = x
               \/ x < N /\ times'[x + 1] < times'[x] + Duration
    <3>1. CASE x = N
      BY <1>1, <1>10, <3>1
    <3>2. CASE x < N
      <4>1. \/ \E i \in 1..m : log[i][2] = x
            \/ times[x + 1] < times[x] + Duration
        BY <1>1, <1>10, <3>2 DEF Inv, Paused
      <4> QED BY <1>1, <1>10, <3>2, <4>1
    <3> QED BY <3>1, <3>2, <1>1
  <2> QED BY <1>1, <2>1, <2>2 DEF Paused
<1>11. Contiguous' /\ InTime' /\ Paused'
  BY <1>8, <1>9, <1>10 DEF Contiguous, InTime, Paused
<1> QED BY <1>5, <1>6, <1>7, <1>11 DEF Inv

THEOREM Inductive == Spec => []Inv
<1> USE Constants
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Sorted, Ranges, Ordered, Contiguous, InTime, Paused, NoneIsNothing,
         NothingLeft, Early, Deadline, Pending, Seen, n
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>0. /\ n \in Nat /\ Seen \in Nat /\ Seen <= n /\ times \in Seq(Nat)
        /\ log \in Seq(Nat \X Nat \X Nat) /\ done \in BOOLEAN
    BY DEF Inv, TypeOK, Ranges, Seen, n
  <2>1. CASE Start
    BY <2>1 DEF Start, Inv, TypeOK, Sorted, Ranges, Ordered, Contiguous, InTime, Paused,
       NoneIsNothing, NothingLeft, Early, Deadline, Pending, Seen, n
  <2>2. CASE Fire
    <3>1. Deadline \in Nat /\ First \in 1..n /\ Deadline = times[First] + Duration
      BY <2>0, <2>2 DEF Fire, Deadline, First, Pending, n
    <3>2. \A i \in 1..n : times[i] <= Deadline
      <4>1. times[n] <= Deadline /\ n \in 1..n /\ \A i \in 1..n : times[i] <= times[n]
        BY <2>0, <2>2 DEF Fire, Inv, Early, Sorted, Pending
      <4> QED BY <2>0, <3>1, <4>1 DEF n
    <3>3. kind = "groupedWithin" => n - Seen <= Size
      BY <2>0, <2>2 DEF Fire, Inv, InTime
    <3>4. /\ kind \in {"debounce", "groupedWithin"} /\ kind' = kind /\ ~done /\ done' = done
          /\ times' = times /\ log' = Append(log, <<Deadline, First, n>>) /\ Seen < n
      BY <2>2 DEF Fire, Inv, TypeOK, Pending
    <3>5. \A i, j \in 1..n : i <= j => times[i] <= times[j]
      BY DEF Inv, Sorted
    <3>6. First = (IF kind = "debounce" THEN Len(times) ELSE Seen + 1) /\ Len(times) = n
      BY DEF First, n
    <3>7. /\ done' = FALSE /\ log' = Append(log, <<Deadline, First, Len(times)>>)
          /\ Seen < Len(times) /\ First \in Nat /\ Deadline <= times[First] + Duration
          /\ \A i \in 1..Len(times) : times[i] <= Deadline
          /\ \A i, j \in 1..Len(times) : i <= j => times[i] <= times[j]
          /\ kind = "groupedWithin" => Len(times) - Seen <= Size
      BY <2>0, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
    <3> QED BY <2>0, <3>1, <3>4, <3>6, <3>7, EmitKeeps
  <2>3. ASSUME NEW t \in Nat, Arrive(t) PROVE Inv'
    <3> DEFINE ts == Append(times, t)
    <3>1. /\ kind \in {"debounce", "groupedWithin"} /\ kind' = kind /\ ~done /\ done' = done
          /\ times' = ts /\ (Pending => t < Deadline)
          /\ \A i \in 1..n : times[i] <= t
          /\ \A i \in 1..Len(log) : log[i][1] <= t
      BY <2>3 DEF Arrive, IsNow, Inv, TypeOK
    <3>2. /\ ts \in Seq(Nat) /\ Len(ts) = n + 1 /\ ts[n + 1] = t
          /\ \A i \in 1..n : ts[i] = times[i]
      BY <2>0 DEF n
    <3>3. \A i, j \in 1..Len(ts) : i <= j => ts[i] <= ts[j]
      BY <2>0, <3>1, <3>2 DEF Inv, Sorted
    <3>4. CASE kind = "groupedWithin" /\ n + 1 - Seen = Size
      <4>1. log' = Append(log, <<t, Seen + 1, Len(ts)>>)
        BY <2>3, <3>2, <3>4 DEF Arrive
      <4>2. /\ Seen + 1 \in Nat /\ Seen < Len(ts)
            /\ Len(ts) \in {n, n + 1} /\ \A i \in 1..Len(ts) : ts[i] <= t
        BY <2>0, <3>1, <3>2
      <4>3. t <= ts[Seen + 1] + Duration
        <5>1. CASE Pending
          BY <2>0, <3>1, <3>2, <3>4, <5>1 DEF Pending, Deadline
        <5>2. CASE ~Pending
          BY <2>0, <3>2, <5>2 DEF Pending
        <5> QED BY <5>1, <5>2
      <4>4. Seen + 1 = (IF kind = "debounce" THEN Len(ts) ELSE Seen + 1) /\ kind /= "debounce"
            /\ Len(ts) - Seen = Size
        BY <2>0, <3>2, <3>4
      <4>5. /\ done' = FALSE /\ (kind = "debounce" => Len(ts) = n)
            /\ kind = "groupedWithin" => Len(ts) - Seen <= Size
            /\ done' \/ t = ts[Seen + 1] + Duration \/ (kind = "groupedWithin" /\ Len(ts) - Seen = Size)
        BY <2>0, <3>1, <3>4, <4>4
      <4> HIDE DEF ts
      <4> QED BY <2>0, <3>1, <3>2, <3>3, <4>1, <4>2, <4>3, <4>4, <4>5, EmitKeeps
    <3>5. CASE ~(kind = "groupedWithin" /\ n + 1 - Seen = Size)
      <4>1. log' = log
        BY <2>3, <3>5 DEF Arrive
      <4>2. Seen' = Seen /\ n' = n + 1
        BY <3>1, <3>2, <4>1 DEF Seen, n
      <4> HIDE DEF ts
      <4>3. TypeOK' /\ Sorted' /\ NoneIsNothing' /\ NothingLeft'
        BY <3>1, <3>2, <3>3, <4>1, <4>2 DEF Inv, TypeOK, Sorted, NoneIsNothing, NothingLeft, n
      <4>4. Early'
        <5>1. CASE Pending
          BY <2>0, <3>1, <3>2, <4>2, <5>1 DEF Early, Pending, Deadline
        <5>2. CASE ~Pending
          BY <2>0, <3>1, <3>2, <4>2, <5>2 DEF Early, Pending, Deadline
        <5> QED BY <5>1, <5>2
      <4>5. Ranges' /\ Ordered' /\ Contiguous'
        BY <2>0, <3>1, <4>1, <4>2 DEF Inv, TypeOK, Ranges, Ordered, Contiguous
      <4>6. \A i \in 1..Len(log) : log[i][2] \in 1..n /\ log[i][3] \in 1..n
                                  /\ log[i] \in Nat \X Nat \X Nat /\ log[i][3] <= Seen
        BY <2>0 DEF Inv, Ranges, Ordered, Seen
      <4>7. InTime'
        <5> SUFFICES ASSUME kind = "groupedWithin" PROVE InTime'
          BY <3>1 DEF InTime
        <5>1. \A i \in 1..Len(log) : \A x \in log[i][2]..log[i][3] :
                log'[i][1] <= times'[x] + Duration
          BY <2>0, <3>1, <3>2, <4>1, <4>6 DEF Inv, InTime
        <5>2. n' - Seen' < Size
          BY <2>0, <3>5, <4>2 DEF Inv, InTime, Pending
        <5>3. \A i \in 1..Len(log) :
                \/ log[i][3] - log[i][2] = Size - 1
                \/ log[i][1] = times'[log[i][2]] + Duration
          BY <3>1, <3>2, <4>6 DEF Inv, InTime
        <5> QED BY <3>1, <4>1, <5>1, <5>2, <5>3 DEF InTime
      <4>8. Paused'
        <5> SUFFICES ASSUME kind = "debounce" PROVE Paused'
          BY <3>1 DEF Paused
        <5>1. ASSUME NEW i \in 1..Len(log)
              PROVE  /\ log[i][2] = log[i][3]
                     /\ log[i][1] = times'[log[i][2]] + Duration
                     /\ times'[log[i][3] + 1] >= log[i][1]
          <6>1. /\ log[i][2] = log[i][3]
                /\ log[i][1] = times[log[i][2]] + Duration
                /\ log[i][3] < n => times[log[i][3] + 1] >= log[i][1]
            BY <3>1 DEF Inv, Paused
          <6>2. CASE log[i][3] < n
            BY <2>0, <3>1, <3>2, <4>6, <6>1, <6>2
          <6>3. CASE log[i][3] = n
            BY <2>0, <3>1, <3>2, <4>6, <6>1, <6>3
          <6> QED BY <2>0, <4>6, <6>2, <6>3
        <5>2. ASSUME NEW x \in 1..(n + 1)
              PROVE  \/ \E i \in 1..Len(log) : log[i][2] = x
                     \/ x = n + 1
                     \/ x < n + 1 /\ times'[x + 1] < times'[x] + Duration
          <6>1. CASE x < n
            BY <2>0, <3>1, <3>2, <6>1 DEF Inv, Paused
          <6>2. CASE x = n
            <7>1. CASE Pending
              BY <2>0, <3>1, <3>2, <6>2, <7>1 DEF Deadline
            <7>2. CASE ~Pending
              <8>1. Seen = n /\ log /= <<>> /\ Len(log) \in 1..Len(log) /\ log[Len(log)][3] = n
                BY <2>0, <6>2, <7>2 DEF Pending, Seen
              <8> QED BY <5>1, <6>2, <8>1
            <7> QED BY <7>1, <7>2
          <6> QED BY <2>0, <6>1, <6>2
        <5> QED BY <3>1, <4>1, <4>2, <5>1, <5>2 DEF Paused
      <4> QED BY <4>3, <4>4, <4>5, <4>7, <4>8 DEF Inv
    <3> QED BY <3>4, <3>5
  <2>4. ASSUME NEW t \in Nat, End(t) PROVE Inv'
    <3>1. /\ kind \in {"debounce", "groupedWithin"} /\ kind' = kind /\ ~done /\ done' = TRUE
          /\ times' = times /\ (Pending => t < Deadline)
          /\ \A i \in 1..n : times[i] <= t
          /\ log' = IF Pending THEN Append(log, <<t, First, n>>) ELSE log
      BY <2>4 DEF End, IsNow, Inv, TypeOK
    <3>2. CASE Pending
      <4>1. Seen < Len(times) /\ First \in Nat /\ Len(times) = n
            /\ First = (IF kind = "debounce" THEN Len(times) ELSE Seen + 1)
        BY <2>0, <3>2 DEF Pending, First, n
      <4>2. t <= times[First] + Duration
        BY <2>0, <3>1, <3>2, <4>1 DEF Deadline, First, n
      <4>3. kind = "groupedWithin" => Len(times) - Seen <= Size
        BY <2>0, <3>2, <4>1 DEF Inv, InTime
      <4>4. \A i, j \in 1..Len(times) : i <= j => times[i] <= times[j]
        BY <4>1 DEF Inv, Sorted
      <4>5. log' = Append(log, <<t, First, Len(times)>>)
        BY <3>1, <3>2, <4>1
      <4> QED BY <2>0, <3>1, <3>2, <4>1, <4>2, <4>3, <4>4, <4>5, EmitKeeps
    <3>3. CASE ~Pending
      BY <2>0, <3>1, <3>3 DEF Inv, TypeOK, Sorted, Ranges, Ordered, Contiguous, InTime, Paused,
         NoneIsNothing, NothingLeft, Early, Pending, Seen, n
    <3> QED BY <3>2, <3>3
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars, Inv, TypeOK, Sorted, Ranges, Ordered, Contiguous, InTime, Paused,
       NoneIsNothing, NothingLeft, Early, Deadline, Pending, Seen, n
  <2>6. ASSUME NEW t \in 0..Horizon PROVE t \in Nat
    OBVIOUS
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

(* The promises: groupedWithin loses nothing and is in time, and debounce  *)
(* emits exactly the elements in front of a pause.                         *)
THEOREM Safety == Spec => [](Ordered /\ Contiguous /\ InTime /\ Paused /\ NothingLeft)
BY Inductive, PTL DEF Inv
===============================================================================
