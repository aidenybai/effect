--------------------------- MODULE WildcardProofs ---------------------------
EXTENDS Wildcard, NaturalsInduction, TLAPS

LEMMA First ==
  ASSUME NEW S, NEW F, NEW i \in 1..M, NEW j \in 1..(N + 1), Matches(S, F, i, j)
  PROVE  IF i \in S
         THEN \E k \in j..(N + 1) : Matches(S, F, i + 1, k)
         ELSE <<i, j>> \in F /\ j <= N /\ Matches(S, F, i + 1, j + 1)
<1> USE SizesType
<1>1. PICK at \in [i..(M + 1) -> 1..(N + 1)] :
        /\ at[i] = j
        /\ at[M + 1] = N + 1
        /\ \A k \in i..M :
             IF k \in S THEN at[k] <= at[k + 1] ELSE <<k, at[k]>> \in F /\ at[k + 1] = at[k] + 1
  BY DEF Matches
<1> DEFINE rest == [k \in (i + 1)..(M + 1) |-> at[k]]
<1>2. rest \in [(i + 1)..(M + 1) -> 1..(N + 1)] /\ rest[i + 1] = at[i + 1] /\ rest[M + 1] = N + 1
  BY <1>1
<1>3. \A k \in (i + 1)..M : rest[k] = at[k] /\ rest[k + 1] = at[k + 1] /\ k \in i..M
  OBVIOUS
<1>4. Matches(S, F, i + 1, at[i + 1])
  <2> HIDE DEF rest
  <2> QED BY <1>1, <1>2, <1>3 DEF Matches
<1>5. i \in i..M /\ at[i + 1] \in 1..(N + 1)
  BY <1>1
<1> QED BY <1>1, <1>4, <1>5

LEMMA Prepend ==
  ASSUME NEW S, NEW F, NEW i \in 1..M, NEW j \in 1..(N + 1), NEW k \in 1..(N + 1), Matches(S, F, i + 1, k),
         IF i \in S THEN j <= k ELSE <<i, j>> \in F /\ k = j + 1
  PROVE  Matches(S, F, i, j)
<1> USE SizesType
<1>1. PICK rest \in [(i + 1)..(M + 1) -> 1..(N + 1)] :
        /\ rest[i + 1] = k
        /\ rest[M + 1] = N + 1
        /\ \A l \in (i + 1)..M :
             IF l \in S THEN rest[l] <= rest[l + 1] ELSE <<l, rest[l]>> \in F /\ rest[l + 1] = rest[l] + 1
  BY DEF Matches
<1> DEFINE at == [l \in i..(M + 1) |-> IF l = i THEN j ELSE rest[l]]
<1>2. at \in [i..(M + 1) -> 1..(N + 1)] /\ at[i] = j /\ at[i + 1] = k /\ at[M + 1] = N + 1
  BY <1>1
<1>3. \A l \in (i + 1)..M : at[l] = rest[l] /\ at[l + 1] = rest[l + 1]
  OBVIOUS
<1>4. ASSUME NEW l \in i..M
      PROVE  IF l \in S THEN at[l] <= at[l + 1] ELSE <<l, at[l]>> \in F /\ at[l + 1] = at[l] + 1
  <2> HIDE DEF at
  <2>1. l = i \/ l \in (i + 1)..M
    OBVIOUS
  <2> QED BY <1>1, <1>2, <1>3, <2>1
<1> HIDE DEF at
<1> QED BY <1>2, <1>4 DEF Matches

LEMMA AtTheEnd ==
  ASSUME NEW S, NEW F, NEW j \in 1..(N + 1)
  PROVE  Matches(S, F, M + 1, j) <=> j = N + 1
<1>1. ASSUME j = N + 1 PROVE Matches(S, F, M + 1, j)
  <2> DEFINE at == [k \in (M + 1)..(M + 1) |-> N + 1]
  <2>1. at \in [(M + 1)..(M + 1) -> 1..(N + 1)] /\ at[M + 1] = N + 1 /\ (M + 1)..M = {}
    BY SizesType
  <2> HIDE DEF at
  <2> QED BY <1>1, <2>1 DEF Matches
<1> QED BY <1>1 DEF Matches

(* Tokens that are no stars take one character each. *)
LEMMA Strip ==
  ASSUME NEW S, NEW F, NEW i \in 1..(M + 1), NEW j \in 1..(N + 1), Matches(S, F, i, j)
  PROVE  \A n \in Nat : i + n <= M + 1 /\ (\A k \in i..(i + n - 1) : k \notin S)
           => j + n <= N + 1 /\ Matches(S, F, i + n, j + n)
<1> USE SizesType
<1> DEFINE P(n) == i + n <= M + 1 /\ (\A k \in i..(i + n - 1) : k \notin S)
                     => j + n <= N + 1 /\ Matches(S, F, i + n, j + n)
<1>1. P(0)
  BY i + 0 = i, j + 0 = j
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2> SUFFICES ASSUME i + (n + 1) <= M + 1, \A k \in i..(i + (n + 1) - 1) : k \notin S
               PROVE  j + (n + 1) <= N + 1 /\ Matches(S, F, i + (n + 1), j + (n + 1))
    OBVIOUS
  <2>1. j + n <= N + 1 /\ Matches(S, F, i + n, j + n)
    BY <1>2
  <2>2. i + n \in 1..M /\ j + n \in 1..(N + 1) /\ i + n \notin S
    BY <2>1
  <2>3. j + n <= N /\ Matches(S, F, (i + n) + 1, (j + n) + 1)
    BY <2>1, <2>2, First
  <2>4. (i + n) + 1 = i + (n + 1) /\ (j + n) + 1 = j + (n + 1)
    OBVIOUS
  <2> QED BY <2>2, <2>3, <2>4
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

(* Only stars can match the end of a name. *)
LEMMA Tail ==
  ASSUME NEW S, NEW F, NEW i \in 1..(M + 1)
  PROVE  Matches(S, F, i, N + 1) <=> \A k \in i..M : k \in S
<1> USE SizesType
<1> DEFINE P(n) == n <= M => (Matches(S, F, M + 1 - n, N + 1) <=> \A k \in (M + 1 - n)..M : k \in S)
<1>1. P(0)
  BY AtTheEnd, M + 1 - 0 = M + 1, N + 1 \in 1..(N + 1)
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n + 1)
  <2> SUFFICES ASSUME n + 1 <= M
               PROVE  Matches(S, F, M - n, N + 1) <=> \A k \in (M - n)..M : k \in S
    BY M + 1 - (n + 1) = M - n
  <2>1. M - n \in 1..M /\ (M - n) + 1 = M + 1 - n /\ N + 1 \in 1..(N + 1)
    OBVIOUS
  <2>2. Matches(S, F, (M - n) + 1, N + 1) <=> \A k \in ((M - n) + 1)..M : k \in S
    BY <1>2, <2>1
  <2>3. \A k \in (N + 1)..(N + 1) : k = N + 1
    OBVIOUS
  <2>4. ASSUME Matches(S, F, M - n, N + 1) PROVE M - n \in S /\ Matches(S, F, (M - n) + 1, N + 1)
    <3> DEFINE m == M - n
    <3>1. m \in 1..M /\ Matches(S, F, m, N + 1) /\ ~(N + 1 <= N)
      BY <2>1, <2>4
    <3>2. \A j \in 1..(N + 1) : Matches(S, F, m, j) =>
            IF m \in S
            THEN \E k \in j..(N + 1) : Matches(S, F, m + 1, k)
            ELSE <<m, j>> \in F /\ j <= N /\ Matches(S, F, m + 1, j + 1)
      <4> HIDE DEF m
      <4> QED BY <3>1, First
    <3> QED BY <3>1, <3>2, <2>3
  <2>5. ASSUME M - n \in S, Matches(S, F, (M - n) + 1, N + 1) PROVE Matches(S, F, M - n, N + 1)
    BY <2>1, <2>5, Prepend
  <2>6. (M - n)..M = {M - n} \cup ((M - n) + 1)..M
    BY <2>1
  <2> QED BY <2>2, <2>4, <2>5, <2>6
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n)
  BY <1>1, <1>2, NatInduction, Isa
<1>4. M + 1 - i \in Nat /\ M + 1 - i <= M /\ M + 1 - (M + 1 - i) = i
  OBVIOUS
<1>5. P(M + 1 - i)
  BY <1>3, <1>4
<1> QED BY <1>4, <1>5 DEF P

(* What the last star could still take, if it took more than it did. *)
Later == star # 0 /\ \E k \in (resume + 1)..(N + 1) : Matches(stars, fits, star + 1, k)

Here == Matches(stars, fits, token, next)

(* The tokens after the last star are no stars, and match from `resume`. *)
Aligned ==
  /\ star = 0 => resume = 1
  /\ star # 0 =>
       /\ star \in stars
       /\ star < token
       /\ next - resume = token - star - 1
       /\ \A k \in (star + 1)..(token - 1) : k \notin stars

Inv ==
  /\ TypeOK
  /\ Aligned
  /\ status = "running" => (Matches(stars, fits, 1, 1) <=> Here \/ Later)
  /\ Correct

(* If a match gives the last star more, the tokens after it end later too. *)
LEMMA Beyond ==
  ASSUME TypeOK, Aligned, Later
  PROVE  \E k \in (next + 1)..(N + 1) : Matches(stars, fits, token, k)
<1> USE SizesType
<1>1. PICK k \in (resume + 1)..(N + 1) : Matches(stars, fits, star + 1, k)
  BY DEF Later
<1> DEFINE n == token - star - 1
<1>2. /\ star \in 1..M /\ star + 1 \in 1..(M + 1) /\ k \in 1..(N + 1) /\ n \in Nat
      /\ (star + 1) + n = token /\ token <= M + 1 /\ (star + 1) + n - 1 = token - 1
      /\ \A l \in (star + 1)..(token - 1) : l \notin stars
      /\ next = resume + n /\ next \in Nat /\ resume \in Nat
  BY DEF Later, TypeOK, Aligned
<1>3. k + n <= N + 1 /\ Matches(stars, fits, (star + 1) + n, k + n)
  <2> HIDE DEF n
  <2> QED BY <1>1, <1>2, Strip
<1>4. k + n \in (next + 1)..(N + 1)
  <2> HIDE DEF n
  <2> QED BY <1>2, <1>3
<1> QED BY <1>2, <1>3, <1>4

LEMMA Initial == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. TypeOK
  BY SizesType DEF Init, TypeOK
<1> QED BY <1>1 DEF Init, Inv, Aligned, Here, Later, Correct

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1> USE SizesType
<1> SUFFICES ASSUME Inv, Next PROVE Inv'
  BY DEF Inv, TypeOK, Aligned, Here, Later, Correct, vars
<1>0. /\ TypeOK /\ Aligned /\ status = "running" /\ stars' = stars /\ fits' = fits
      /\ Matches(stars, fits, 1, 1) <=> Here \/ Later
  BY DEF Inv, Next, MeetStar, Accept, Backtrack, Fail, Finish, Running
<1>1. CASE MeetStar
  <2>1. /\ token \in 1..M /\ next \in 1..(N + 1) /\ token \in stars
        /\ star' = token /\ token' = token + 1 /\ resume' = next /\ next' = next /\ status' = status
    BY <1>0, <1>1 DEF MeetStar, TypeOK, Tokens
  <2>2. TypeOK' /\ Aligned'
    BY <1>0, <2>1 DEF TypeOK, Aligned
  <2>3. Here \/ Later => \E k \in next..(N + 1) : Matches(stars, fits, token + 1, k)
    <3>1. CASE Here
      BY <3>1, <2>1, First DEF Here
    <3>2. CASE Later
      <4>1. PICK k \in (next + 1)..(N + 1) : Matches(stars, fits, token, k)
        BY <3>2, <1>0, Beyond
      <4>2. k \in 1..(N + 1)
        BY <2>1
      <4>3. PICK l \in k..(N + 1) : Matches(stars, fits, token + 1, l)
        BY <4>1, <4>2, <2>1, First
      <4> QED BY <4>3, <2>1
    <3> QED BY <3>1, <3>2
  <2>4. (\E k \in next..(N + 1) : Matches(stars, fits, token + 1, k)) => Here
    BY <2>1, Prepend DEF Here
  <2>5. (\E k \in next..(N + 1) : Matches(stars, fits, token + 1, k)) <=> Here' \/ Later'
    <3>1. \A k \in Int : k \in next..(N + 1) <=> k = next \/ k \in (next + 1)..(N + 1)
      BY <2>1
    <3> QED BY <3>1, <2>1, <1>0 DEF Here, Later
  <2> QED BY <1>0, <2>1, <2>2, <2>3, <2>4, <2>5 DEF Inv, Correct
<1>2. CASE Accept
  <2>1. /\ token \in 1..M /\ next \in 1..N /\ next \in 1..(N + 1) /\ next + 1 \in 1..(N + 1) /\ token \notin stars
        /\ <<token, next>> \in fits
        /\ star' = star /\ token' = token + 1 /\ resume' = resume /\ next' = next + 1 /\ status' = status
    BY <1>0, <1>2 DEF Accept, TypeOK, Tokens
  <2>2. TypeOK' /\ Aligned'
    BY <1>0, <2>1 DEF TypeOK, Aligned
  <2>3. Here <=> Here'
    <3>1. Here => Matches(stars, fits, token + 1, next + 1)
      BY <2>1, First DEF Here
    <3>2. Matches(stars, fits, token + 1, next + 1) => Here
      BY <2>1, Prepend DEF Here
    <3> QED BY <3>1, <3>2, <2>1, <1>0 DEF Here
  <2>4. Later <=> Later'
    BY <1>0, <2>1 DEF Later
  <2> QED BY <1>0, <2>1, <2>2, <2>3, <2>4 DEF Inv, Correct
<1>3. ASSUME next <= N, token \notin stars, <<token, next>> \notin fits PROVE ~Here
  <2>1. next \in 1..(N + 1) /\ (token \in 1..M \/ token = M + 1)
    BY <1>0 DEF TypeOK
  <2>2. CASE token \in 1..M
    BY <2>1, <2>2, <1>3, First DEF Here
  <2>3. CASE token = M + 1
    <3>1. Matches(stars, fits, M + 1, next) <=> next = N + 1
      BY <2>1, AtTheEnd
    <3> QED BY <2>3, <3>1, <1>3 DEF Here
  <2> QED BY <2>1, <2>2, <2>3
<1>4. CASE Backtrack
  <2>1. /\ next \in 1..N /\ star \in 1..M /\ resume \in 1..(N + 1) /\ resume <= next
        /\ star' = star /\ token' = star + 1 /\ resume' = resume + 1 /\ next' = resume + 1 /\ status' = status
    BY <1>0, <1>4 DEF Backtrack, TypeOK, Aligned
  <2>2. TypeOK' /\ Aligned'
    BY <1>0, <2>1, <1>4 DEF TypeOK, Aligned
  <2>3. ~Here
    BY <1>3, <1>4 DEF Backtrack
  <2>4. \A k \in Int : k \in (resume + 1)..(N + 1) <=> k = resume + 1 \/ k \in (resume + 1 + 1)..(N + 1)
    BY <2>1
  <2>5. Later <=> Here' \/ Later'
    BY <1>0, <2>1, <2>4 DEF Here, Later
  <2> QED BY <1>0, <2>1, <2>2, <2>3, <2>5 DEF Inv, Correct
<1>5. CASE Fail
  <2>1. ~Here /\ ~Later
    BY <1>3, <1>5 DEF Fail, Later
  <2> QED BY <1>0, <1>5, <2>1 DEF Fail, Inv, TypeOK, Aligned, Correct
<1>6. CASE Finish
  <2>1. next = N + 1 /\ token \in 1..(M + 1)
    BY <1>0, <1>6 DEF Finish, TypeOK
  <2>2. ~Later
    BY <1>0, <2>1, Beyond
  <2>3. Here <=> \A k \in token..M : k \in stars
    BY <2>1, Tail DEF Here
  <2> QED BY <1>0, <1>6, <2>2, <2>3 DEF Finish, Inv, TypeOK, Aligned, Correct
<1> QED BY <1>1, <1>2, <1>4, <1>5, <1>6 DEF Next

THEOREM Safety == Spec => [](TypeOK /\ Correct)
<1>1. Spec => []Inv
  BY Initial, Preserved, PTL DEF Spec
<1>2. Inv => TypeOK /\ Correct
  BY DEF Inv
<1> QED BY <1>1, <1>2, PTL

Left == (N + 1 - resume) * (M + 2) + (M + 1 - token)

AtMost(n) == status = "running" /\ Inv /\ Left <= n

LEMMA Decreases == Inv /\ Next /\ status' = "running" => Left' < Left /\ Left \in Nat /\ Left' \in Nat
<1> USE SizesType
<1> SUFFICES ASSUME Inv, Next, status' = "running" PROVE Left' < Left /\ Left \in Nat /\ Left' \in Nat
  OBVIOUS
<1> DEFINE x == N + 1 - resume
           y == N + 1 - resume'
<1>1. TypeOK /\ Aligned /\ TypeOK'
  BY Preserved DEF Inv
<1>2. x \in Nat /\ y \in Nat /\ token \in 1..(M + 1) /\ token' \in 1..(M + 1) /\ M + 2 \in Nat
  BY <1>1 DEF TypeOK
<1>3. \/ y = x - 1
      \/ y <= x /\ token' = token + 1
  <2>1. resume \in Nat /\ next \in Nat /\ next >= 1 /\ resume <= next
    BY <1>1 DEF TypeOK, Aligned
  <2>2. CASE MeetStar
    BY <2>1, <2>2 DEF MeetStar
  <2>3. CASE Accept
    BY <2>1, <2>3 DEF Accept
  <2>4. CASE Backtrack
    BY <2>1, <2>4 DEF Backtrack
  <2>5. ~Fail /\ ~Finish
    BY DEF Fail, Finish
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF Next
<1>4. \A a, b, c \in Nat : a * c \in Nat /\ (a <= b => a * c <= b * c)
  OBVIOUS
<1>5. \A a, c \in Nat : (a - 1) * c = a * c - c
  OBVIOUS
<1>6. x * (M + 2) \in Nat /\ y * (M + 2) \in Nat
  BY <1>2, <1>4
<1>7. y = x - 1 => y * (M + 2) = x * (M + 2) - (M + 2)
  BY <1>2, <1>5
<1>8. y <= x => y * (M + 2) <= x * (M + 2)
  BY <1>2, <1>4
<1>9. Left = x * (M + 2) + (M + 1 - token) /\ Left' = y * (M + 2) + (M + 1 - token')
  BY DEF Left
<1> HIDE DEF x, y
<1> QED BY <1>2, <1>3, <1>6, <1>7, <1>8, <1>9

LEMMA Enabled == Inv /\ status = "running" => ENABLED <<Next>>_vars
<1> SUFFICES ASSUME Inv, status = "running" PROVE ENABLED <<Next>>_vars
  OBVIOUS
<1>1. TypeOK
  BY DEF Inv
<1>2. next <= N \/ next = N + 1
  BY <1>1, SizesType DEF TypeOK
<1>3. token + 1 # token /\ next + 1 # next /\ resume + 1 # resume
  BY <1>1, SizesType DEF TypeOK
<1>4. status # "yes" /\ status # "no"
  OBVIOUS
<1>5. CASE next = N + 1
  <2>1. (IF \A k \in token..M : k \in stars THEN "yes" ELSE "no") # status
    BY <1>4
  <2> QED BY <1>5, <2>1, ExpandENABLED DEF Next, MeetStar, Accept, Backtrack, Fail, Finish, Running, vars
<1>6. CASE next <= N /\ token \in stars
  BY <1>3, <1>6, ExpandENABLED DEF Next, MeetStar, Accept, Backtrack, Fail, Finish, Running, vars
<1>7. CASE next <= N /\ token \notin stars /\ <<token, next>> \in fits
  BY <1>3, <1>7, ExpandENABLED DEF Next, MeetStar, Accept, Backtrack, Fail, Finish, Running, vars
<1>8. CASE next <= N /\ token \notin stars /\ <<token, next>> \notin fits /\ star # 0
  BY <1>3, <1>8, ExpandENABLED DEF Next, MeetStar, Accept, Backtrack, Fail, Finish, Running, vars
<1>9. CASE next <= N /\ token \notin stars /\ <<token, next>> \notin fits /\ star = 0
  BY <1>4, <1>9, ExpandENABLED DEF Next, MeetStar, Accept, Backtrack, Fail, Finish, Running, vars
<1> QED BY <1>2, <1>5, <1>6, <1>7, <1>8, <1>9

THEOREM Termination == Spec => Terminates
<1> DEFINE P(n) == Spec => (AtMost(n) ~> status # "running")
<1>1. P(0)
  <2>1. AtMost(0) /\ [Next]_vars => AtMost(0)' \/ (status # "running")'
    BY Decreases, Preserved DEF AtMost, vars, Inv, TypeOK, Aligned, Here, Later, Correct, Left
  <2>2. AtMost(0) /\ <<Next>>_vars => (status # "running")'
    BY Decreases DEF AtMost
  <2>3. AtMost(0) => ENABLED <<Next>>_vars
    BY Enabled DEF AtMost
  <2> QED BY <2>1, <2>2, <2>3, PTL DEF Spec
<1>2. ASSUME NEW n, n \in Nat PROVE P(n) => P(n + 1)
  <2>1. AtMost(n + 1) /\ [Next]_vars => AtMost(n + 1)' \/ (status # "running")'
    <3>1. CASE UNCHANGED vars
      BY <3>1, Preserved DEF AtMost, vars, Left
    <3>2. CASE Next
      BY <3>2, <1>2, Decreases, Preserved DEF AtMost
    <3> QED BY <3>1, <3>2
  <2>2. AtMost(n + 1) /\ <<Next>>_vars => AtMost(n)' \/ (status # "running")'
    BY <1>2, Decreases, Preserved DEF AtMost
  <2>3. AtMost(n + 1) => ENABLED <<Next>>_vars
    BY Enabled DEF AtMost
  <2>4. Spec => (AtMost(n + 1) ~> AtMost(n) \/ status # "running")
    BY <2>1, <2>2, <2>3, PTL DEF Spec
  <2> QED BY <2>4, PTL
<1>3. \A n \in Nat : P(n)
  <2> HIDE DEF P
  <2> QED BY <1>1, <1>2, NatInduction, Isa
<1>4. PICK n : n \in Nat /\ (Init => AtMost(n))
  <2>1. ASSUME Init PROVE Left \in Nat
    BY <2>1, SizesType DEF Init, Left
  <2>2. CASE Init
    BY <2>1, <2>2, Initial DEF AtMost, Init
  <2>3. CASE ~Init
    BY <2>3, 0 \in Nat
  <2> QED BY <2>2, <2>3
<1>5. Spec => (AtMost(n) ~> status # "running")
  BY <1>3, <1>4
<1> QED BY <1>4, <1>5, PTL DEF Spec, Terminates
=============================================================================
