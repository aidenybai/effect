---------------------------- MODULE PubSubProofs ----------------------------
EXTENDS PubSub, FiniteSetTheorems, TLAPS

LEMMA SlotsOfNothing == Fits(Slots(Nothing))
<1>1. Slots(Nothing) = {}
  BY DEF Slots, Nothing
<1> QED BY <1>1, FS_EmptySet, ConstantTypes DEF Fits

THEOREM InitInv == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. Messages = {}
  BY DEF Init, Messages
<1>2. Bounded
  BY SlotsOfNothing DEF Init, Bounded
<1> QED
  BY <1>1, <1>2 DEF Init, Inv, TypeOK, Conserved, Complete, Ordered, NoIdleSlot, InactiveIsEmpty, Nothing

LEMMA NewSplit == ASSUME NEW k \in 0..MaxBatch, published \in Nat
                  PROVE /\ published + k \in Nat
                        /\ 1..(published + k) = Messages \cup New(k)
                        /\ Messages \cap New(k) = {}
                        /\ \A m \in Messages, n \in New(k) : m < n
BY ConstantTypes DEF New, Messages

LEMMA SubscribeInv == ASSUME Inv, NEW s \in Subscribers, Subscribe(s) PROVE Inv'
<1> USE DEF Inv, Subscribe
<1>1. TypeOK' /\ Conserved'
  BY DEF TypeOK, Conserved, Messages
<1>2. inbox[s] = {} /\ inbox' = inbox
  BY DEF InactiveIsEmpty
<1>3. Complete'
  <2> SUFFICES ASSUME NEW t \in active'
               PROVE /\ before'[t] \subseteq accepted'
                     /\ accepted' \ before'[t] = received'[t] \cup inbox'[t] \cup missed'[t]
                     /\ received'[t] \cap inbox'[t] = {} /\ received'[t] \cap missed'[t] = {}
                     /\ inbox'[t] \cap missed'[t] = {}
                     /\ received'[t] \cap before'[t] = {} /\ inbox'[t] \cap before'[t] = {}
                     /\ missed'[t] # {} => Strategy = "sliding"
    BY DEF Complete
  <2>1. CASE t = s
    BY <2>1, <1>2 DEF TypeOK
  <2>2. CASE t # s
    BY <2>2 DEF TypeOK, Complete
  <2> QED BY <2>1, <2>2
<1>4. Ordered'
  <2>1. ASSUME NEW t \in active', NEW m \in inbox'[t]
        PROVE /\ \A r \in received'[t] \cup missed'[t] : r < m
              /\ \A b \in before'[t] : b < m
    <3>1. t # s
      BY <2>1, <1>2
    <3> QED BY <2>1, <3>1 DEF TypeOK, Ordered
  <2> QED BY <2>1 DEF Ordered
<1>5. Bounded' /\ NoIdleSlot' /\ InactiveIsEmpty'
  BY <1>2 DEF Bounded, NoIdleSlot, InactiveIsEmpty
<1> QED BY <1>1, <1>3, <1>4, <1>5

LEMMA FlowInv == ASSUME Inv, NEW k \in 0..MaxBatch, NEW L \in SUBSET active, Flow(k, L)
                 PROVE Inv' /\ (\A s \in active' : \A r \in received[s], m \in received'[s] \ received[s] : r < m)
<1> USE DEF Inv
<1> DEFINE waiting == pending \cup New(k)
           all(s) == IF s \in active \ L THEN inbox[s] \cup (accepted' \ accepted) ELSE {}
<1>0. PICK a \in 0..(published + k), c \in 0..(published + k), late \in BOOLEAN,
           r \in [Subscribers -> 0..(published + k)] : Deal(k, L, a, c, late, r)
  BY DEF Flow
<1>1. LET A == Upto(waiting, a)
            rest == waiting \ A
            al(s) == IF s \in active \ L THEN inbox[s] \cup A ELSE {}
            R(s) == {m \in al(s) : m <= r[s] /\ (late => m > c)}
            M(s) == Upto(al(s), c) \ R(s)
        IN
        /\ Strategy # "sliding" => c = 0 /\ ~late
        /\ accepted' = accepted \cup A
        /\ received' = [s \in Subscribers |-> received[s] \cup R(s)]
        /\ missed' = [s \in Subscribers |-> missed[s] \cup M(s)]
        /\ inbox' = [s \in Subscribers |-> al(s) \ (R(s) \cup M(s))]
        /\ Fits(Slots(inbox'))
        /\ rest = {} \/ (Full(Slots(inbox')) /\ Strategy # "sliding")
        /\ IF Strategy = "suspend"
           THEN pending' = rest /\ gone' = gone
           ELSE pending' = {} /\ gone' = gone \cup rest
  BY <1>0 DEF Deal
<1> DEFINE A == Upto(waiting, a)
<1>2. /\ published' = published + k /\ active' = active \ L /\ before' = before /\ state' = state
      /\ state = "Open" \/ (state = "Ended" /\ k = 0)
  BY DEF Flow
<1>3. Messages' = Messages \cup New(k)
  BY <1>2, NewSplit DEF Messages, TypeOK
<1>4. /\ A \subseteq waiting /\ waiting \cap accepted = {} /\ waiting \cap gone = {}
      /\ accepted' = accepted \cup A
      /\ \A x \in accepted, y \in waiting : x < y
      /\ \A x \in A, y \in waiting \ A : x < y
  <2>1. waiting \subseteq Int
    BY DEF TypeOK, New, Messages
  <2> QED BY <1>1, <2>1, NewSplit DEF Upto, Conserved, Ordered, TypeOK, Messages, New
<1>5. ASSUME NEW s \in Subscribers
      PROVE \E R, M :
              /\ R \cap M = {} /\ R \cup M \subseteq all(s)
              /\ received'[s] = received[s] \cup R
              /\ missed'[s] = missed[s] \cup M
              /\ inbox'[s] = all(s) \ (R \cup M)
              /\ \A x \in R \cup M, y \in all(s) \ (R \cup M) : x < y
              /\ M # {} => Strategy = "sliding"
  <2>1. accepted' \ accepted = A
    BY <1>4
  <2> DEFINE R == {m \in all(s) : m <= r[s] /\ (late => m > c)}
             M == Upto(all(s), c) \ R
  <2>2. /\ received'[s] = received[s] \cup R
        /\ missed'[s] = missed[s] \cup M
        /\ inbox'[s] = all(s) \ (R \cup M)
    BY <1>1, <2>1
  <2>3. all(s) \subseteq Nat \ {0}
    BY <2>1, <1>4 DEF TypeOK, Messages, New
  <2>4. \A x \in R \cup M, y \in all(s) \ (R \cup M) : x < y
    <3>1. r[s] \in Int /\ c \in Int
      BY <1>1
    <3> QED BY <2>3, <3>1 DEF Upto
  <2>5. M # {} => Strategy = "sliding"
    BY <1>1, <2>3 DEF Upto
  <2> HIDE DEF R, M
  <2>6. R \subseteq all(s) /\ M \subseteq all(s) /\ R \cap M = {}
    BY DEF R, M, Upto
  <2> QED BY <2>2, <2>4, <2>5, <2>6
<1>6. pending' \subseteq waiting \ A /\ (pending' # {} => Strategy = "suspend" /\ Full(Slots(inbox')))
  BY <1>1
<1>7. Conserved'
  BY <1>1, <1>3, <1>4, NewSplit DEF Conserved, TypeOK
<1>8. \A s \in Subscribers : all(s) \subseteq Messages'
  BY <1>3, <1>4 DEF TypeOK
<1>9. TypeOK'
  <2>1. published' \in Nat /\ accepted' \subseteq Messages' /\ pending' \subseteq Messages' /\ gone' \subseteq Messages'
    BY <1>2, <1>7, NewSplit DEF Conserved, TypeOK
  <2>2. /\ DOMAIN inbox' = Subscribers /\ DOMAIN received' = Subscribers /\ DOMAIN missed' = Subscribers
        /\ inbox' = [s \in Subscribers |-> inbox'[s]]
        /\ received' = [s \in Subscribers |-> received'[s]]
        /\ missed' = [s \in Subscribers |-> missed'[s]]
    BY <1>1
  <2>3. ASSUME NEW s \in Subscribers
        PROVE inbox'[s] \subseteq Messages' /\ received'[s] \subseteq Messages' /\ missed'[s] \subseteq Messages'
    BY <1>5, <1>8, <1>3 DEF TypeOK
  <2>4. before' \in [Subscribers -> SUBSET Messages']
    BY <1>2, <1>3 DEF TypeOK
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>2 DEF TypeOK
<1>10. ASSUME NEW s \in active'
       PROVE /\ before'[s] \subseteq accepted'
             /\ accepted' \ before'[s] = received'[s] \cup inbox'[s] \cup missed'[s]
             /\ received'[s] \cap inbox'[s] = {} /\ received'[s] \cap missed'[s] = {}
             /\ inbox'[s] \cap missed'[s] = {}
             /\ received'[s] \cap before'[s] = {} /\ inbox'[s] \cap before'[s] = {}
             /\ missed'[s] # {} => Strategy = "sliding"
             /\ \A m \in inbox'[s] : /\ \A x \in received'[s] \cup missed'[s] : x < m
                                     /\ \A b \in before'[s] : b < m
             /\ \A x \in received[s], m \in received'[s] \ received[s] : x < m
  <2>1. s \in active /\ s \in active \ L /\ s \in Subscribers /\ before'[s] = before[s]
    BY <1>2 DEF TypeOK
  <2>2. all(s) = inbox[s] \cup A
    BY <2>1, <1>4
  <2>3. PICK R, M :
          /\ R \cap M = {} /\ R \cup M \subseteq all(s)
          /\ received'[s] = received[s] \cup R
          /\ missed'[s] = missed[s] \cup M
          /\ inbox'[s] = all(s) \ (R \cup M)
          /\ \A x \in R \cup M, y \in all(s) \ (R \cup M) : x < y
          /\ M # {} => Strategy = "sliding"
    BY <1>5, <2>1
  <2>4. /\ before[s] \subseteq accepted
        /\ accepted \ before[s] = received[s] \cup inbox[s] \cup missed[s]
        /\ received[s] \cap inbox[s] = {} /\ received[s] \cap missed[s] = {} /\ inbox[s] \cap missed[s] = {}
        /\ received[s] \cap before[s] = {} /\ inbox[s] \cap before[s] = {}
        /\ missed[s] # {} => Strategy = "sliding"
        /\ \A m \in inbox[s] : (\A x \in received[s] \cup missed[s] : x < m) /\ (\A b \in before[s] : b < m)
    BY <2>1 DEF Complete, Ordered
  <2>5. \A m \in A : (\A x \in accepted : x < m) /\ m \notin accepted
    BY <1>4
  <2>6. \A m \in all(s) : (\A x \in received[s] \cup missed[s] : x < m) /\ (\A b \in before[s] : b < m)
    BY <2>2, <2>4, <2>5
  <2> HIDE DEF all, A
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <1>4
<1>11. Complete'
  BY <1>10 DEF Complete
<1>12. Ordered'
  BY <1>4, <1>6, <1>10 DEF Ordered
<1>13. Bounded'
  BY <1>1 DEF Bounded
<1>14. NoIdleSlot'
  <2>1. pending' # {} => state = "Open"
    <3>1. state = "Ended" => waiting = {}
      BY <1>2 DEF NoIdleSlot, New, TypeOK
    <3> QED BY <3>1, <1>2, <1>6
  <2> QED BY <2>1, <1>2, <1>6 DEF NoIdleSlot
<1>15. InactiveIsEmpty'
  BY <1>1, <1>2 DEF InactiveIsEmpty
<1> QED BY <1>7, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15

LEMMA WithdrawInv == ASSUME Inv, NEW W \in SUBSET pending, Withdraw(W) PROVE Inv'
BY DEF Inv, Withdraw, TypeOK, Conserved, Complete, Ordered, Bounded, NoIdleSlot, InactiveIsEmpty, Messages

LEMMA RefuseInv == ASSUME Inv, NEW k \in 0..MaxBatch, Refuse(k) PROVE Inv'
<1>1. Messages' = Messages \cup New(k) /\ Messages \cap New(k) = {} /\ published' \in Nat
  BY NewSplit DEF Inv, TypeOK, Refuse, Messages
<1> QED
  BY <1>1 DEF Inv, Refuse, TypeOK, Conserved, Complete, Ordered, Bounded, NoIdleSlot, InactiveIsEmpty

LEMMA EndInv == ASSUME Inv, End PROVE Inv'
BY DEF Inv, End, TypeOK, Conserved, Complete, Ordered, Bounded, NoIdleSlot, InactiveIsEmpty, Messages

LEMMA ShutdownInv == ASSUME Inv, Shutdown PROVE Inv'
<1>1. Bounded'
  BY SlotsOfNothing DEF Shutdown, Bounded
<1> QED
  BY <1>1
  DEF Inv, Shutdown, TypeOK, Conserved, Complete, Ordered, NoIdleSlot, InactiveIsEmpty, Messages, Nothing

THEOREM Inductive == Spec => []Inv
<1>1. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE UNCHANGED vars
    BY <2>1
    DEF vars, Inv, TypeOK, Conserved, Complete, Ordered, Bounded, NoIdleSlot, InactiveIsEmpty, Messages
  <2> QED BY <2>1, SubscribeInv, FlowInv, WithdrawInv, RefuseInv, EndInv, ShutdownInv DEF Next
<1> QED BY <1>1, InitInv, PTL DEF Spec

(* No subscriber loses, repeats or reorders a message, and none gets one   *)
(* that was accepted before it came.                                       *)
THEOREM Safety == Spec => [](Conserved /\ Complete /\ Ordered /\ Bounded /\ NoIdleSlot)
<1>1. Inv => Conserved /\ Complete /\ Ordered /\ Bounded /\ NoIdleSlot
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Order == Spec => DeliversInOrder
<1>1. Inv /\ [Next]_vars =>
        [\A s \in active \cap active' : \A r \in received[s], m \in received'[s] \ received[s] : r < m]_vars
  <2> SUFFICES ASSUME Inv, Next, NEW s \in active, s \in active',
                      NEW r \in received[s], NEW m \in received'[s] \ received[s]
               PROVE r < m
    OBVIOUS
  <2>1. ASSUME NEW t \in Subscribers, Subscribe(t) PROVE received'[s] = received[s]
    BY <2>1 DEF Subscribe, Inv, TypeOK
  <2>2. ASSUME NEW k \in 0..MaxBatch, NEW L \in SUBSET active, Flow(k, L) PROVE r < m
    BY <2>2, FlowInv
  <2>3. CASE received' = received
    BY <2>3
  <2> QED BY <2>1, <2>2, <2>3 DEF Next, Refuse, Withdraw, End, Shutdown
<1> QED BY <1>1, Inductive, PTL DEF Spec, DeliversInOrder
=============================================================================
