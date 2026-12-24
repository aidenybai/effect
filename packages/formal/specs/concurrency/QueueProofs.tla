----------------------------- MODULE QueueProofs -----------------------------
EXTENDS Queue, FiniteSetTheorems, TLAPS

(* Every set of messages is finite, so its cardinality is a number. *)
LEMMA Finite == ASSUME NEW n \in Nat, NEW S, S \subseteq 1..n
                PROVE IsFiniteSet(S) /\ Cardinality(S) \in Nat
<1>1. IsFiniteSet(1..n)
  BY FS_Interval
<1>2. IsFiniteSet(S)
  BY <1>1, FS_Subset
<1> QED BY <1>2, FS_CardinalityType

THEOREM InitInv == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  OBVIOUS
<1>1. Cardinality({}) = 0
  BY FS_EmptySet
<1>2. 1..offered = {}
  BY DEF Init
<1> QED
  BY <1>1, <1>2, ConstantTypes
  DEF Init, Inv, TypeOK, Conserved, Ordered, Bounded, NoIdleSlot, DoneIsEmpty, ClosingHasMessages, Fits, Full

LEMMA NewSplit == ASSUME NEW k \in 1..MaxBatch, offered \in Nat
                  PROVE /\ offered + k \in Nat
                        /\ 1..(offered + k) = 1..offered \cup New(k)
                        /\ (1..offered) \cap New(k) = {}
                        /\ New(k) # {}
                        /\ \A m \in 1..offered, n \in New(k) : m < n
<1>1. offered + 1 \in New(k)
  BY ConstantTypes DEF New
<1> QED BY <1>1, ConstantTypes DEF New

LEMMA OfferSuspendInv == ASSUME Inv, NEW k \in 1..MaxBatch, Offer(k), OfferSuspend(k) PROVE Inv'
<1> USE DEF Inv
<1>1. PICK A \in SUBSET New(k) :
        /\ Oldest(A, New(k))
        /\ buffer' = buffer \cup A
        /\ pending' = pending \cup (New(k) \ A)
        /\ A = New(k) \/ Full(buffer')
        /\ A = {} \/ Fits(buffer')
  BY DEF OfferSuspend
<1>2. /\ offered' = offered + k /\ state' = state /\ taken' = taken /\ gone' = gone
      /\ state = "Open" /\ Strategy = "suspend"
  BY DEF Offer, OfferSuspend
<1>3. TypeOK'
  BY <1>1, <1>2, NewSplit DEF TypeOK
<1>4. Conserved'
  BY <1>1, <1>2, NewSplit DEF TypeOK, Conserved
<1>5. Bounded'
  BY <1>1, <1>2 DEF Bounded
<1>6. A # {} => pending = {}
  <2> SUFFICES ASSUME A # {}, pending # {} PROVE FALSE
    OBVIOUS
  <2>1. Full(buffer) /\ Fits(buffer')
    BY <1>1 DEF NoIdleSlot
  <2>2. PICK a \in A : a \in buffer' /\ a \notin buffer
    BY <1>1, NewSplit DEF TypeOK
  <2>3. IsFiniteSet(buffer') /\ Cardinality(buffer') \in Nat /\ Cardinality(buffer) \in Nat
    BY <1>2, <1>3, Finite DEF TypeOK
  <2>4. Cardinality(buffer) < Cardinality(buffer')
    BY <2>2, <2>3, <1>1, FS_Subset
  <2> QED BY <2>1, <2>3, <2>4, ConstantTypes DEF Fits, Full
<1>7. Ordered'
  BY <1>1, <1>2, <1>6, NewSplit DEF TypeOK, Ordered, Oldest
<1>8. NoIdleSlot'
  BY <1>1, <1>2, <1>6, NewSplit DEF NoIdleSlot
<1>9. DoneIsEmpty' /\ ClosingHasMessages'
  BY <1>2 DEF DoneIsEmpty, ClosingHasMessages
<1> QED BY <1>3, <1>4, <1>5, <1>7, <1>8, <1>9

LEMMA OfferDroppingInv == ASSUME Inv, NEW k \in 1..MaxBatch, Offer(k), OfferDropping(k) PROVE Inv'
<1> USE DEF Inv
<1>1. PICK A \in SUBSET New(k) :
        /\ buffer' = buffer \cup A
        /\ gone' = gone \cup (New(k) \ A)
        /\ A = {} \/ Fits(buffer')
  BY DEF OfferDropping
<1>2. /\ offered' = offered + k /\ state' = state /\ taken' = taken /\ pending' = pending
      /\ state = "Open" /\ pending = {}
  BY DEF Offer, OfferDropping, NoIdleSlot
<1>3. TypeOK' /\ Conserved'
  BY <1>1, <1>2, NewSplit DEF TypeOK, Conserved
<1>4. Ordered'
  BY <1>1, <1>2, NewSplit DEF TypeOK, Ordered
<1>5. Bounded'
  BY <1>1, <1>2 DEF Bounded
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF NoIdleSlot, DoneIsEmpty, ClosingHasMessages

LEMMA OfferSlidingInv == ASSUME Inv, NEW k \in 1..MaxBatch, Offer(k), OfferSliding(k) PROVE Inv'
<1> USE DEF Inv
<1>1. PICK D \in SUBSET (buffer \cup New(k)) :
        /\ buffer' = (buffer \cup New(k)) \ D
        /\ gone' = gone \cup D
        /\ Fits(buffer')
  BY DEF OfferSliding
<1>2. /\ offered' = offered + k /\ state' = state /\ taken' = taken /\ pending' = pending
      /\ state = "Open" /\ pending = {}
  BY DEF Offer, OfferSliding, NoIdleSlot
<1>3. TypeOK' /\ Conserved'
  BY <1>1, <1>2, NewSplit DEF TypeOK, Conserved
<1>4. Ordered'
  BY <1>1, <1>2, NewSplit DEF TypeOK, Ordered
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Bounded, NoIdleSlot, DoneIsEmpty, ClosingHasMessages

LEMMA HandOverInv == ASSUME Inv, HandOver PROVE Inv'
<1> USE DEF Inv, HandOver
<1>1. /\ 1..offered' = 1..offered \cup {offered + 1}
      /\ offered' \in Nat /\ offered + 1 \notin 1..offered
  BY DEF TypeOK
<1> QED
  BY <1>1
  DEF TypeOK, Conserved, Ordered, Bounded, NoIdleSlot, DoneIsEmpty, ClosingHasMessages, Fits, Full

LEMMA RefuseInv == ASSUME Inv, NEW k \in 1..MaxBatch, Refuse(k) PROVE Inv'
BY NewSplit
DEF Inv, Refuse, TypeOK, Conserved, Ordered, Bounded, NoIdleSlot, DoneIsEmpty, ClosingHasMessages, Fits, Full

LEMMA TakeInv == ASSUME Inv, NEW S \in SUBSET (buffer \cup pending), Take(S) PROVE Inv'
<1> USE DEF Inv
<1>1. PICK A \in SUBSET (pending \ S) :
        /\ Oldest(A, pending \ S)
        /\ buffer' = (buffer \ S) \cup A
        /\ pending' = (pending \ S) \ A
        /\ Fits(buffer')
        /\ pending' = {} \/ Full(buffer')
  BY DEF Take
<1>2. /\ taken' = taken \cup S /\ offered' = offered /\ gone' = gone
      /\ Oldest(S, buffer \cup pending) /\ state' = Settled(buffer', pending')
      /\ S # {}
  BY DEF Take
<1>3. TypeOK' /\ Conserved'
  BY <1>1, <1>2 DEF TypeOK, Conserved, Settled
<1>4. Ordered'
  <2>1. \A t \in taken', m \in buffer' \cup pending' : t < m
    BY <1>1, <1>2 DEF Ordered, Oldest
  <2>2. \A b \in buffer', p \in pending' : b < p
    BY <1>1, <1>2 DEF Ordered, Oldest
  <2> QED BY <2>1, <2>2 DEF Ordered
<1>5. Bounded' /\ NoIdleSlot'
  BY <1>1 DEF Bounded, NoIdleSlot
<1>6. DoneIsEmpty' /\ ClosingHasMessages'
  BY <1>1, <1>2 DEF DoneIsEmpty, ClosingHasMessages, Settled, TypeOK
<1> QED BY <1>3, <1>4, <1>5, <1>6

LEMMA WithdrawInv == ASSUME Inv, NEW W \in SUBSET pending, Withdraw(W) PROVE Inv'
BY DEF Inv, Withdraw, Settled, TypeOK, Conserved, Ordered, Bounded, NoIdleSlot, DoneIsEmpty,
       ClosingHasMessages, Fits, Full

LEMMA CloseInv == ASSUME Inv, Close PROVE Inv'
BY DEF Inv, Close, TypeOK, Conserved, Ordered, Bounded, NoIdleSlot, DoneIsEmpty,
       ClosingHasMessages, Fits, Full

LEMMA ShutdownInv == ASSUME Inv, Shutdown PROVE Inv'
<1>1. Cardinality({}) = 0
  BY FS_EmptySet
<1> QED
  BY <1>1, ConstantTypes
  DEF Inv, Shutdown, TypeOK, Conserved, Ordered, Bounded, NoIdleSlot, DoneIsEmpty, ClosingHasMessages, Fits, Full

THEOREM Inductive == Spec => []Inv
<1>1. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW k \in 1..MaxBatch, Offer(k) PROVE Inv'
    BY <2>1, OfferSuspendInv, OfferDroppingInv, OfferSlidingInv DEF Offer
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, Inv, TypeOK, Conserved, Ordered, Bounded, NoIdleSlot, DoneIsEmpty, ClosingHasMessages, Fits, Full
  <2> QED
    BY <2>1, <2>2, RefuseInv, HandOverInv, TakeInv, WithdrawInv, CloseInv, ShutdownInv DEF Next
<1> QED BY <1>1, InitInv, PTL DEF Spec

THEOREM Safety == Spec => [](Conserved /\ Ordered /\ Bounded /\ NoIdleSlot)
<1>1. Inv => Conserved /\ Ordered /\ Bounded /\ NoIdleSlot
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Order == Spec => DeliversInOrder
<1>1. Inv /\ [Next]_vars => [\A t \in taken, m \in taken' \ taken : t < m]_vars
  <2> SUFFICES ASSUME Inv, Next PROVE \A t \in taken, m \in taken' \ taken : t < m
    OBVIOUS
  <2> USE DEF Inv
  <2>1. ASSUME NEW S \in SUBSET (buffer \cup pending), Take(S)
        PROVE \A t \in taken, m \in taken' \ taken : t < m
    BY <2>1 DEF Take, Ordered
  <2>2. CASE HandOver
    BY <2>2 DEF HandOver, TypeOK
  <2>3. taken' = taken \/ HandOver \/ \E S \in SUBSET (buffer \cup pending) : Take(S)
    BY DEF Next, Offer, Refuse, Withdraw, Close, Shutdown
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, Inductive, PTL DEF Spec, DeliversInOrder

THEOREM Kept == Spec => TakenForGood
<1>1. Next => taken \subseteq taken' /\ gone \subseteq gone'
  BY DEF Next, Offer, OfferSuspend, OfferDropping, OfferSliding, HandOver, Refuse, Take, Withdraw, Close, Shutdown
<1> QED BY <1>1, PTL DEF Spec, TakenForGood

THEOREM NoLoss == Spec => NothingDiscarded
<1>1. Inv /\ [Next]_vars =>
        [Strategy = "suspend" /\ state' # "Done" => gone' \cap (taken \cup buffer) = {}]_vars
  <2> SUFFICES ASSUME Inv, Next, Strategy = "suspend", state' # "Done"
               PROVE gone' \cap (taken \cup buffer) = {}
    OBVIOUS
  <2> USE DEF Inv, Conserved, TypeOK
  <2>1. ASSUME NEW k \in 1..MaxBatch, Offer(k) \/ Refuse(k) PROVE gone' \cap (taken \cup buffer) = {}
    BY <2>1, NewSplit DEF Offer, OfferSuspend, OfferDropping, OfferSliding, Refuse
  <2>2. ASSUME NEW W \in SUBSET pending, Withdraw(W) PROVE gone' \cap (taken \cup buffer) = {}
    BY <2>2 DEF Withdraw
  <2>3. CASE gone' = gone
    BY <2>3
  <2> QED BY <2>1, <2>2, <2>3 DEF Next, HandOver, Take, Close, Shutdown
<1> QED BY <1>1, Inductive, PTL DEF Spec, NothingDiscarded
=============================================================================
