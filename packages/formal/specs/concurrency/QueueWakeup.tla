---------------------------- MODULE QueueWakeup ----------------------------
(***************************************************************************)
(* How an open effect/Queue with room for at least one message wakes its   *)
(* consumers.  An offer that finds a waiting consumer schedules one task,  *)
(* and until that task runs other consumers may take the message first.    *)
(*                                                                         *)
(*   waiting    consumers that found the queue empty                       *)
(*   buffered   accepted messages                                          *)
(*   suspended  messages of producers that found the queue full            *)
(*   scheduled  whether the wake-up task is on the scheduler               *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Capacity, MaxWaiting, MaxSuspended

ASSUME ConstantTypes == Capacity \in Nat \ {0} /\ MaxWaiting \in Nat /\ MaxSuspended \in Nat

VARIABLES waiting, buffered, suspended, scheduled

vars == <<waiting, buffered, suspended, scheduled>>

Min(a, b) == IF a < b THEN a ELSE b

Total == buffered + suspended

(* n messages are left, and the oldest ones are in the buffer. *)
Leave(n) == buffered' = Min(n, Capacity) /\ suspended' = n - Min(n, Capacity)

Init == waiting = 0 /\ buffered = 0 /\ suspended = 0 /\ scheduled = FALSE

Offer ==
  \/ /\ buffered < Capacity
     /\ buffered' = buffered + 1
     /\ scheduled' = (scheduled \/ waiting > 0)
     /\ UNCHANGED <<waiting, suspended>>
  \/ /\ buffered = Capacity
     /\ suspended < MaxSuspended
     /\ suspended' = suspended + 1
     /\ UNCHANGED <<waiting, buffered, scheduled>>

Take(n) ==
  /\ n <= buffered
  /\ Leave(Total - n)
  /\ UNCHANGED <<waiting, scheduled>>

Wait ==
  /\ buffered = 0
  /\ waiting < MaxWaiting
  /\ waiting' = waiting + 1
  /\ UNCHANGED <<buffered, suspended, scheduled>>

(* The task serves waiting consumers until it runs out of messages. *)
WakeUp ==
  /\ scheduled
  /\ scheduled' = FALSE
  /\ waiting' = waiting - Min(waiting, Total)
  /\ Leave(Total - Min(waiting, Total))

InterruptConsumer ==
  /\ waiting > 0
  /\ waiting' = waiting - 1
  /\ UNCHANGED <<buffered, suspended, scheduled>>

InterruptProducer ==
  /\ suspended > 0
  /\ suspended' = suspended - 1
  /\ UNCHANGED <<waiting, buffered, scheduled>>

Next ==
  \/ Offer
  \/ \E n \in 1..Capacity : Take(n)
  \/ Wait
  \/ WakeUp
  \/ InterruptConsumer
  \/ InterruptProducer

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(WakeUp)

TypeOK ==
  /\ waiting \in Nat
  /\ buffered \in 0..Capacity
  /\ suspended \in Nat
  /\ scheduled \in BOOLEAN

(* A consumer that waits beside a message has a wake-up on its way. *)
NoLostWakeup == waiting > 0 /\ buffered > 0 => scheduled

NoIdleSlot == suspended > 0 => buffered = Capacity

Inv == TypeOK /\ NoLostWakeup /\ NoIdleSlot

Starving == waiting > 0 /\ buffered > 0

NobodyStarves == Starving ~> ~Starving
=============================================================================
