--------------------------- MODULE SqlTransaction ----------------------------
(* The transactions of one connection. A top-level transaction begins, and   *)
(* every nested one is a savepoint. The database only knows its working copy *)
(* and the copies that it saved. The ghost variable own is what the          *)
(* transactions mean: what each open level wrote and still keeps.            *)
EXTENDS Integers

CONSTANTS Rows, MaxDepth

ASSUME DepthType == MaxDepth \in Nat

VARIABLES
  committed,  \* what other connections see
  work,       \* what the open transaction sees
  saved,      \* saved[1] is the copy of BEGIN, the others are of savepoints
  depth,      \* the number of open levels
  own         \* own[i]: the rows that level i keeps, with those of ended levels

vars == <<committed, work, saved, depth, own>>

Levels == 1..MaxDepth

Init ==
  /\ committed = {}
  /\ work = {}
  /\ saved = [i \in Levels |-> {}]
  /\ depth = 0
  /\ own = [i \in Levels |-> {}]

Begin ==
  /\ depth = 0
  /\ depth < MaxDepth
  /\ depth' = 1
  /\ saved' = [saved EXCEPT ![1] = work]
  /\ own' = [own EXCEPT ![1] = {}]
  /\ UNCHANGED <<committed, work>>

Savepoint ==
  /\ depth > 0
  /\ depth < MaxDepth
  /\ depth' = depth + 1
  /\ saved' = [saved EXCEPT ![depth + 1] = work]
  /\ own' = [own EXCEPT ![depth + 1] = {}]
  /\ UNCHANGED <<committed, work>>

Write(row) ==
  /\ depth > 0
  /\ work' = work \cup {row}
  /\ own' = [own EXCEPT ![depth] = @ \cup {row}]
  /\ UNCHANGED <<committed, saved, depth>>

(* ROLLBACK TO SAVEPOINT keeps the savepoint. *)
RollbackTo ==
  /\ depth > 1
  /\ work' = saved[depth]
  /\ own' = [own EXCEPT ![depth] = {}]
  /\ UNCHANGED <<committed, saved, depth>>

(* The parent takes over what the level kept. *)
Release ==
  /\ depth > 1
  /\ depth' = depth - 1
  /\ own' = [own EXCEPT ![depth - 1] = @ \cup own[depth], ![depth] = {}]
  /\ saved' = [saved EXCEPT ![depth] = {}]
  /\ UNCHANGED <<committed, work>>

Commit ==
  /\ depth = 1
  /\ depth' = 0
  /\ committed' = work
  /\ saved' = [saved EXCEPT ![1] = {}]
  /\ own' = [own EXCEPT ![1] = {}]
  /\ UNCHANGED work

Rollback ==
  /\ depth = 1
  /\ depth' = 0
  /\ work' = saved[1]
  /\ saved' = [saved EXCEPT ![1] = {}]
  /\ own' = [own EXCEPT ![1] = {}]
  /\ UNCHANGED committed

Next ==
  \/ Begin
  \/ Savepoint
  \/ \E row \in Rows: Write(row)
  \/ RollbackTo
  \/ Release
  \/ Commit
  \/ Rollback

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
TypeOK ==
  /\ committed \in SUBSET Rows
  /\ work \in SUBSET Rows
  /\ saved \in [Levels -> SUBSET Rows]
  /\ depth \in 0..MaxDepth
  /\ own \in [Levels -> SUBSET Rows]

(* What level i sees if every level above it is undone. *)
Sees(i) == saved[i] \cup own[i]

Copies ==
  /\ depth = 0 => work = committed
  /\ depth > 0 => saved[1] = committed
  /\ depth > 0 => work = Sees(depth)
  /\ \A i \in Levels: i + 1 \in Levels /\ i < depth => saved[i + 1] = Sees(i)

Inv == TypeOK /\ Copies

(* The database changes all at once, by what the levels that ended well wrote. *)
AllOrNothing ==
  [][committed' = committed \/ (depth = 1 /\ depth' = 0 /\ committed' = committed \cup own[1])]_vars

(* A nested rollback undoes its own level and nothing of the levels around it. *)
NestedRollback ==
  [][RollbackTo => \A i \in Levels: i < depth => own'[i] = own[i] /\ own[i] \subseteq work']_vars

(* A rollback of the top level leaves no trace. *)
NoTrace == [][Rollback => work' = committed /\ committed' = committed]_vars
=============================================================================
