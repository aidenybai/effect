-------------------------- MODULE MigratorPrograms ---------------------------
(* Migrator for the programs of Migrator.tla.ts. Each one has one migration  *)
(* more than the one before.                                                 *)
EXTENDS Integers

CONSTANT Count

VARIABLES latest, log, phase, snapshot

Program == 1..Count
Version == [p \in Program |-> p]

Programs == INSTANCE Migrator
Spec == Programs!Spec
Inv == Programs!Inv
DoneIsMigrated == Programs!DoneIsMigrated
Terminates == Programs!Terminates
=============================================================================
