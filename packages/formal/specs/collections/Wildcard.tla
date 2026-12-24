------------------------------ MODULE Wildcard ------------------------------
(***************************************************************************)
(* matchWildcard of internal/glob.ts: one name against the tokens of one   *)
(* segment.  A star first takes nothing.  When a later token fails, the    *)
(* last star takes one character more, and earlier stars are never tried   *)
(* again.  The proofs show that this finds a match whenever there is one.  *)
(***************************************************************************)
EXTENDS Integers

(* The number of tokens and of characters in the name. *)
CONSTANTS M, N

ASSUME SizesType == M \in Nat /\ N \in Nat

(* `stars` holds the tokens that are stars, and `fits` has a pair for each  *)
(* other token and each character that it accepts.  Both stay as they are. *)
VARIABLES stars, fits, token, next, star, resume, status

vars == <<stars, fits, token, next, star, resume, status>>

Tokens == 1..M

(* The tokens from i on share the characters from j on between them: at[k]  *)
(* is where token k starts.                                                *)
Matches(S, F, i, j) ==
  \E at \in [i..(M + 1) -> 1..(N + 1)] :
    /\ at[i] = j
    /\ at[M + 1] = N + 1
    /\ \A k \in i..M :
         IF k \in S THEN at[k] <= at[k + 1] ELSE <<k, at[k]>> \in F /\ at[k + 1] = at[k] + 1

Init ==
  /\ stars \in SUBSET Tokens
  /\ fits \in SUBSET (Tokens \X (1..N))
  /\ token = 1 /\ next = 1 /\ star = 0 /\ resume = 1
  /\ status = "running"

Running == status = "running" /\ UNCHANGED <<stars, fits>>

MeetStar ==
  /\ Running /\ next <= N /\ token \in stars
  /\ star' = token /\ token' = token + 1 /\ resume' = next
  /\ UNCHANGED <<next, status>>

Accept ==
  /\ Running /\ next <= N /\ token \notin stars /\ <<token, next>> \in fits
  /\ token' = token + 1 /\ next' = next + 1
  /\ UNCHANGED <<star, resume, status>>

Backtrack ==
  /\ Running /\ next <= N /\ token \notin stars /\ <<token, next>> \notin fits /\ star # 0
  /\ token' = star + 1 /\ resume' = resume + 1 /\ next' = resume + 1
  /\ UNCHANGED <<star, status>>

Fail ==
  /\ Running /\ next <= N /\ token \notin stars /\ <<token, next>> \notin fits /\ star = 0
  /\ status' = "no"
  /\ UNCHANGED <<token, next, star, resume>>

Finish ==
  /\ Running /\ next = N + 1
  /\ status' = IF \A k \in token..M : k \in stars THEN "yes" ELSE "no"
  /\ UNCHANGED <<token, next, star, resume>>

Next == MeetStar \/ Accept \/ Backtrack \/ Fail \/ Finish

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

TypeOK ==
  /\ stars \in SUBSET Tokens
  /\ fits \in SUBSET (Tokens \X (1..N))
  /\ token \in 1..(M + 1)
  /\ next \in 1..(N + 1)
  /\ star \in 0..M
  /\ resume \in 1..(N + 1)
  /\ status \in {"running", "yes", "no"}

Correct == status # "running" => (status = "yes" <=> Matches(stars, fits, 1, 1))

Terminates == <>(status # "running")
=============================================================================
