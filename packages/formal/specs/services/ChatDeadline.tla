---------------------------- MODULE ChatDeadline ----------------------------
(* An adapter gives a click or a submit to its handler and waits until a     *)
(* deadline. A late click goes on, but the modal it asks for is refused. A   *)
(* late submit is stopped.                                                   *)

CONSTANT Kind

VARIABLES
  kind,     \* "none" until the platform sends something
  handler,  \* "running", what it replied, or "stopped"
  caller,   \* "waiting", "answered", "late", or "gone" when it was interrupted
  cut,      \* the caller was told to stop
  refused

vars == <<kind, handler, caller, cut, refused>>

Init ==
  /\ kind = "none"
  /\ handler = "running"
  /\ caller = "waiting"
  /\ cut = FALSE
  /\ refused = FALSE

Begin(k) ==
  /\ kind = "none"
  /\ kind' = k
  /\ UNCHANGED <<handler, caller, cut, refused>>

(* The caller gets a reply, and the handler the refusal of a late modal, at   *)
(* once or a little later.                                                   *)
Reply(r) ==
  /\ kind # "none"
  /\ handler = "running"
  /\ handler' = r
  /\ caller' \in {caller} \cup (IF caller = "waiting" THEN {"answered"} ELSE {})
  /\ refused' \in {refused} \cup (IF kind = "click" /\ caller = "late" /\ r = "modal" THEN {TRUE} ELSE {})
  /\ UNCHANGED <<kind, cut>>

Take ==
  /\ caller = "waiting"
  /\ handler \in {"ack", "modal"}
  /\ caller' = "answered"
  /\ UNCHANGED <<kind, handler, cut, refused>>

(* A reply that comes together with the deadline may still be late, and a     *)
(* submit may be stopped at once or a little later.                          *)
Expire ==
  /\ kind # "none"
  /\ caller = "waiting"
  /\ handler # "stopped"
  /\ caller' = "late"
  /\ handler' \in {handler} \cup (IF kind = "submit" /\ handler = "running" THEN {"stopped"} ELSE {})
  /\ UNCHANGED <<kind, cut, refused>>

Interrupt ==
  /\ kind # "none"
  /\ caller = "waiting"
  /\ ~cut
  /\ cut' = TRUE
  /\ UNCHANGED <<kind, handler, caller, refused>>

Stop ==
  /\ handler = "running"
  /\ cut \/ (caller = "late" /\ kind = "submit")
  /\ handler' = "stopped"
  /\ UNCHANGED <<kind, caller, cut, refused>>

(* A caller that was interrupted waits until its handler is over. *)
Leave ==
  /\ caller = "waiting"
  /\ cut
  /\ handler # "running"
  /\ caller' = "gone"
  /\ UNCHANGED <<kind, handler, cut, refused>>

(* An interrupt can also end both at once. *)
Withdraw ==
  /\ kind # "none"
  /\ caller = "waiting"
  /\ cut' = TRUE
  /\ caller' = "gone"
  /\ handler' = IF handler = "running" THEN "stopped" ELSE handler
  /\ UNCHANGED <<kind, refused>>

Refuse ==
  /\ kind = "click"
  /\ caller = "late"
  /\ handler = "modal"
  /\ ~refused
  /\ refused' = TRUE
  /\ UNCHANGED <<kind, handler, caller, cut>>

Next ==
  \/ \E k \in Kind: Begin(k)
  \/ \E r \in {"ack", "modal"}: Reply(r)
  \/ Take
  \/ Expire
  \/ Interrupt
  \/ Stop
  \/ Leave
  \/ Withdraw
  \/ Refuse

Fairness == WF_vars(Take \/ Expire \/ Leave) /\ WF_vars(Stop) /\ WF_vars(Refuse)

Spec == Init /\ [][Next]_vars /\ Fairness
-----------------------------------------------------------------------------
TypeOK ==
  /\ kind \in {"none", "click", "submit"}
  /\ handler \in {"running", "ack", "modal", "stopped"}
  /\ caller \in {"waiting", "answered", "late", "gone"}
  /\ cut \in BOOLEAN
  /\ refused \in BOOLEAN

(* A modal is refused only if nobody was there to open it. *)
RefusedIsLate == refused => kind = "click" /\ caller = "late" /\ handler = "modal"

(* A handler is stopped only for a caller that left or a submit that is late. *)
StoppedForAReason == handler = "stopped" => cut \/ (kind = "submit" /\ caller = "late")

(* The answer is the handler's, and an interrupted caller leaves no handler. *)
Settled ==
  /\ caller = "answered" => handler \in {"ack", "modal"}
  /\ caller = "gone" => handler # "running"

(* Nothing happens before that. *)
Quiet == kind = "none" => handler = "running" /\ caller = "waiting" /\ ~cut

Inv == TypeOK /\ RefusedIsLate /\ StoppedForAReason /\ Settled /\ Quiet

(* No modal is lost: it is opened by the caller or refused. *)
Tells == (kind = "click" /\ caller = "late" /\ handler = "modal") ~> refused
Stops == (kind = "submit" /\ caller = "late") ~> (handler # "running")
=============================================================================
