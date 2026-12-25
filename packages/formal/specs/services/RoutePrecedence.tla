-------------------------- MODULE RoutePrecedence ----------------------------
(* Which route wins when several match a path. A route is a list of          *)
(* segments: a text, a parameter, or a wildcard at the end. The first        *)
(* segment where two routes differ decides: a text comes before a parameter, *)
(* and a parameter before the wildcard.                                      *)
EXTENDS Integers, Sequences

CONSTANTS Text, NoText

Static == 0
Param == 1
Wildcard == 2

Segment == [kind: {Static}, text: Text] \cup [kind: {Param, Wildcard}, text: {NoText}]

Route == {route \in Seq(Segment): \A i \in 1..Len(route): route[i].kind = Wildcard => i = Len(route)}

EndsWithWildcard(route) == Len(route) > 0 /\ route[Len(route)].kind = Wildcard

Matches(route, path) ==
  /\ Len(route) = Len(path) \/ (EndsWithWildcard(route) /\ Len(route) <= Len(path))
  /\ \A i \in 1..Len(route): route[i].kind = Static => route[i].text = path[i]

Differ(a, b, i) == i \in 1..Len(a) /\ i \in 1..Len(b) /\ a[i].kind # b[i].kind

Before(a, b) ==
  \E i \in 1..Len(a):
    /\ i <= Len(b)
    /\ a[i].kind < b[i].kind
    /\ \A j \in 1..i - 1: a[j].kind = b[j].kind

(* The route that the router finds. *)
Wins(route, routes, path) ==
  /\ route \in routes /\ Matches(route, path)
  /\ \A other \in routes: other # route /\ Matches(other, path) => Before(route, other)
=============================================================================
