----------------------------- MODULE KeyedList -------------------------------
(* The list of pairs behind UrlParams, Cookies and Headers. A list is a set  *)
(* of places with an entry at each, so that a filter is a subset and the     *)
(* order is the order of the places.                                         *)
EXTENDS Integers

CONSTANTS Key, Value

List == {list \in SUBSET (Nat \X Key \X Value): \A a, b \in list: a[1] = b[1] => a = b}

Of(list, key) == {entry \in list: entry[2] = key}
Remove(list, key) == {entry \in list: entry[2] # key}
IsLast(list, entry) == entry \in list /\ \A other \in list: other[1] <= entry[1]
IsAfter(list, place) == place \in Nat /\ \A entry \in list: entry[1] < place

Append(list, place, key, value) == list \cup {<<place, key, value>>}
Set(list, place, key, value) == Append(Remove(list, key), place, key, value)

IsUnique(list) == \A a, b \in list: a[2] = b[2] => a = b
=============================================================================
