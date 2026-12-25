-------------------------- MODULE DictionaryProofs --------------------------
EXTENDS Dictionary, TLAPS

(* Each token says a string for the table before it, and the string makes the next table. *)
Chain(strings, tokens, ts) ==
  /\ strings \in Seq(Text)
  /\ tokens \in Seq(Token)
  /\ ts \in Seq(Table)
  /\ Len(tokens) = Len(strings)
  /\ Len(ts) = Len(strings) + 1
  /\ \A i \in 1 .. Len(strings) :
       /\ tokens[i] = Written(ts[i], strings[i])
       /\ ts[i + 1] = AfterWrite(ts[i], strings[i])

Inv ==
  /\ Chain(sent, wire, tables)
  /\ Chain(frame, draft, draftTables)
  /\ IsPrefix(sent, frame) /\ IsPrefix(wire, draft) /\ IsPrefix(tables, draftTables)
  /\ IsPrefix(Last(tables).values, Last(draftTables).values)
  /\ got \in Seq(Text)
  /\ IsPrefix(got, sent)
  /\ table = tables[Len(got) + 1]

LEMMA IndexIsRight ==
  ASSUME NEW t \in Table, NEW x \in Text, Has(t, x)
  PROVE  IndexOf(t, x) \in 1 .. Len(t.values) /\ t.values[IndexOf(t, x)] = x
BY DEF Has, IndexOf

LEMMA TableTypes ==
  ASSUME NEW t \in Table, NEW x \in Text
  PROVE  /\ AfterWrite(t, x) \in Table
         /\ Written(t, x) \in Token
         /\ IsPrefix(t.values, AfterWrite(t, x).values)
<1>1. t.values \in Seq(Text) /\ t.mode \in Modes BY DEF Table
<1>2. Append(t.values, x) \in Seq(Text) /\ IsPrefix(t.values, Append(t.values, x)) /\ IsPrefix(t.values, t.values)
  BY <1>1 DEF IsPrefix
<1>3. Watch(t, x) \in Table /\ IsPrefix(t.values, Watch(t, x).values) BY <1>1, <1>2 DEF Watch, Table, Modes
<1>4. Add(t, x) \in Table /\ IsPrefix(t.values, Add(t, x).values) BY <1>1, <1>2 DEF Add, Table
<1>5. AfterWrite(t, x) \in Table /\ IsPrefix(t.values, AfterWrite(t, x).values)
  BY <1>2, <1>3, <1>4 DEF AfterWrite
<1>6. Has(t, x) => IndexOf(t, x) \in Nat BY <1>1, IndexIsRight
<1>7. Written(t, x) \in Token BY <1>6 DEF Written, Token
<1>8. QED BY <1>5, <1>7

(* The reader needs nothing but the token and its own table. *)
LEMMA ReaderAgrees ==
  ASSUME NEW t \in Table, NEW x \in Text
  PROVE  ReadText(t, Written(t, x)) = x /\ AfterRead(t, Written(t, x)) = AfterWrite(t, x)
<1>1. t.mode \in Modes BY DEF Table
<1>2. CASE t.mode # "referencing"
  <2>1. Written(t, x) = [kind |-> "plain", text |-> x] BY <1>2 DEF Written
  <2>2. Written(t, x).kind = "plain" /\ Written(t, x).text = x BY <2>1
  <2>3. QED BY <1>1, <1>2, <2>2 DEF ReadText, AfterRead, AfterWrite, Modes
<1>3. CASE t.mode = "referencing" /\ Has(t, x)
  <2>1. Written(t, x) = [kind |-> "reference", index |-> IndexOf(t, x)] BY <1>3 DEF Written
  <2>2. Written(t, x).kind = "reference" /\ Written(t, x).index = IndexOf(t, x) BY <2>1
  <2>3. QED BY <1>3, <2>2, IndexIsRight DEF ReadText, AfterRead, AfterWrite
<1>4. CASE t.mode = "referencing" /\ ~Has(t, x)
  <2>1. Written(t, x) = [kind |-> "new", text |-> x] BY <1>4 DEF Written
  <2>2. Written(t, x).kind = "new" /\ Written(t, x).text = x BY <2>1
  <2>3. QED BY <1>4, <2>2 DEF ReadText, AfterRead, AfterWrite
<1>5. QED BY <1>2, <1>3, <1>4

LEMMA PrefixTransitive ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S), NEW c \in Seq(S), IsPrefix(a, b), IsPrefix(b, c)
  PROVE  IsPrefix(a, c)
BY DEF IsPrefix

LEMMA PrefixAppend ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S), NEW x \in S, IsPrefix(a, b)
  PROVE  IsPrefix(a, Append(b, x))
BY DEF IsPrefix

LEMMA ChainLast == ASSUME NEW s, NEW k, NEW t, Chain(s, k, t) PROVE Len(t) \in Nat \ {0} /\ Last(t) \in Table
BY DEF Chain, Last

LEMMA ChainAppend ==
  ASSUME NEW s, NEW k, NEW t, Chain(s, k, t), NEW x \in Text
  PROVE  Chain(Append(s, x), Append(k, Written(Last(t), x)), Append(t, AfterWrite(Last(t), x)))
<1> DEFINE s1 == Append(s, x)
           k1 == Append(k, Written(Last(t), x))
           t1 == Append(t, AfterWrite(Last(t), x))
<1>1. Last(t) \in Table /\ Written(Last(t), x) \in Token /\ AfterWrite(Last(t), x) \in Table
  BY ChainLast, TableTypes
<1>2. s \in Seq(Text) /\ k \in Seq(Token) /\ t \in Seq(Table) /\ Len(k) = Len(s) /\ Len(t) = Len(s) + 1 BY DEF Chain
<1>3. s1 \in Seq(Text) /\ k1 \in Seq(Token) /\ t1 \in Seq(Table) BY <1>1, <1>2
<1>4. Len(s1) = Len(s) + 1 /\ Len(k1) = Len(s1) /\ Len(t1) = Len(s1) + 1 BY <1>1, <1>2
<1>5. ASSUME NEW i \in 1 .. Len(s1) PROVE k1[i] = Written(t1[i], s1[i]) /\ t1[i + 1] = AfterWrite(t1[i], s1[i])
  <2>1. CASE i \in 1 .. Len(s)
    <3>1. s1[i] = s[i] /\ k1[i] = k[i] /\ t1[i] = t[i] /\ t1[i + 1] = t[i + 1] BY <1>1, <1>2, <2>1
    <3>2. QED BY <2>1, <3>1 DEF Chain
  <2>2. CASE i = Len(s) + 1
    <3>1. s1[i] = x /\ k1[i] = Written(Last(t), x) /\ t1[i] = Last(t) /\ t1[i + 1] = AfterWrite(Last(t), x)
      BY <1>1, <1>2, <2>2 DEF Last
    <3>2. QED BY <3>1
  <2>3. QED BY <1>2, <1>4, <2>1, <2>2
<1>6. QED BY <1>3, <1>4, <1>5 DEF Chain

LEMMA InvInit == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv OBVIOUS
<1>1. New \in Table BY DEF New, Table, Modes
<1>2. Chain(<<>>, <<>>, <<New>>) BY <1>1 DEF Chain
<1>3. IsPrefix(<<>>, <<>>) /\ IsPrefix(<<New>>, <<New>>) BY DEF IsPrefix
<1>4. Last(<<New>>) = New /\ New.values = <<>> /\ <<New>>[1] = New BY DEF Last, New
<1>5. QED BY <1>2, <1>3, <1>4 DEF Init, Inv

LEMMA InvEncode == ASSUME Inv, NEW x \in Text, Encode(x) PROVE Inv'
<1>1. Chain(frame', draft', draftTables') BY ChainAppend DEF Inv, Encode
<1>2. Last(draftTables) \in Table /\ Last(tables) \in Table BY ChainLast DEF Inv
<1>3. /\ sent \in Seq(Text) /\ frame \in Seq(Text) /\ wire \in Seq(Token) /\ draft \in Seq(Token)
      /\ tables \in Seq(Table) /\ draftTables \in Seq(Table)
  BY DEF Inv, Chain
<1>4. Written(Last(draftTables), x) \in Token /\ AfterWrite(Last(draftTables), x) \in Table BY <1>2, TableTypes
<1>5. IsPrefix(sent, frame') /\ IsPrefix(wire, draft') /\ IsPrefix(tables, draftTables')
  BY <1>3, <1>4, PrefixAppend DEF Inv, Encode
<1>6. Last(draftTables') = AfterWrite(Last(draftTables), x) BY <1>3, <1>4 DEF Last, Encode
<1>7. IsPrefix(Last(tables).values, Last(draftTables').values)
  <2>1. IsPrefix(Last(draftTables).values, AfterWrite(Last(draftTables), x).values) BY <1>2, TableTypes
  <2>2. /\ Last(tables).values \in Seq(Text) /\ Last(draftTables).values \in Seq(Text)
        /\ AfterWrite(Last(draftTables), x).values \in Seq(Text)
    BY <1>2, <1>4 DEF Table
  <2>3. QED BY <1>6, <2>1, <2>2, PrefixTransitive DEF Inv
<1>8. QED BY <1>1, <1>5, <1>7 DEF Inv, Encode

LEMMA InvSend == ASSUME Inv, Send PROVE Inv'
<1>1. /\ sent \in Seq(Text) /\ frame \in Seq(Text) /\ got \in Seq(Text) /\ draft \in Seq(Token)
      /\ tables \in Seq(Table) /\ draftTables \in Seq(Table) /\ Len(tables) = Len(sent) + 1
  BY DEF Inv, Chain
<1>2. Last(draftTables).values \in Seq(Text) BY ChainLast DEF Inv, Table
<1>3. /\ IsPrefix(frame, frame) /\ IsPrefix(draft, draft) /\ IsPrefix(draftTables, draftTables)
      /\ IsPrefix(Last(draftTables).values, Last(draftTables).values)
  BY <1>1, <1>2 DEF IsPrefix
<1>4. IsPrefix(got, frame) BY <1>1, PrefixTransitive DEF Inv
<1>5. table = draftTables[Len(got) + 1]
  <2>1. Len(got) + 1 \in 1 .. Len(tables) BY <1>1 DEF Inv, IsPrefix
  <2>2. QED BY <2>1 DEF Inv, IsPrefix
<1>6. QED BY <1>3, <1>4, <1>5 DEF Inv, Send

LEMMA RollbackIsExact == ASSUME Inv PROVE RolledBack = Last(tables)
<1> DEFINE old == Last(tables).values
           new == Last(draftTables).values
<1>1. Last(tables) \in Table /\ Last(draftTables) \in Table BY ChainLast DEF Inv
<1>2. old \in Seq(Text) /\ new \in Seq(Text) /\ IsPrefix(old, new) BY <1>1 DEF Table, Inv
<1>3. SubSeq(new, 1, Len(old)) = old BY <1>2 DEF IsPrefix
<1>4. Last(tables) = [values |-> Last(tables).values, mode |-> Last(tables).mode] BY <1>1 DEF Table
<1>5. QED BY <1>3, <1>4 DEF RolledBack

LEMMA InvFail == ASSUME Inv, Fail PROVE Inv'
<1>1. sent \in Seq(Text) /\ wire \in Seq(Token) /\ tables \in Seq(Table) /\ Len(tables) \in Nat \ {0}
  BY ChainLast DEF Inv, Chain
<1>2. draftTables' = tables BY <1>1, RollbackIsExact DEF Fail, Last
<1>3. Last(tables).values \in Seq(Text) BY ChainLast DEF Inv, Table
<1>4. /\ IsPrefix(sent, sent) /\ IsPrefix(wire, wire) /\ IsPrefix(tables, tables)
      /\ IsPrefix(Last(tables).values, Last(tables).values)
  BY <1>1, <1>3 DEF IsPrefix
<1>5. QED BY <1>2, <1>4 DEF Inv, Fail

LEMMA InvRead == ASSUME Inv, Read PROVE Inv'
<1> DEFINE i == Len(got) + 1
<1>1. /\ sent \in Seq(Text) /\ wire \in Seq(Token) /\ tables \in Seq(Table) /\ got \in Seq(Text)
      /\ Len(wire) = Len(sent) /\ Len(tables) = Len(sent) + 1
  BY DEF Inv, Chain
<1>2. i \in 1 .. Len(sent) BY <1>1 DEF Read
<1>3. tables[i] \in Table /\ sent[i] \in Text /\ table = tables[i] BY <1>1, <1>2 DEF Inv
<1>4. wire[i] = Written(tables[i], sent[i]) /\ tables[i + 1] = AfterWrite(tables[i], sent[i]) BY <1>2 DEF Inv, Chain
<1>5. got' = Append(got, sent[i]) /\ table' = tables[i + 1] BY <1>3, <1>4, ReaderAgrees DEF Read
<1>6. got' \in Seq(Text) /\ Len(got') = i BY <1>1, <1>3, <1>5
<1>7. IsPrefix(got', sent)
  <2>1. \A j \in 1 .. i : got'[j] = sent[j]
    <3> TAKE j \in 1 .. i
    <3>1. CASE j = i BY <1>1, <1>3, <1>5, <3>1
    <3>2. CASE j \in 1 .. Len(got) BY <1>1, <1>3, <1>5, <3>2 DEF Inv, IsPrefix
    <3>3. QED BY <1>1, <3>1, <3>2
  <2>2. QED BY <1>1, <1>2, <1>6, <2>1 DEF IsPrefix
<1>8. table' = tables[Len(got') + 1] BY <1>5, <1>6
<1>9. QED BY <1>6, <1>7, <1>8 DEF Inv, Read

THEOREM Safety == Spec => [](ReadsWhatWasSent /\ TablesAgree)
<1>1. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
  <2>1. CASE UNCHANGED vars BY <2>1 DEF vars, Inv
  <2>2. QED BY <2>1, InvEncode, InvSend, InvFail, InvRead DEF Next
<1>2. Inv => ReadsWhatWasSent /\ TablesAgree BY DEF Inv, ReadsWhatWasSent, TablesAgree, Last, Chain
<1>3. QED BY InvInit, <1>1, <1>2, PTL DEF Spec
=============================================================================
