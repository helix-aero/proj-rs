----------------------------- MODULE DiskCache -----------------------------
(* Code: src/network_cache.rs (DiskChunkCache), called by src/network_chunks.rs.
   Processes share the SQLite file cache.db. Rows of `chunks` are in a doubly linked LRU list
   (linked_chunks, linked_chunks_head_tail). One process action below is one SQL step of a
   transaction, so that two transactions interleave when the lock is taken away.

   Begin / Busy   DiskChunkCache::open: BEGIN EXCLUSIVE, tried PROJ_LOCK_MAX_ITERS times, then the
                  caller goes on without the cache
   Row            store_chunk: SELECT of the row, of the tail and of the count, then UPDATE of the
                  row found, reuse of the tail, or INSERT;  chunk: SELECT of the row read
   LinkR / LinkW  move_to_head, move_to_tail: the SELECTs, then the UPDATEs
   Props / Moving insert_properties: SELECT of the rows of the url, each moved to the tail, then
                  all invalidated and the properties replaced
   Commit         Drop for DiskChunkCache
   Crash          the process dies in a transaction; SQLite rolls it back
   Reply          RemoteFile::observe: a reply, compared with the properties in memory, starts
                  properties_to_disk when they differ, then store_on_disk

   Abstracted: contents are versions; TTL (a process may read the properties at any time);
   download records (see Download). Url `a` changes on the server, url `b`, known from
   the start, does not.

   ListOK       outside a transaction, head -next-> tail visits every row once, prev is its inverse
   KeyUnique    one row per (url, offset)
   Bounded      no more rows than max_bytes allows
   InvalidLast  invalidated rows are at the tail end, so they are reused first
   Coherent     a row of a url is of the version of its row in `properties`
   NoForeign    load_from_disk gives only chunks of the version the process has in memory

   Bounds: 2 processes, 3 keys over 2 urls, 2 rows, 2 versions, 1 crash. *)
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Procs, MaxRows,
  Exclusive,       \* BEGIN EXCLUSIVE
  Rollback,        \* one transaction for all the statements of an operation
  Evict,           \* the tail is reused when the cache is full
  Invalidate,      \* insert_properties invalidates the rows of a url that changed
  MoveInvalid,     \* ... and moves them to the tail
  SelectFirst,     \* store_chunk looks for the row of (url, offset) first
  Fix_StoreCheck,  \* store_chunk only when `properties` has the version of the reply
  Fix_LoadCheck    \* chunk only when `properties` has the version in memory
VARIABLES db, saved, lock, server, mem, pc, op, todo, link, foreign, crashes
vars == <<db, saved, lock, server, mem, pc, op, todo, link, foreign, crashes>>

Keys == {"a0", "a1", "b0"}
UrlOf(k) == IF k = "b0" THEN "b" ELSE "a"
Urls == {"a", "b"}
Rows == 1..(MaxRows + 1)  \* one more than allowed, to see a bound that does not hold
NoOp == [kind |-> "none", key |-> "a0", ver |-> 0, ids |-> {}]
Free == [key |-> "free", ver |-> 0, prev |-> 0, next |-> 0]
Used(d) == {r \in Rows : d.rows[r].key # "free"}
RowOf(d, k) == {r \in Rows : d.rows[r].key = k}
Min(S) == CHOOSE x \in S : \A y \in S : x <= y

Init == /\ db = [rows |-> [r \in Rows |-> Free], head |-> 0, tail |-> 0, props |-> [a |-> 0, b |-> 1]]
        /\ saved = db /\ lock = "none" /\ server = [u \in Urls |-> 1]
        /\ mem = [p \in Procs |-> [a |-> 0, b |-> 1]]
        /\ pc = [p \in Procs |-> "idle"] /\ op = [p \in Procs |-> NoOp]
        /\ todo = [p \in Procs |-> <<>>]
        /\ link = [p \in Procs |-> [row |-> 0, to |-> "head", prev |-> 0, next |-> 0, head |-> 0, tail |-> 0]]
        /\ foreign = FALSE /\ crashes = 0

(* A chunk of `k` comes from the network: its properties, then its bytes, go to the disk. *)
Reply(p, k) ==
  LET u == UrlOf(k)  v == server[u] IN
  /\ pc[p] = "idle" /\ todo[p] = <<>>
  /\ todo' = [todo EXCEPT ![p] =
       (IF mem[p][u] = v THEN <<>> ELSE <<[kind |-> "props", key |-> k, ver |-> v, ids |-> {}]>>)
       \o <<[kind |-> "store", key |-> k, ver |-> v, ids |-> {}]>>]
  /\ mem' = [mem EXCEPT ![p][u] = v]
  /\ UNCHANGED <<db, saved, lock, server, pc, op, link, foreign, crashes>>

(* load_from_disk, once the url has properties in memory. *)
Load(p, k) ==
  /\ pc[p] = "idle" /\ todo[p] = <<>> /\ mem[p][UrlOf(k)] # 0
  /\ todo' = [todo EXCEPT ![p] = <<[kind |-> "load", key |-> k, ver |-> mem[p][UrlOf(k)], ids |-> {}]>>]
  /\ UNCHANGED <<db, saved, lock, server, mem, pc, op, link, foreign, crashes>>

(* properties_from_disk: a new RemoteFile takes the properties of the disk. *)
Fresh(p) ==
  /\ pc[p] = "idle" /\ todo[p] = <<>> /\ lock = "none" /\ db.props["a"] # 0
  /\ mem' = [mem EXCEPT ![p]["a"] = db.props["a"]]
  /\ UNCHANGED <<db, saved, lock, server, pc, op, todo, link, foreign, crashes>>

Begin(p) ==
  /\ pc[p] = "idle" /\ todo[p] # <<>> /\ (Exclusive => lock = "none")
  /\ lock' = (IF Exclusive THEN p ELSE lock) /\ saved' = db
  /\ op' = [op EXCEPT ![p] = Head(todo[p])] /\ todo' = [todo EXCEPT ![p] = Tail(@)]
  /\ pc' = [pc EXCEPT ![p] = IF Head(todo[p]).kind = "props" THEN "props" ELSE "row"]
  /\ UNCHANGED <<db, server, mem, link, foreign, crashes>>

Busy(p) == /\ pc[p] = "idle" /\ todo[p] # <<>> /\ lock \notin {"none", p}
           /\ todo' = [todo EXCEPT ![p] = Tail(@)]
           /\ UNCHANGED <<db, saved, lock, server, mem, pc, op, link, foreign, crashes>>

Move(p, r, to) == /\ link' = [link EXCEPT ![p].row = r, ![p].to = to]
                  /\ pc' = [pc EXCEPT ![p] = "linkr"]
Skip(p) == pc' = [pc EXCEPT ![p] = "commit"] /\ UNCHANGED <<db, link>>

SetRow(r, k, v) == db' = [db EXCEPT !.rows[r].key = k, !.rows[r].ver = v]

Row(p) ==
  LET o == op[p]
      found == IF o.kind = "load" \/ SelectFirst THEN RowOf(db, o.key) ELSE {}
      sameVersion == db.props[UrlOf(o.key)] = o.ver
      full == Cardinality(Used(db)) >= MaxRows
      tailInvalid == db.tail # 0 /\ db.rows[db.tail].key = "invalid"
      unused == Rows \ Used(db)
  IN /\ pc[p] = "row"
     /\ IF o.kind = "load"
        THEN IF found = {} \/ (Fix_LoadCheck /\ ~sameVersion)
             THEN Skip(p) /\ UNCHANGED foreign
             ELSE /\ foreign' = (foreign \/ db.rows[Min(found)].ver # o.ver)
                  /\ Move(p, Min(found), "head") /\ UNCHANGED db
        ELSE /\ UNCHANGED foreign
             /\ CASE Fix_StoreCheck /\ ~sameVersion -> Skip(p)
                  [] ~(Fix_StoreCheck /\ ~sameVersion) /\ found # {} ->
                       SetRow(Min(found), o.key, o.ver) /\ Move(p, Min(found), "head")
                  [] ~(Fix_StoreCheck /\ ~sameVersion) /\ found = {} /\ (tailInvalid \/ (Evict /\ full)) ->
                       SetRow(db.tail, o.key, o.ver) /\ Move(p, db.tail, "head")
                  [] OTHER ->
                       IF unused = {} THEN Skip(p)
                       ELSE /\ SetRow(Min(unused), o.key, o.ver) /\ Move(p, Min(unused), "head")
     /\ UNCHANGED <<saved, lock, server, mem, op, todo, crashes>>

LinkR(p) == LET r == db.rows[link[p].row] IN
  /\ pc[p] = "linkr" /\ pc' = [pc EXCEPT ![p] = "linkw"]
  /\ link' = [link EXCEPT ![p].prev = r.prev, ![p].next = r.next, ![p].head = db.head, ![p].tail = db.tail]
  /\ UNCHANGED <<db, saved, lock, server, mem, op, todo, foreign, crashes>>

ToHead(d, l) ==
  LET a == IF l.prev = 0 THEN d.rows ELSE [d.rows EXCEPT ![l.prev].next = l.next]
      b == IF l.next = 0 THEN a ELSE [a EXCEPT ![l.next].prev = l.prev]
      t == IF l.tail = l.row THEN l.prev ELSE l.tail
      c == [b EXCEPT ![l.row].prev = 0, ![l.row].next = l.head]
      e == IF l.head = 0 THEN c ELSE [c EXCEPT ![l.head].prev = l.row]
  IN [d EXCEPT !.rows = e, !.head = l.row, !.tail = IF t = 0 THEN l.row ELSE t]
ToTail(d, l) ==
  LET a == IF l.prev = 0 THEN d.rows ELSE [d.rows EXCEPT ![l.prev].next = l.next]
      b == IF l.next = 0 THEN a ELSE [a EXCEPT ![l.next].prev = l.prev]
      c == IF l.tail = 0 THEN b ELSE [b EXCEPT ![l.tail].next = l.row]
      e == [c EXCEPT ![l.row].prev = l.tail, ![l.row].next = 0]
  IN [d EXCEPT !.rows = e, !.head = IF l.head = l.row THEN l.next ELSE l.head, !.tail = l.row]

LinkW(p) == LET l == link[p] IN
  /\ pc[p] = "linkw"
  /\ db' = CASE l.to = "head" /\ l.head # l.row -> ToHead(db, l)
             [] l.to = "tail" /\ l.tail # l.row -> ToTail(db, l)
             [] OTHER -> db
  /\ pc' = [pc EXCEPT ![p] = IF l.to = "tail" THEN "moving" ELSE "commit"]
  /\ UNCHANGED <<saved, lock, server, mem, op, todo, link, foreign, crashes>>

Differs(p) == Invalidate /\ db.props[UrlOf(op[p].key)] \notin {0, op[p].ver}
RowsOf(u) == {r \in Rows : db.rows[r].key \in {k \in Keys : UrlOf(k) = u}}
Props(p) ==
  /\ pc[p] = "props" /\ pc' = [pc EXCEPT ![p] = "moving"]
  /\ op' = [op EXCEPT ![p].ids = IF Differs(p) /\ MoveInvalid THEN RowsOf(UrlOf(op[p].key)) ELSE {}]
  /\ UNCHANGED <<db, saved, lock, server, mem, todo, link, foreign, crashes>>
Moving(p) ==
  LET u == UrlOf(op[p].key) IN
  /\ pc[p] = "moving"
  /\ IF op[p].ids # {}
     THEN /\ Move(p, Min(op[p].ids), "tail") /\ UNCHANGED db
          /\ op' = [op EXCEPT ![p].ids = @ \ {Min(@)}]
     ELSE /\ db' = [db EXCEPT !.props[u] = op[p].ver,
               !.rows = [r \in Rows |-> IF Differs(p) /\ r \in RowsOf(u)
                           THEN [@[r] EXCEPT !.key = "invalid", !.ver = 0] ELSE @[r]]]
          /\ pc' = [pc EXCEPT ![p] = "commit"] /\ UNCHANGED <<link, op>>
  /\ UNCHANGED <<saved, lock, server, mem, todo, foreign, crashes>>

Commit(p) == /\ pc[p] = "commit" /\ pc' = [pc EXCEPT ![p] = "idle"]
             /\ lock' = IF lock = p THEN "none" ELSE lock
             /\ UNCHANGED <<db, saved, server, mem, op, todo, link, foreign, crashes>>

Crash(p) == /\ pc[p] # "idle" /\ lock = p /\ crashes = 0 /\ crashes' = 1
            /\ db' = (IF Rollback THEN saved ELSE db) /\ lock' = "none"
            /\ pc' = [pc EXCEPT ![p] = "idle"] /\ todo' = [todo EXCEPT ![p] = <<>>]
            /\ mem' = [mem EXCEPT ![p]["a"] = 0]
            /\ UNCHANGED <<saved, server, op, link, foreign>>

Replace == /\ server["a"] = 1 /\ server' = [server EXCEPT !["a"] = 2]
           /\ UNCHANGED <<db, saved, lock, mem, pc, op, todo, link, foreign, crashes>>

Next == \/ Replace
        \/ \E p \in Procs : \/ \E k \in Keys : Reply(p, k) \/ Load(p, k)
                            \/ Fresh(p)
                            \/ Begin(p) \/ Busy(p) \/ Row(p) \/ LinkR(p) \/ LinkW(p) \/ Props(p) \/ Moving(p)
                            \/ Commit(p) \/ Crash(p)
Spec == Init /\ [][Next]_vars
Sym == Permutations(Procs)
View == <<db, IF lock = "none" THEN 0 ELSE saved, lock, server, mem, pc,
          [p \in Procs |-> IF pc[p] = "idle" THEN NoOp ELSE op[p]], todo,
          [p \in Procs |-> IF pc[p] \in {"linkr", "linkw"} THEN link[p] ELSE 0], foreign, crashes>>

Quiet == \A p \in Procs : pc[p] = "idle"
RECURSIVE Walk(_, _)
Walk(r, n) == IF r = 0 \/ n = 0 THEN <<>> ELSE <<r>> \o Walk(db.rows[r].next, n - 1)
List == Walk(db.head, MaxRows + 1)
ListOK == Quiet =>
  /\ Len(List) = Cardinality(Used(db)) /\ {List[i] : i \in 1..Len(List)} = Used(db)
  /\ IF List = <<>> THEN db.tail = 0
     ELSE /\ List[Len(List)] = db.tail /\ db.rows[db.head].prev = 0
          /\ \A i \in 2..Len(List) : db.rows[List[i]].prev = List[i - 1]
KeyUnique == \A k \in Keys : Cardinality(RowOf(db, k)) <= 1
Bounded == Cardinality(Used(db)) <= MaxRows
InvalidLast == Quiet => \A i, j \in 1..Len(List) :
  i < j /\ db.rows[List[i]].key = "invalid" => db.rows[List[j]].key = "invalid"
Coherent == Quiet => \A r \in Used(db) :
  db.rows[r].key \in Keys => db.rows[r].ver = db.props[UrlOf(db.rows[r].key)]
NoForeign == ~foreign
=============================================================================
