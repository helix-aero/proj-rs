---------------------------- MODULE SearchCache ----------------------------
(* Code: src/iso19111/search_cache.rs, with DatabaseContext::{query, lock, lock_for_write,
   write_batch} and SearchScope of src/iso19111/factory.rs.
   Threads that share a DatabaseContext read through the row cache of the running searches while
   one of them writes. The database is a version number; one query text stands for all.

   BeginScope / EndScope / ScopeClear   SearchScope: begin; end (fetch_sub), then clear when last
   Lookup                rows
   TicketA / TicketB     ticket: `searching > 0`, then the generation (two loads, no lock)
   Pick / Read           lock: `own` is looked at and released, then the connection is read
   StoreRows             store_rows, under the state lock
   ClearA / ClearB       clear: generation + 1, then the state is emptied under its lock
   Write                 execute_batch on the writable copy, `own` locked

   Abstracted: the byte budget; store_crs, which has the same shape; statement caches.

   ReadAfterWrite  a query that starts after a write returned sees that write
   IdleEmpty       with no search running or ending, the cache is empty

   Bounds: 2 readers (2 queries, 1 search each), 1 writer, 2 writes. *)
EXTENDS Naturals, TLC
CONSTANTS Readers, Writes, Queries,
  CheckGeneration,   \* store_rows drops rows read before a clear
  ClearAfterWrite,   \* write_batch clears once the batch ran
  ClearAtEnd,        \* the last search to end clears
  BumpFirst,         \* clear bumps the generation before it empties the state
  Fix_TicketOrder    \* ticket reads the generation before `searching`
VARIABLES searching, gen, cache, own, version, acked, pc, wpc, ticket, row, floor, scope, left, bad
vars == <<searching, gen, cache, own, version, acked, pc, wpc, ticket, row, floor, scope, left, bad>>
rest == <<own, version, acked, wpc>>

None == 99
Init == /\ searching = 0 /\ gen = 0 /\ cache = None /\ own = FALSE /\ version = 0 /\ acked = 0
        /\ pc = [r \in Readers |-> "idle"] /\ wpc = "idle"
        /\ ticket = [r \in Readers |-> None] /\ row = [r \in Readers |-> None]
        /\ floor = [r \in Readers |-> 0] /\ scope = [r \in Readers |-> "no"]
        /\ left = [r \in Readers |-> Queries] /\ bad = FALSE
Go(r, l) == pc' = [pc EXCEPT ![r] = l]
Finish(r, v) == /\ bad' = (bad \/ v < floor[r]) /\ Go(r, "idle")
                /\ ticket' = [ticket EXCEPT ![r] = None] /\ row' = [row EXCEPT ![r] = None]
                /\ floor' = [floor EXCEPT ![r] = 0]

BeginScope(r) == /\ pc[r] = "idle" /\ scope[r] = "no" /\ scope' = [scope EXCEPT ![r] = "in"]
                 /\ searching' = searching + 1
                 /\ UNCHANGED <<gen, cache, pc, ticket, row, floor, left, bad, rest>>
EndScope(r) == /\ pc[r] = "idle" /\ scope[r] = "in"
               /\ searching' = searching - 1
               /\ IF searching = 1 /\ ClearAtEnd
                  THEN Go(r, "clearA") /\ scope' = [scope EXCEPT ![r] = "ending"]
                  ELSE UNCHANGED pc /\ scope' = [scope EXCEPT ![r] = "over"]
               /\ UNCHANGED <<gen, cache, ticket, row, floor, left, bad, rest>>

(* The two steps of clear, for a reader that ends a search or for the writer. *)
Clear1 == IF BumpFirst THEN gen' = gen + 1 /\ UNCHANGED cache ELSE cache' = None /\ UNCHANGED gen
Clear2 == IF BumpFirst THEN cache' = None /\ UNCHANGED gen ELSE gen' = gen + 1 /\ UNCHANGED cache
ScopeClearA(r) == /\ pc[r] = "clearA" /\ Go(r, "clearB") /\ Clear1
                  /\ UNCHANGED <<searching, ticket, row, floor, scope, left, bad, rest>>
ScopeClearB(r) == /\ pc[r] = "clearB" /\ Go(r, "idle") /\ Clear2
                  /\ scope' = [scope EXCEPT ![r] = "over"]
                  /\ UNCHANGED <<searching, ticket, row, floor, left, bad, rest>>

Lookup(r) ==
  /\ pc[r] = "idle" /\ left[r] > 0 /\ left' = [left EXCEPT ![r] = @ - 1]
  /\ IF searching > 0 /\ cache # None
     THEN bad' = (bad \/ cache < acked) /\ UNCHANGED <<pc, floor>>
     ELSE Go(r, "ticketA") /\ floor' = [floor EXCEPT ![r] = acked] /\ UNCHANGED bad
  /\ UNCHANGED <<searching, gen, cache, ticket, row, scope, rest>>
(* A ticket is None when the cache is closed. *)
Active(r) == IF searching > 0 THEN ticket' = ticket /\ Go(r, "ticketB")
             ELSE ticket' = [ticket EXCEPT ![r] = None] /\ Go(r, "pick")
TicketA(r) ==
  /\ pc[r] = "ticketA"
  /\ IF Fix_TicketOrder THEN ticket' = [ticket EXCEPT ![r] = gen] /\ Go(r, "ticketB") ELSE Active(r)
  /\ UNCHANGED <<searching, gen, cache, row, floor, scope, left, bad, rest>>
TicketB(r) ==
  /\ pc[r] = "ticketB" /\ Go(r, "pick")
  /\ ticket' = [ticket EXCEPT ![r] =
       IF Fix_TicketOrder THEN (IF searching > 0 THEN @ ELSE None) ELSE gen]
  /\ UNCHANGED <<searching, gen, cache, row, floor, scope, left, bad, rest>>
(* The writer holds `own` while it writes. Without a copy, the shared image is read: version 0. *)
Pick(r) == /\ pc[r] = "pick" /\ Go(r, "read") /\ row' = [row EXCEPT ![r] = IF own THEN version ELSE 0]
           /\ UNCHANGED <<searching, gen, cache, ticket, floor, scope, left, bad, rest>>
StoreRows(r) ==
  /\ pc[r] = "read" /\ Finish(r, row[r])
  /\ cache' = IF ticket[r] # None /\ (CheckGeneration => gen = ticket[r]) THEN row[r] ELSE cache
  /\ UNCHANGED <<searching, gen, scope, left, rest>>

W(from, to) == wpc = from /\ wpc' = to
      /\ UNCHANGED <<searching, pc, ticket, row, floor, scope, left, bad>>
Writer ==
  \/ version < Writes /\ W("idle", "b1") /\ UNCHANGED <<gen, cache, own, version, acked>>
  \/ W("b1", "b2") /\ Clear1 /\ UNCHANGED <<own, version, acked>>
  \/ W("b2", "write") /\ Clear2 /\ UNCHANGED <<own, version, acked>>
  \/ W("write", IF ClearAfterWrite THEN "a1" ELSE "ack") /\ own' = TRUE /\ version' = version + 1
       /\ UNCHANGED <<gen, cache, acked>>
  \/ W("a1", "a2") /\ Clear1 /\ UNCHANGED <<own, version, acked>>
  \/ W("a2", "ack") /\ Clear2 /\ UNCHANGED <<own, version, acked>>
  \/ W("ack", "idle") /\ acked' = version /\ UNCHANGED <<gen, cache, own, version>>

Done == /\ wpc = "idle" /\ version = Writes
        /\ \A r \in Readers : pc[r] = "idle" /\ left[r] = 0 /\ scope[r] = "over"
        /\ UNCHANGED vars
Next == Done \/ Writer \/ \E r \in Readers :
  \/ BeginScope(r) \/ EndScope(r) \/ ScopeClearA(r) \/ ScopeClearB(r)
  \/ Lookup(r) \/ TicketA(r) \/ TicketB(r) \/ Pick(r) \/ StoreRows(r)
Spec == Init /\ [][Next]_vars
Sym == Permutations(Readers)

ReadAfterWrite == ~bad
IdleEmpty == searching = 0 /\ (\A r \in Readers : pc[r] \notin {"clearA", "clearB"}) => cache = None
=============================================================================
