---------------------------- MODULE GridRecords ----------------------------
(* Code: src/grid_info.rs (GridInfoCache), grid_lookup in src/iso19111/factory.rs, download in
   src/network_download.rs, download_grid in src/bin/support/serve.rs.
   A builder and its clones share the records of the grids looked up. A grid that is not on disk
   leaves the record "absent", which decides later whether an operation can be used.

   Get       grid_lookup: GridInfoCache::get
   Look      look_for_grid_uncached: is the file on the search path
   Insert    GridInfoCache::insert
   Drop      GridInfoCache::invalidate
   Install   the rename that puts the downloaded file under its name
   Return    the download returns to the caller

   Abstracted: the LRU order and its 138 keys; the network flag of the key; one grid.

   SeesFile  a lookup that starts after the download returned finds the file

   Bounds: 2 threads with 2 lookups each, 1 download. *)
EXTENDS Naturals, TLC
CONSTANTS Threads, Lookups,
  Fix_DropRecords,  \* the download drops the records (network_download.rs does, serve.rs does not)
  Fix_DropAfter,    \* it drops them once the file is there, not before the download
  Fix_InsertCheck   \* a record looked up before the drop is not inserted after it
VARIABLES file, record, drops, dpc, pc, saw, seen, late, left, wrong
vars == <<file, record, drops, dpc, pc, saw, seen, late, left, wrong>>
Init == /\ file = FALSE /\ record = "none" /\ drops = 0 /\ dpc = "start" /\ wrong = FALSE
        /\ pc = [t \in Threads |-> "idle"] /\ saw = [t \in Threads |-> FALSE]
        /\ seen = [t \in Threads |-> 0] /\ late = [t \in Threads |-> FALSE]
        /\ left = [t \in Threads |-> Lookups]
Get(t) ==
  /\ pc[t] = "idle" /\ left[t] > 0 /\ left' = [left EXCEPT ![t] = @ - 1]
  /\ IF record # "none"
     THEN wrong' = (wrong \/ (dpc = "end" /\ record = "absent")) /\ UNCHANGED <<pc, seen, late>>
     ELSE /\ pc' = [pc EXCEPT ![t] = "look"] /\ seen' = [seen EXCEPT ![t] = drops]
          /\ late' = [late EXCEPT ![t] = dpc = "end"] /\ UNCHANGED wrong
  /\ UNCHANGED <<file, record, drops, dpc, saw>>
Look(t) == /\ pc[t] = "look" /\ pc' = [pc EXCEPT ![t] = "insert"]
           /\ saw' = [saw EXCEPT ![t] = file]
           /\ UNCHANGED <<file, record, drops, dpc, seen, late, left, wrong>>
Insert(t) ==
  /\ pc[t] = "insert" /\ pc' = [pc EXCEPT ![t] = "idle"]
  /\ record' = IF Fix_InsertCheck /\ drops # seen[t] THEN record
               ELSE IF saw[t] THEN "present" ELSE "absent"
  /\ wrong' = (wrong \/ (late[t] /\ ~saw[t]))
  /\ UNCHANGED <<file, drops, dpc, saw, seen, late, left>>

D(from, to) == dpc = from /\ dpc' = to /\ UNCHANGED <<pc, saw, seen, late, left, wrong>>
Drop(from, to) == /\ D(from, to) /\ UNCHANGED file
                  /\ IF Fix_DropRecords THEN record' = "none" /\ drops' = drops + 1
                     ELSE UNCHANGED <<record, drops>>
Install(from, to) == D(from, to) /\ file' = TRUE /\ UNCHANGED <<record, drops>>
Download ==
  \/ IF Fix_DropAfter THEN Install("start", "two") ELSE Drop("start", "two")
  \/ IF Fix_DropAfter THEN Drop("two", "return") ELSE Install("two", "return")
  \/ D("return", "end") /\ UNCHANGED <<file, record, drops>>
Done == /\ dpc = "end" /\ \A t \in Threads : pc[t] = "idle" /\ left[t] = 0
        /\ UNCHANGED vars
Next == Done \/ Download \/ \E t \in Threads : Get(t) \/ Look(t) \/ Insert(t)
Spec == Init /\ [][Next]_vars
SeesFile == ~wrong
=============================================================================
