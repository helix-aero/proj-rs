----------------------------- MODULE ServeCache -----------------------------
(* Code: src/bin/support/serve.rs (State::transformer, download_grid).
   The threads of the local server share the transformers they built; a grid download empties the
   map, because a transformer chose its operation from the grids that were there when it was built.

   Lookup    State::transformer: the map, under its lock
   Build     Transformer::builder(..).build(), no lock held
   Insert    the map again
   Install / Clear   download_grid: projsync::download, then map.clear()

   Abstracted: keys (one pair of CRS); what a build reads is the number of installed grids.

   SeesGrid  a request that starts after a download was answered uses its grid

   Bounds: 2 request threads with 2 requests each, 2 downloads. *)
EXTENDS Naturals, TLC
CONSTANTS Threads, Requests, Downloads,
  ClearMap,        \* download_grid empties the map
  ClearLast,       \* ... once the grid is installed
  Fix_Generation   \* insert only when no download emptied the map since the lookup
VARIABLES map, gen, grids, acked, dpc, pc, seen, built, floor, left, stale
vars == <<map, gen, grids, acked, dpc, pc, seen, built, floor, left, stale>>
None == 9
Init == /\ map = None /\ gen = 0 /\ grids = 0 /\ acked = 0 /\ dpc = "idle" /\ stale = FALSE
        /\ pc = [t \in Threads |-> "idle"] /\ seen = [t \in Threads |-> 0]
        /\ built = [t \in Threads |-> 0] /\ floor = [t \in Threads |-> 0]
        /\ left = [t \in Threads |-> Requests]
Lookup(t) ==
  /\ pc[t] = "idle" /\ left[t] > 0 /\ left' = [left EXCEPT ![t] = @ - 1]
  /\ IF map # None THEN stale' = (stale \/ map < acked) /\ UNCHANGED <<pc, seen, floor>>
     ELSE /\ pc' = [pc EXCEPT ![t] = "build"] /\ seen' = [seen EXCEPT ![t] = gen]
          /\ floor' = [floor EXCEPT ![t] = acked] /\ UNCHANGED stale
  /\ UNCHANGED <<map, gen, grids, acked, dpc, built>>
Build(t) == /\ pc[t] = "build" /\ pc' = [pc EXCEPT ![t] = "insert"]
            /\ built' = [built EXCEPT ![t] = grids]
            /\ UNCHANGED <<map, gen, grids, acked, dpc, seen, floor, left, stale>>
Insert(t) == /\ pc[t] = "insert" /\ pc' = [pc EXCEPT ![t] = "idle"]
             /\ map' = IF Fix_Generation /\ gen # seen[t] THEN map ELSE built[t]
             /\ stale' = (stale \/ built[t] < floor[t])
             /\ UNCHANGED <<gen, grids, acked, dpc, seen, built, floor, left>>
D(from, to) == dpc = from /\ dpc' = to /\ UNCHANGED <<pc, seen, built, floor, left, stale>>
Install(from, to) == D(from, to) /\ grids' = grids + 1 /\ UNCHANGED <<map, gen, acked>>
Clear(from, to) == /\ D(from, to) /\ map' = (IF ClearMap THEN None ELSE map)
                   /\ gen' = gen + 1 /\ UNCHANGED <<grids, acked>>
Download == \/ grids < Downloads /\ IF ClearLast THEN Install("idle", "two") ELSE Clear("idle", "two")
            \/ IF ClearLast THEN Clear("two", "ack") ELSE Install("two", "ack")
            \/ D("ack", "idle") /\ acked' = grids /\ UNCHANGED <<map, gen, grids>>
Done == /\ \A t \in Threads : pc[t] = "idle" /\ left[t] = 0
        /\ dpc = "idle" /\ grids = Downloads /\ UNCHANGED vars
Next == Done \/ Download \/ \E t \in Threads : Lookup(t) \/ Build(t) \/ Insert(t)
Spec == Init /\ [][Next]_vars
SeesGrid == ~stale
=============================================================================
