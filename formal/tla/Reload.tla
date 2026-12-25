------------------------------- MODULE Reload -------------------------------
(* Code: src/projections/gridshift/mod.rs (GridSets, with_reloads, MAX_RELOADS) and tiles.rs
   (passes_watch, LazyIfd::load, has_changed), over RemoteFile::has_changed.
   Threads that share a transformer read tiles of one grid while the server replaces its file.
   A set is one load of the grid: its header (tile offsets) and the tiles read since.

   Current   GridSets::current: the set in force, or a load when none is
   Look      one pass of the point over the tiles of its set (Samples::get)
   Load      LazyIfd::load of one missing tile: the reply is compared with the header's version, and
             bytes read at the offsets of another version may not decode
   EndLoads  passes_watch: a change is reported once the pass has read its tiles
   Reload    GridSets::reload under the write lock: the sets in force go first, a new one is loaded

   Abstracted: a load of a grid gives one version (see ChunkCache for when it does not); network
   failures; the thread that waits for the lock during a load.

   OneVersion   an answer comes from a header and tiles of one version of the file
   NotLost      a point does not fail because the file changed, unless MAX_RELOADS is used up
   Terminates   every point ends, even if the server never stops changing the file

   Bounds: 2 threads, 1 point each, 2 tiles, a file that goes back and forth between 2 versions,
   2 reloads. *)
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Threads, Tiles, MaxReloads,
  WatchChange,     \* passes_watch asks has_changed after its reads
  BoundReloads,    \* with_reloads stops after MAX_RELOADS
  Fix_KeepOut,     \* a tile read after a change does not enter the set
  Fix_ErrorChecks  \* a tile that cannot be read or decoded also asks has_changed
VARIABLES server, slot, sets, pc, my, vals, missing, round, result
vars == <<server, slot, sets, pc, my, vals, missing, round, result>>

(* One more set than threads: each may keep an old one while a new one is in force. *)
Ids == 1..(Cardinality(Threads) + 1)
None == 9
New(v) == [head |-> v, cells |-> [x \in Tiles |-> None], changed |-> FALSE]
Unused(m) == {i \in Ids : \A t \in Threads : m[t] # i}
Min(S) == CHOOSE x \in S : \A y \in S : x <= y

Init == /\ server = 0 /\ slot = 1 /\ sets = [i \in Ids |-> New(0)]
        /\ pc = [t \in Threads |-> "current"] /\ my = [t \in Threads |-> 0]
        /\ vals = [t \in Threads |-> {}] /\ missing = [t \in Threads |-> {}]
        /\ round = [t \in Threads |-> 0] /\ result = [t \in Threads |-> "none"]
Go(t, l) == pc' = [pc EXCEPT ![t] = l]

Current(t) ==
  /\ pc[t] = "current" /\ Go(t, "look") /\ my' = [my EXCEPT ![t] = slot]
  /\ UNCHANGED <<server, slot, sets, vals, missing, round, result>>

Look(t) ==
  LET s == sets[my[t]]
      gone == {x \in Tiles : s.cells[x] = None}
  IN /\ pc[t] = "look" /\ missing' = [missing EXCEPT ![t] = gone]
     /\ IF gone = {}
        THEN /\ vals' = [vals EXCEPT ![t] = {s.head} \cup {s.cells[x] : x \in Tiles}]
             /\ result' = [result EXCEPT ![t] = "answer"] /\ Go(t, "done")
        ELSE Go(t, "load") /\ UNCHANGED <<vals, result>>
     /\ UNCHANGED <<server, slot, sets, my, round>>

Fail(t) == result' = [result EXCEPT ![t] = "unavailable"] /\ Go(t, "done")
Load(t) ==
  LET i == my[t]  x == Min(missing[t])  s == sets[i]
      changed == s.changed \/ server # s.head
  IN /\ pc[t] = "load" /\ missing[t] # {}
     /\ \/ s.cells[x] # None /\ missing' = [missing EXCEPT ![t] = @ \ {x}]
           /\ UNCHANGED <<sets, pc, result>>
        \/ /\ s.cells[x] = None /\ missing' = [missing EXCEPT ![t] = @ \ {x}]
           /\ sets' = [sets EXCEPT ![i].changed = changed,
                ![i].cells[x] = IF Fix_KeepOut /\ changed THEN None ELSE server]
           /\ UNCHANGED <<pc, result>>
        \/ /\ s.cells[x] = None /\ server # s.head  \* it does not decode
           /\ sets' = [sets EXCEPT ![i].changed = changed]
           /\ IF Fix_ErrorChecks THEN Go(t, "reload") /\ UNCHANGED result ELSE Fail(t)
           /\ UNCHANGED missing
     /\ UNCHANGED <<server, slot, my, vals, round>>

EndLoads(t) ==
  /\ pc[t] = "load" /\ missing[t] = {}
  /\ Go(t, IF WatchChange /\ sets[my[t]].changed THEN "reload" ELSE "look")
  /\ UNCHANGED <<server, slot, sets, my, vals, missing, round, result>>

Reload(t) ==
  LET free == [my EXCEPT ![t] = 0]
      n == Min(Unused(free))
  IN /\ pc[t] = "reload"
     /\ slot' = n /\ sets' = [sets EXCEPT ![n] = New(server)] /\ my' = free
     /\ IF BoundReloads /\ round[t] + 1 = MaxReloads
        THEN Fail(t) /\ round' = [round EXCEPT ![t] = @ + 1]
        ELSE /\ round' = (IF BoundReloads THEN [round EXCEPT ![t] = @ + 1] ELSE round)
             /\ Go(t, "current") /\ UNCHANGED result
     /\ missing' = [missing EXCEPT ![t] = {}]
     /\ UNCHANGED <<server, vals>>

Replace == /\ server' = 1 - server
           /\ UNCHANGED <<slot, sets, pc, my, vals, missing, round, result>>
Step(t) == Current(t) \/ Look(t) \/ Load(t) \/ EndLoads(t) \/ Reload(t)
Next == Replace \/ \E t \in Threads : Step(t)
Spec == Init /\ [][Next]_vars /\ \A t \in Threads : WF_vars(Step(t))

OneVersion == \A t \in Threads : result[t] = "answer" => Cardinality(vals[t]) = 1
NotLost == \A t \in Threads : result[t] = "unavailable" => round[t] = MaxReloads
Terminates == \A t \in Threads : <>(pc[t] = "done")
=============================================================================
