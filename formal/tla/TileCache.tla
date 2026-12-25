----------------------------- MODULE TileCache -----------------------------
(* Code: src/projections/gridshift/tiles.rs (Samples::get, note_missing, with_tiles, passes,
   passes_watch, LazyIfd::load, Resident::admit).
   Threads that share a transformer share the decoded tiles of an image, within CHUNK_BUDGET.
   A point that finds a tile missing notes it, reads it, and runs again, at most MAX_PASSES times.

   Look      Samples::get on one tile of the point
   EndPass   passes: no tile missing is the answer, else the missing ones are read
   Read      LazyIfd::load: the tile is held already, or it is read from the file (no cell lock)
   Put       ... stored in its cell unless another thread did it first
   Admit     Resident::admit under the `resident` lock: which older tiles go
   Drop      ... their cells are emptied, one lock at a time

   Abstracted: every read succeeds; every tile is one unit of the budget; file changes (see Reload).

   Answered     a point whose tiles can all be read gets an answer
   Complete     an answer used every tile of the point
   OnceInOrder  a tile is in the eviction order once
   Tracked      a held tile is in the order, or in the hands of a thread storing or dropping it
   WithinBudget no more tiles than the budget, but for those being stored or dropped

   Bounds: 2 threads, 1 point each from a cache of 0 to 2 tiles, 3 tiles, budget of 2 tiles,
   3 passes. *)
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Threads, Tiles, Budget, MaxPass, Points,
  Rerun,       \* a pass with a missing tile is not an answer
  FirstKept,   \* load looks at the cell again before it stores
  Evict,       \* admit drops the oldest tiles past the budget
  EmptyCell,   \* load empties the cells of the tiles admit dropped
  Fix_Pin      \* a point keeps the tiles it has read until its answer
VARIABLES held, order, pc, need, look, used, missing, dropped, pass, pinned, result, left
vars == <<held, order, pc, need, look, used, missing, dropped, pass, pinned, result, left>>

Init == /\ order \in {<<>>, <<1>>, <<1, 2>>, <<2, 1>>, <<2, 3>>} /\ held = {order[i] : i \in 1..Len(order)}
        /\ pc = [t \in Threads |-> "idle"] /\ need = [t \in Threads |-> {}]
        /\ look = [t \in Threads |-> {}] /\ used = [t \in Threads |-> {}]
        /\ missing = [t \in Threads |-> {}] /\ dropped = [t \in Threads |-> {}]
        /\ pass = [t \in Threads |-> 0] /\ pinned = [t \in Threads |-> {}]
        /\ result = [t \in Threads |-> "none"] /\ left = [t \in Threads |-> Points]
Min(S) == CHOOSE x \in S : \A y \in S : x <= y
Go(t, l) == pc' = [pc EXCEPT ![t] = l]

Start(t, n) ==
  /\ pc[t] = "idle" /\ left[t] > 0 /\ Go(t, "look")
  /\ need' = [need EXCEPT ![t] = n] /\ look' = [look EXCEPT ![t] = n]
  /\ used' = [used EXCEPT ![t] = {}] /\ missing' = [missing EXCEPT ![t] = {}]
  /\ pass' = [pass EXCEPT ![t] = 1] /\ pinned' = [pinned EXCEPT ![t] = {}]
  /\ result' = [result EXCEPT ![t] = "none"] /\ left' = [left EXCEPT ![t] = @ - 1]
  /\ UNCHANGED <<held, order, dropped>>

Look(t) ==
  LET x == Min(look[t]) IN
  /\ pc[t] = "look" /\ look[t] # {} /\ look' = [look EXCEPT ![t] = @ \ {x}]
  /\ IF x \in held \cup pinned[t]
     THEN /\ used' = [used EXCEPT ![t] = @ \cup {x}] /\ UNCHANGED missing
          /\ pinned' = IF Fix_Pin THEN [pinned EXCEPT ![t] = @ \cup {x}] ELSE pinned
     ELSE missing' = [missing EXCEPT ![t] = @ \cup {x}] /\ UNCHANGED <<used, pinned>>
  /\ UNCHANGED <<held, order, pc, need, dropped, pass, result, left>>

EndPass(t) ==
  /\ pc[t] = "look" /\ look[t] = {}
  /\ IF missing[t] = {} \/ ~Rerun
     THEN result' = [result EXCEPT ![t] = "answer"] /\ Go(t, "idle")
     ELSE Go(t, "read") /\ UNCHANGED result
  /\ UNCHANGED <<held, order, need, look, used, missing, dropped, pass, pinned, left>>

(* All the missing tiles are read: the next pass, or the end of the passes. *)
Again(t) ==
  /\ pc[t] = "read" /\ missing[t] = {}
  /\ IF pass[t] = MaxPass
     THEN /\ result' = [result EXCEPT ![t] = "unavailable"] /\ Go(t, "idle")
          /\ UNCHANGED <<pass, look, used>>
     ELSE /\ pass' = [pass EXCEPT ![t] = @ + 1] /\ Go(t, "look") /\ UNCHANGED result
          /\ look' = [look EXCEPT ![t] = need[t]] /\ used' = [used EXCEPT ![t] = {}]
  /\ UNCHANGED <<held, order, need, missing, dropped, pinned, left>>

Next1(t) == missing' = [missing EXCEPT ![t] = @ \ {Min(@)}]
Read(t) ==
  LET x == Min(missing[t]) IN
  /\ pc[t] = "read" /\ missing[t] # {}
  /\ IF x \in held THEN Next1(t) /\ UNCHANGED <<pc, pinned>>
     ELSE /\ Go(t, "put") /\ UNCHANGED missing
          /\ pinned' = IF Fix_Pin THEN [pinned EXCEPT ![t] = @ \cup {x}] ELSE pinned
  /\ UNCHANGED <<held, order, need, look, used, dropped, pass, result, left>>
Put(t) ==
  LET x == Min(missing[t]) IN
  /\ pc[t] = "put"
  /\ IF FirstKept /\ x \in held THEN Next1(t) /\ Go(t, "read") /\ UNCHANGED held
     ELSE held' = held \cup {x} /\ Go(t, "admit") /\ UNCHANGED missing
  /\ UNCHANGED <<order, need, look, used, dropped, pass, pinned, result, left>>
Admit(t) ==
  LET grown == Append(order, Min(missing[t]))
      over == IF Evict /\ Len(grown) > Budget THEN Len(grown) - Budget ELSE 0
      n == IF over >= Len(grown) THEN Len(grown) - 1 ELSE over
  IN /\ pc[t] = "admit" /\ Go(t, "drop") /\ Next1(t)
     /\ order' = SubSeq(grown, n + 1, Len(grown))
     /\ dropped' = [dropped EXCEPT ![t] = {grown[i] : i \in 1..n}]
     /\ UNCHANGED <<held, need, look, used, pass, pinned, result, left>>
Drop(t) ==
  /\ pc[t] = "drop" /\ dropped' = [dropped EXCEPT ![t] = {}] /\ Go(t, "read")
  /\ held' = IF EmptyCell THEN held \ dropped[t] ELSE held
  /\ UNCHANGED <<order, need, look, used, missing, pass, pinned, result, left>>

Done == /\ \A t \in Threads : pc[t] = "idle" /\ left[t] = 0
        /\ UNCHANGED vars
Step(t) == Look(t) \/ EndPass(t) \/ Again(t) \/ Read(t) \/ Put(t) \/ Admit(t) \/ Drop(t)
Next == Done \/ \E t \in Threads : Step(t) \/ \E n \in SUBSET Tiles \ {{}} : Start(t, n)
Spec == Init /\ [][Next]_vars

Storing(t) == IF pc[t] = "admit" THEN {Min(missing[t])} ELSE {}
InHand == UNION {Storing(t) \cup dropped[t] : t \in Threads}
InOrder == {order[i] : i \in 1..Len(order)}
Answered == \A t \in Threads : result[t] # "unavailable"
Complete == \A t \in Threads : result[t] = "answer" => used[t] = need[t]
OnceInOrder == Cardinality(InOrder) = Len(order)
Tracked == held \subseteq InOrder \cup InHand
WithinBudget == Cardinality(held \ InHand) <= Budget
=============================================================================
