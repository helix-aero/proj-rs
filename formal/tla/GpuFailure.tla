----------------------------- MODULE GpuFailure -----------------------------
(* Code: src/gpu/device.rs (Link::failed, GpuContext::session, Slot::send, Flight::receive, Drop
   for Session) and the loop of convert_array_gpu_in in src/gpu/array.rs.
   Sessions on several threads share one GpuContext: its pool of buffers, and the one place where
   the device reports an error that no scope catches.

   Take      GpuContext::session: the whole pool is taken, a slot kept or made, the rest dropped
   Send      Slot::send: the dispatch is accepted, or refused with an uncaptured error; the slot's
             output then keeps the values of an earlier block
   Finish    the device ends a dispatch
   Receive   Flight::receive: wait for the submission, then Link::failed
   Read      the mapped output is given to the caller as the converted points
   End       Drop for Session: slots that came back go to the pool

   Abstracted: precision, block sizes, the status word (it also keeps its earlier value when the
   dispatch did not run), errors of map_async, which the session sees by itself.

   RightValues   points taken from the GPU come from this session's dispatch
   OneSession    a slot serves one session at a time
   PoolIdle      a slot in the pool has no dispatch running

   Bounds: 2 threads, 2 sessions each, 1 block per session, 3 slots. *)
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Threads, Sessions,
  AskFailure,    \* receive asks the device for an error
  WaitDispatch,  \* receive waits for its submission
  TakePool,      \* the slots are moved out of the pool
  DropInFlight,  \* a slot still in flight after a failure is dropped, not pooled
  Fix_Sticky     \* an error is counted, not taken: every session open at that time sees it
VARIABLES pool, sink, pc, slot, ran, start, busy, wrong, left
vars == <<pool, sink, pc, slot, ran, start, busy, wrong, left>>

Slots == 1..(Cardinality(Threads) + 1)
Min(S) == CHOOSE x \in S : \A y \in S : x <= y
Init == /\ pool = {} /\ sink = 0 /\ pc = [t \in Threads |-> "idle"]
        /\ slot = [t \in Threads |-> 0] /\ ran = [t \in Threads |-> FALSE]
        /\ start = [t \in Threads |-> 0] /\ busy = {} /\ wrong = FALSE
        /\ left = [t \in Threads |-> Sessions]
Go(t, l) == pc' = [pc EXCEPT ![t] = l]
InUse == {slot[t] : t \in Threads} \ {0}

Take(t) ==
  LET made == Slots \ (InUse \cup pool \cup busy)
      s == IF pool # {} THEN Min(pool) ELSE Min(made)
  IN /\ pc[t] = "idle" /\ left[t] > 0 /\ (pool # {} \/ made # {}) /\ Go(t, "send")
     /\ left' = [left EXCEPT ![t] = @ - 1]
     /\ slot' = [slot EXCEPT ![t] = s] /\ pool' = (IF TakePool THEN {} ELSE pool)
     /\ start' = [start EXCEPT ![t] = sink]
     /\ UNCHANGED <<sink, ran, busy, wrong>>
Send(t) ==
  /\ pc[t] = "send" /\ Go(t, "receive")
  /\ \/ ran' = [ran EXCEPT ![t] = TRUE] /\ busy' = busy \cup {slot[t]} /\ UNCHANGED sink
     \/ /\ ran' = [ran EXCEPT ![t] = FALSE] /\ UNCHANGED busy
        /\ sink' = IF Fix_Sticky THEN sink + 1 ELSE 1
  /\ UNCHANGED <<pool, slot, start, wrong, left>>
Finish(s) == /\ s \in busy /\ busy' = busy \ {s}
             /\ UNCHANGED <<pool, sink, pc, slot, ran, start, wrong, left>>
Failed(t) == AskFailure /\ IF Fix_Sticky THEN sink # start[t] ELSE sink # 0
Receive(t) ==
  /\ pc[t] = "receive" /\ (WaitDispatch => slot[t] \notin busy)
  /\ sink' = IF Fix_Sticky \/ ~AskFailure THEN sink ELSE 0
  /\ Go(t, IF Failed(t) THEN "cpu" ELSE "read")
  /\ UNCHANGED <<pool, slot, ran, start, busy, wrong, left>>
(* A failure can also come before the wait: the next block refused while this one runs. *)
GiveUp(t) == /\ pc[t] = "receive" /\ Go(t, "cpu")
             /\ UNCHANGED <<pool, sink, slot, ran, start, busy, wrong, left>>
End(t, back) == /\ Go(t, "idle") /\ slot' = [slot EXCEPT ![t] = 0]
                /\ pool' = (IF back THEN pool \cup {slot[t]} ELSE pool)
                /\ ran' = [ran EXCEPT ![t] = FALSE] /\ start' = [start EXCEPT ![t] = 0]
Read(t) == /\ pc[t] = "read" /\ End(t, TRUE)
           /\ wrong' = (wrong \/ ~ran[t] \/ slot[t] \in busy)
           /\ UNCHANGED <<sink, busy, left>>
Cpu(t) == /\ pc[t] = "cpu" /\ End(t, ~DropInFlight) /\ UNCHANGED <<sink, busy, wrong, left>>

Done == (\A t \in Threads : pc[t] = "idle" /\ left[t] = 0) /\ busy = {} /\ UNCHANGED vars
Next == Done \/ (\E s \in Slots : Finish(s)) \/ \E t \in Threads :
  Take(t) \/ Send(t) \/ Receive(t) \/ GiveUp(t) \/ Read(t) \/ Cpu(t)
Spec == Init /\ [][Next]_vars
Sym == Permutations(Threads)

RightValues == ~wrong
OneSession == \A t, u \in Threads : t # u /\ slot[t] # 0 => slot[t] # slot[u]
PoolIdle == pool \cap busy = {}
=============================================================================
