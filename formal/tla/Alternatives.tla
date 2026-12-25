---------------------------- MODULE Alternatives ----------------------------
(* Code: src/iso19111/alternatives.rs (transform, save_state, restore_state) and has_inverse of
   src/proj_iso.rs. Threads that share a transformer share what proj_trans keeps between two
   points: the pending warning (`warn`) and the last candidate (`current`).
   One point has four candidates in PROJ's order: 1 lacks its grid, 2 and 3 refuse the point, 4
   serves it. The policy is BestPolicy::Warn.

   Begin          transform: `warn` decides whether candidate 1 may be chosen
   Try            suggest, `current`, and the candidate run on the point
   Fail / Fail2   a refusal: warn.swap(false), the warning logged by the one that took it
   Save / Restore has_inverse: the state is kept, a point is run without a log, the state comes back

   Abstracted: the boxes; `last_failure`, whose text may reach the log of another thread
   (accepted in docs/PORTING-transformer-sync.md); the grid-free fallback.

   WarnOnce      a transformer logs the missing-grid warning once
   SameAnswer    one point gets one answer, whatever the other points did before
   Answered      a point that a candidate serves is not refused

   Bounds: 2 converting threads with 2 points each, 1 probing thread. *)
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Threads, Probe, Points,
  Swap,                 \* the warning is taken by one atomic swap
  Exclude,              \* a candidate that refused is not tried again
  Fix_PrivateProbe,     \* has_inverse runs on a state of its own
  Fix_MissingUncounted  \* a candidate without its grid does not use up one of the three tries
VARIABLES warn, current, logged, pc, only, tried, retry, saw, saved, answers, left
vars == <<warn, current, logged, pc, only, tried, retry, saw, saved, answers, left>>

All == Threads \cup {Probe}
Min(S) == CHOOSE x \in S : \A y \in S : x <= y
Init == /\ warn = TRUE /\ current = 0 /\ logged = 0
        /\ pc = [t \in All |-> "idle"] /\ only = [t \in All |-> FALSE]
        /\ tried = [t \in All |-> {}] /\ retry = [t \in All |-> 0] /\ saw = [t \in All |-> FALSE]
        /\ saved = [warn |-> TRUE, current |-> 0] /\ answers = {}
        /\ left = [t \in All |-> IF t = Probe THEN 1 ELSE Points]
Go(t, l) == pc' = [pc EXCEPT ![t] = l]
Private(t) == t = Probe /\ Fix_PrivateProbe

Begin(t) ==
  /\ pc[t] = "idle" /\ left[t] > 0 /\ left' = [left EXCEPT ![t] = @ - 1] /\ Go(t, "try")
  /\ saved' = IF t = Probe THEN [warn |-> warn, current |-> current] ELSE saved
  /\ only' = [only EXCEPT ![t] = ~warn] /\ tried' = [tried EXCEPT ![t] = {}]
  /\ retry' = [retry EXCEPT ![t] = 0]
  /\ UNCHANGED <<warn, current, logged, saw, answers>>

End(t, a) == IF t = Probe THEN Go(t, "restore") /\ UNCHANGED answers
             ELSE Go(t, "idle") /\ answers' = answers \cup {a}
Try(t) ==
  LET best == Min(((IF only[t] THEN 2 ELSE 1)..4) \ tried[t]) IN
  /\ pc[t] = "try" /\ current' = IF Private(t) THEN current ELSE best
  /\ IF best = 4 THEN End(t, "served") /\ UNCHANGED <<tried, retry>>
     ELSE /\ Go(t, "fail") /\ UNCHANGED answers
          /\ tried' = [tried EXCEPT ![t] = IF Exclude THEN @ \cup {best} ELSE @]
          /\ retry' = [retry EXCEPT ![t] = IF Fix_MissingUncounted /\ best = 1 THEN @ ELSE @ + 1]
  /\ UNCHANGED <<warn, logged, only, saw, saved, left>>

Next1(t) == IF retry[t] = 3 THEN End(t, "refused") ELSE Go(t, "try") /\ UNCHANGED answers
Log(t, w) == logged' = IF w /\ t # Probe THEN logged + 1 ELSE logged
Fail(t) ==
  /\ pc[t] = "fail" /\ only' = [only EXCEPT ![t] = TRUE]
  /\ IF Swap \/ Private(t)
     THEN /\ Log(t, warn) /\ warn' = (IF Private(t) THEN warn ELSE FALSE) /\ Next1(t) /\ UNCHANGED saw
     ELSE /\ saw' = [saw EXCEPT ![t] = warn] /\ Go(t, "fail2") /\ UNCHANGED <<warn, logged, answers>>
  /\ UNCHANGED <<current, tried, retry, saved, left>>
Fail2(t) == /\ pc[t] = "fail2" /\ Log(t, saw[t]) /\ warn' = FALSE /\ Next1(t)
            /\ UNCHANGED <<current, only, tried, retry, saw, saved, left>>

Restore == /\ pc[Probe] = "restore" /\ Go(Probe, "idle")
           /\ IF Fix_PrivateProbe THEN UNCHANGED <<warn, current>>
              ELSE warn' = saved.warn /\ current' = saved.current
           /\ UNCHANGED <<logged, only, tried, retry, saw, saved, answers, left>>

Done == (\A t \in All : pc[t] = "idle" /\ left[t] = 0) /\ UNCHANGED vars
Next == Done \/ Restore \/ \E t \in All : Begin(t) \/ Try(t) \/ Fail(t) \/ Fail2(t)
Spec == Init /\ [][Next]_vars

WarnOnce == logged <= 1
SameAnswer == Cardinality(answers) <= 1
Answered == "refused" \notin answers
=============================================================================
