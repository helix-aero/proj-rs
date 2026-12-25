----------------------------- MODULE ConnLocks -----------------------------
(* Code: src/projdb.rs (with_db, HELD, Session, take_spare, give_back, shared_read_only) and the
   connections of DatabaseContext in src/iso19111/factory.rs (lock, lock_for_write,
   flush_statements).
   Each thread has one shared read-only connection behind a Mutex that is not re-entrant. A context
   keeps the connection of the thread that made it, and may be used by any thread.

   Enter / Leave   with_db: the shared connection, or a spare for a read nested in another
   QOwn            DatabaseContext::lock: `own` is locked, looked at and, when empty, released
   QShared / QEnd  ... then the shared connection is locked; the guard is dropped after the rows
   Flush           flush_statements: `own`, then try_lock of the shared connection
   Write           lock_for_write: `own` locked while the writable copy is made
   Session         projdb::session, and its guard dropped

   Abstracted: SQL; the connection of PROJ_AUX_DB, one Mutex for the process under the same HELD.

   Deadlock     no thread waits for ever (checked as TLC's deadlock)
   OneUser      a connection serves one read at a time
   SpareInSession  spares are kept only while a session is open

   Bounds: 2 threads, 2 contexts, 3 nested reads, 2 top-level calls per thread. *)
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Threads, Depth, Calls,
  HeldCheck,       \* a nested with_db takes a spare instead of the shared connection
  PopSpare,        \* take_spare removes the connection it gives
  SessionOnly,     \* give_back drops the connection outside a session
  BodyNoContext    \* rule for the code: the body of with_db never uses a DatabaseContext
VARIABLES shared, ownBy, own, stack, spares, session, pc, ctx, left
vars == <<shared, ownBy, own, stack, spares, session, pc, ctx, left>>

Nobody == 0
Conns == 1..(Depth + 1)   \* the nested connections of a thread, by number; "main" is the shared one
Init == /\ shared = [t \in Threads |-> Nobody]      \* who holds the shared connection of t
        /\ ownBy = [d \in Threads |-> Nobody]       \* who holds `own` of the context made by d
        /\ own = [d \in Threads |-> FALSE]          \* that context has its writable copy
        /\ stack = [t \in Threads |-> <<>>] /\ spares = [t \in Threads |-> {}]
        /\ session = [t \in Threads |-> FALSE] /\ pc = [t \in Threads |-> "run"]
        /\ ctx = [t \in Threads |-> 1] /\ left = [t \in Threads |-> Calls]
Go(t, l) == pc' = [pc EXCEPT ![t] = l]
Held(t) == stack[t] # <<>>
Top(t) == stack[t] = <<>>
Min(S) == CHOOSE x \in S : \A y \in S : x <= y
InUse(t) == {stack[t][i] : i \in 1..Len(stack[t])}
Spend(t) == IF Top(t) THEN left[t] > 0 /\ left' = [left EXCEPT ![t] = @ - 1] ELSE UNCHANGED left

(* The outer read waits for the Mutex; a nested one that takes it again waits for itself. *)
Enter(t) ==
  /\ pc[t] = "run" /\ Len(stack[t]) < Depth /\ Spend(t)
  /\ IF Held(t) /\ HeldCheck
     THEN LET c == IF spares[t] # {} THEN Min(spares[t]) ELSE Min(Conns \ InUse(t))
          IN /\ stack' = [stack EXCEPT ![t] = Append(@, c)] /\ UNCHANGED <<shared, pc>>
             /\ spares' = IF PopSpare THEN [spares EXCEPT ![t] = @ \ {c}] ELSE spares
     ELSE Go(t, "wait") /\ UNCHANGED <<stack, spares, shared>>
  /\ UNCHANGED <<ownBy, own, session, ctx>>
Take(t) == /\ pc[t] = "wait" /\ shared[t] = Nobody /\ shared' = [shared EXCEPT ![t] = t]
           /\ stack' = [stack EXCEPT ![t] = Append(@, 0)] /\ Go(t, "run")
           /\ UNCHANGED <<ownBy, own, spares, session, ctx, left>>
Leave(t) ==
  LET n == Len(stack[t])  c == stack[t][n] IN
  /\ pc[t] = "run" /\ Held(t) /\ stack' = [stack EXCEPT ![t] = SubSeq(@, 1, n - 1)]
  /\ IF c = 0 THEN shared' = [shared EXCEPT ![t] = Nobody] /\ UNCHANGED spares
     ELSE /\ UNCHANGED shared
          /\ spares' = IF session[t] \/ ~SessionOnly THEN [spares EXCEPT ![t] = @ \cup {c}] ELSE spares
  /\ UNCHANGED <<ownBy, own, session, pc, ctx, left>>

MayUseContext(t) == Top(t) \/ ~BodyNoContext
UseContext(t, d, first) ==
  /\ pc[t] = "run" /\ MayUseContext(t) /\ Spend(t) /\ ctx' = [ctx EXCEPT ![t] = d] /\ Go(t, first)
  /\ UNCHANGED <<shared, ownBy, own, stack, spares, session>>
QOwn(t) ==
  LET d == ctx[t] IN
  /\ pc[t] = "qown" /\ ownBy[d] = Nobody
  /\ IF own[d] THEN ownBy' = [ownBy EXCEPT ![d] = t] /\ Go(t, "qend")
     ELSE UNCHANGED ownBy /\ Go(t, "qshared")
  /\ UNCHANGED <<shared, own, stack, spares, session, ctx, left>>
QShared(t) == /\ pc[t] = "qshared" /\ shared[ctx[t]] = Nobody /\ Go(t, "qend")
              /\ shared' = [shared EXCEPT ![ctx[t]] = t]
              /\ UNCHANGED <<ownBy, own, stack, spares, session, ctx, left>>
QEnd(t) == LET d == ctx[t] IN
  /\ pc[t] = "qend" /\ Go(t, "run")
  /\ IF ownBy[d] = t THEN ownBy' = [ownBy EXCEPT ![d] = Nobody] /\ UNCHANGED shared
     ELSE shared' = [shared EXCEPT ![d] = Nobody] /\ UNCHANGED ownBy
  /\ UNCHANGED <<own, stack, spares, session, ctx, left>>
(* try_lock never waits: a flush is one step once it has `own`. *)
Flush(t) == /\ pc[t] = "flush" /\ ownBy[ctx[t]] = Nobody /\ Go(t, "run")
            /\ UNCHANGED <<shared, ownBy, own, stack, spares, session, ctx, left>>
Write(t) == /\ pc[t] = "write" /\ ownBy[ctx[t]] = Nobody /\ Go(t, "qend")
            /\ ownBy' = [ownBy EXCEPT ![ctx[t]] = t] /\ own' = [own EXCEPT ![ctx[t]] = TRUE]
            /\ UNCHANGED <<shared, stack, spares, session, ctx, left>>

Session(t) == /\ pc[t] = "run" /\ Top(t) /\ session' = [session EXCEPT ![t] = ~@]
              /\ spares' = IF session[t] THEN [spares EXCEPT ![t] = {}] ELSE spares
              /\ UNCHANGED <<shared, ownBy, own, stack, pc, ctx, left>>

Done == (\A t \in Threads : pc[t] = "run" /\ Top(t) /\ left[t] = 0) /\ UNCHANGED vars
Next == Done \/ \E t \in Threads :
  \/ Enter(t) \/ Take(t) \/ Leave(t) \/ QOwn(t) \/ QShared(t) \/ QEnd(t) \/ Flush(t) \/ Write(t)
  \/ (left[t] > 0 /\ Session(t))
  \/ \E d \in Threads, call \in {"qown", "flush", "write"} : UseContext(t, d, call)
Spec == Init /\ [][Next]_vars

OneUser == \A t \in Threads : /\ Cardinality(InUse(t)) = Len(stack[t])
                              /\ (0 \in InUse(t)) => shared[t] = t
SpareInSession == \A t \in Threads : spares[t] # {} => session[t]
=============================================================================
