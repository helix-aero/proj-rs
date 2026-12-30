---------------------------- MODULE ChunkCache ----------------------------
(* Code: src/network_chunks.rs (ChunkCache, RemoteFile), src/projections/gridshift/mod.rs (read_grid).
   Several RemoteFile of one builder read ONE url through the shared in-memory chunk cache, while the
   server replaces the file. Chunk 0 is the header: its version is the one the grid was opened with.

   Start/Hit   read_at: cache().get(url, index)
   Refetch     read_at, is_cut: the piece in the cache ends before the bytes asked for, and is asked for again
  Reply       fetch: callbacks open / read_range (no lock held), the bytes are of the version served
   Observe     observe: Content-Range, Last-Modified, ETag against ChunkCache::properties
   Store       fetch: cache().store
   Accept      read_whole + Source::Bytes: the buffer of a file read whole goes to the grid parser
   Reopen      GridSets::reload: a new RemoteFile replaces the old one

   Abstracted: chunk contents are the version they come from; request doubling, sizes, trim and
   cache.db (see DiskCache) are left out; other urls do not interact (forget_chunks is per url).

   NoSilentMix     bytes of another version than the header's are only returned once `changed` is set
   CacheCoherent   a cached chunk is of the version of the url's properties
   WholeOneVersion a file read whole holds one version

   Bounds: 2 files, 3 chunks, 3 versions. *)
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS Files, Chunks, MaxV,
  Compare,        \* observe compares the reply with known properties
  Forget,         \* forget_chunks on a change
  OwnCompare, \* the reply is also compared with the validators this file was opened with
  HitCheck,   \* a cache hit is checked against those validators
  StoreCheck, \* store only while the properties are those of the reply
  WholeCheck  \* read_whole refuses a buffer read across a change
VARIABLES server, props, chunks, pc, want, reply, own, opened, changed, seen, accepted
vars == <<server, props, chunks, pc, want, reply, own, opened, changed, seen, accepted>>

V0 == 0..MaxV
TypeOK == /\ server \in 1..MaxV /\ props \in V0 /\ chunks \in [Chunks -> V0]
          /\ pc \in [Files -> {"idle", "ask", "observe", "store"}] /\ want \in [Files -> Chunks]
          /\ reply \in [Files -> V0] /\ own \in [Files -> V0] /\ opened \in [Files -> V0]
          /\ changed \in [Files -> BOOLEAN] /\ seen \in [Files -> SUBSET (1..MaxV)]
          /\ accepted \in [Files -> BOOLEAN]

Init == /\ server = 1 /\ props = 0 /\ chunks = [c \in Chunks |-> 0]
        /\ pc = [f \in Files |-> "idle"] /\ want = [f \in Files |-> 0]
        /\ reply = [f \in Files |-> 0] /\ own = [f \in Files |-> 0]
        /\ opened = [f \in Files |-> 0] /\ changed = [f \in Files |-> FALSE]
        /\ seen = [f \in Files |-> {}] /\ accepted = [f \in Files |-> FALSE]

Deliver(f, c, v) ==
  /\ opened' = [opened EXCEPT ![f] = IF @ = 0 THEN v ELSE @]
  /\ seen' = [seen EXCEPT ![f] = @ \cup {v}]

(* The header comes first, then any chunk. *)
Start(f, c) ==
  /\ pc[f] = "idle" /\ ~accepted[f] /\ (opened[f] = 0) = (c = 0)
  /\ IF chunks[c] # 0
     THEN /\ Deliver(f, c, chunks[c])
          /\ own' = [own EXCEPT ![f] = IF @ = 0 THEN props ELSE @]
          /\ changed' = [changed EXCEPT ![f] = @ \/ (HitCheck /\ own[f] \notin {0, props})]
          /\ UNCHANGED <<pc, want>>
     ELSE /\ pc' = [pc EXCEPT ![f] = "ask"] /\ want' = [want EXCEPT ![f] = c]
          /\ UNCHANGED <<opened, seen, own, changed>>
  /\ UNCHANGED <<server, props, chunks, reply, accepted>>

(* `cached` compares the version first, as for a hit; the short piece itself is not used. *)
Refetch(f, c) ==
  /\ pc[f] = "idle" /\ ~accepted[f] /\ opened[f] # 0 /\ chunks[c] # 0
  /\ changed' = [changed EXCEPT ![f] = @ \/ (HitCheck /\ own[f] \notin {0, props})]
  /\ pc' = [pc EXCEPT ![f] = "ask"] /\ want' = [want EXCEPT ![f] = c]
  /\ UNCHANGED <<server, props, chunks, reply, own, opened, seen, accepted>>

Reply(f) ==
  /\ pc[f] = "ask" /\ pc' = [pc EXCEPT ![f] = "observe"]
  /\ reply' = [reply EXCEPT ![f] = server]
  /\ UNCHANGED <<server, props, chunks, want, own, opened, changed, seen, accepted>>

Observe(f) ==
  LET r == reply[f]
      differs == Compare /\ props \notin {0, r}
      mine == OwnCompare /\ own[f] \notin {0, r}
  IN /\ pc[f] = "observe" /\ pc' = [pc EXCEPT ![f] = "store"]
     /\ IF changed[f] THEN UNCHANGED <<props, chunks, changed, own>>
        ELSE /\ changed' = [changed EXCEPT ![f] =
                  IF OwnCompare THEN mine ELSE differs]
             /\ own' = [own EXCEPT ![f] = IF @ = 0 THEN r ELSE @]
             /\ props' = r
             /\ chunks' = IF differs /\ Forget THEN [c \in Chunks |-> 0] ELSE chunks
     /\ UNCHANGED <<server, want, reply, opened, seen, accepted>>

Store(f) ==
  /\ pc[f] = "store" /\ pc' = [pc EXCEPT ![f] = "idle"]
  /\ chunks' = IF StoreCheck /\ props # reply[f] THEN chunks
               ELSE [chunks EXCEPT ![want[f]] = reply[f]]
  /\ Deliver(f, want[f], reply[f])
  /\ UNCHANGED <<server, props, want, reply, own, changed, accepted>>

Accept(f) ==
  /\ pc[f] = "idle" /\ opened[f] # 0 /\ ~accepted[f]
  /\ WholeCheck => ~changed[f]
  /\ accepted' = [accepted EXCEPT ![f] = TRUE]
  /\ UNCHANGED <<server, props, chunks, pc, want, reply, own, opened, changed, seen>>

Reopen(f) ==
  /\ pc[f] = "idle" /\ opened[f] # 0
  /\ opened' = [opened EXCEPT ![f] = 0] /\ own' = [own EXCEPT ![f] = 0]
  /\ changed' = [changed EXCEPT ![f] = FALSE] /\ seen' = [seen EXCEPT ![f] = {}]
  /\ accepted' = [accepted EXCEPT ![f] = FALSE]
  /\ UNCHANGED <<server, props, chunks, pc, want, reply>>

Replace == /\ server < MaxV /\ server' = server + 1
           /\ UNCHANGED <<props, chunks, pc, want, reply, own, opened, changed, seen, accepted>>

Next == \/ Replace
        \/ \E f \in Files : \/ \E c \in Chunks : Start(f, c) \/ Refetch(f, c)
                            \/ Reply(f) \/ Observe(f) \/ Store(f) \/ Accept(f) \/ Reopen(f)
Spec == Init /\ [][Next]_vars
Sym == Permutations(Files)

NoSilentMix == \A f \in Files : changed[f] \/ seen[f] \subseteq {opened[f]}
CacheCoherent == \A c \in Chunks : chunks[c] \in {0, props}
WholeOneVersion == \A f \in Files : accepted[f] => Cardinality(seen[f]) = 1
============================================================================
