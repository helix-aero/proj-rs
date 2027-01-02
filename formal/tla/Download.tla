------------------------------ MODULE Download ------------------------------
(* Code: src/network_download.rs (is_download_needed, download, write_download, put_in_place),
   src/network_cache.rs (forget_download, set_download_properties) and src/projsync.rs
   (is_download_needed, download).
   Processes download one file into one directory while the server replaces it. A directory entry
   names an inode, so that a rename moves the file another process still writes.

   Need       is_download_needed: the file is there and its record is current
   Create     create_for_write / fs::write opens the temporary file (truncates one that exists)
   Piece      copy_pieces: one ranged reply, appended (projsync reads one reply and writes it)
   Remove     remove_file of the installed file
   Rename     rename_file of the temporary file
   Record     set_download_properties, in cache.db
   Crash      the process dies between two steps

   Abstracted: progress and TTL (the record is current when it has the version now served);
   I/O errors other than a short reply and a temporary file that is gone.

   Whole         the installed file is never a part of a file
   OneVersion    its pieces are of one version
   Kept          a file that was installed stays there
   RecordHonest  with nothing running, a record that is current describes the installed file

   Bounds: 2 processes, 2 downloads in all plus the file already there, 2 pieces, 2 versions,
   1 crash. *)
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Procs,
  TempFile,          \* the bytes go to a temporary file first
  ShortCheck,        \* a short reply stops the download
  RecordLast,        \* the record is stored after the rename
  UniqueTemp,    \* the temporary name is the process's own (network_download.rs has it)
  RenameOver,    \* the rename replaces the installed file, without removing it first
  PieceVersion,  \* a piece of another version than the first stops the download
  RecordLock     \* under one file lock: the old record goes (Forget), rename, new record
VARIABLES server, dir, data, record, pc, first, inode, n, crashed, installed, lock
vars == <<server, dir, data, record, pc, first, inode, n, crashed, installed, lock>>

(* Names: "dest" and the temporary names. Inode 0 is no file, 1 the file of version 1 at the start. *)
Temp(p) == IF ~TempFile THEN "dest" ELSE IF UniqueTemp THEN p ELSE "temp"
Names == {"dest", "temp"} \cup Procs
Inodes == 1..(1 + Cardinality(Procs))
Init == /\ server = 1 /\ record \in {0, 1} /\ data = [i \in Inodes |-> IF i = 1 THEN <<1, 1>> ELSE <<>>]
        /\ dir \in {[x \in Names |-> 0], [x \in Names |-> IF x = "dest" THEN 1 ELSE 0]}
        /\ record = dir["dest"]
        /\ pc = [p \in Procs |-> "need"] /\ first = [p \in Procs |-> 0]
        /\ inode = [p \in Procs |-> 0] /\ n = 1 /\ crashed = FALSE
        /\ installed = (record = 1) /\ lock = "none"
Go(p, l) == pc' = [pc EXCEPT ![p] = l]

Need(p) == /\ pc[p] = "need"
           /\ Go(p, IF dir["dest"] # 0 /\ record = server THEN "done" ELSE "create")
           /\ UNCHANGED <<server, dir, data, record, first, inode, n, crashed, installed, lock>>
Create(p) ==
  LET t == Temp(p)  i == IF dir[t] # 0 THEN dir[t] ELSE n + 1 IN
  /\ pc[p] = "create" /\ Go(p, "piece") /\ inode' = [inode EXCEPT ![p] = i]
  /\ n' = (IF dir[t] # 0 THEN n ELSE n + 1)
  /\ dir' = [dir EXCEPT ![t] = i] /\ data' = [data EXCEPT ![i] = <<>>]
  /\ UNCHANGED <<server, record, first, crashed, installed, lock>>

Stop(p) == /\ Go(p, "done") /\ dir' = [dir EXCEPT ![Temp(p)] = 0]
Install == IF RenameOver THEN "rename" ELSE "remove"
AfterWrite == IF RecordLock THEN "forget" ELSE IF RecordLast THEN Install ELSE "record"
(* A writer has its own offset: two of them on one inode write over each other. 0 is a hole or a
   short piece. *)
At(d, k) == IF Len(d) >= k THEN d[k] ELSE 0
Piece(p) ==
  /\ pc[p] \in {"piece", "piece2"}
  /\ \/ /\ PieceVersion /\ pc[p] = "piece2" /\ server # first[p]
        /\ Stop(p) /\ UNCHANGED <<data, first>>
     \/ /\ ShortCheck /\ Stop(p) /\ UNCHANGED <<data, first>>
     \/ \E v \in IF ShortCheck THEN {server} ELSE {server, 0} :
          /\ ~(PieceVersion /\ pc[p] = "piece2" /\ server # first[p])
          /\ data' = [data EXCEPT ![inode[p]] =
                IF pc[p] = "piece" THEN <<v>> \o SubSeq(@, 2, Len(@)) ELSE <<At(@, 1), v>>]
          /\ first' = [first EXCEPT ![p] = IF pc[p] = "piece" THEN server ELSE @]
          /\ Go(p, IF pc[p] = "piece" THEN "piece2" ELSE IF TempFile THEN AfterWrite ELSE "record")
          /\ UNCHANGED dir
  /\ UNCHANGED <<server, record, inode, n, crashed, installed, lock>>

Mine(p) == RecordLock => lock \in {"none", p}
Lock(p) == lock' = IF RecordLock THEN p ELSE lock
Forget(p) == /\ pc[p] = "forget" /\ Mine(p) /\ Lock(p) /\ record' = 0
             /\ Go(p, IF RecordLast THEN Install ELSE "record")
             /\ UNCHANGED <<server, dir, data, first, inode, n, crashed, installed>>
Remove(p) == /\ pc[p] = "remove" /\ Mine(p) /\ Lock(p) /\ Go(p, "rename")
             /\ dir' = [dir EXCEPT !["dest"] = 0]
             /\ UNCHANGED <<server, data, record, first, inode, n, crashed, installed>>
Rename(p) ==
  /\ pc[p] = "rename" /\ Mine(p)
  /\ IF dir[Temp(p)] = 0 THEN Go(p, "done") /\ lock' = "none" /\ UNCHANGED <<dir, installed>>
     ELSE /\ dir' = [dir EXCEPT !["dest"] = dir[Temp(p)], ![Temp(p)] = 0] /\ installed' = TRUE
          /\ IF RecordLast THEN Go(p, "record") /\ Lock(p) ELSE Go(p, "done") /\ lock' = "none"
  /\ UNCHANGED <<server, data, record, first, inode, n, crashed>>
Record(p) == /\ pc[p] = "record" /\ Mine(p) /\ record' = first[p]
             /\ IF RecordLast THEN Go(p, "done") /\ lock' = "none"
                ELSE Go(p, Install) /\ Lock(p)
             /\ UNCHANGED <<server, dir, data, first, inode, n, crashed, installed>>
Crash(p) == /\ pc[p] \notin {"need", "done"} /\ ~crashed /\ crashed' = TRUE /\ Go(p, "done")
            /\ lock' = IF lock = p THEN "none" ELSE lock
            /\ UNCHANGED <<server, dir, data, record, first, inode, n, installed>>
Replace == /\ server = 1 /\ server' = 2
           /\ UNCHANGED <<dir, data, record, pc, first, inode, n, crashed, installed, lock>>

Quiet == \A p \in Procs : pc[p] = "done"
Done == Quiet /\ UNCHANGED vars
Next == Done \/ Replace \/ \E p \in Procs :
  Need(p) \/ Create(p) \/ Piece(p) \/ Forget(p) \/ Remove(p) \/ Rename(p) \/ Record(p) \/ Crash(p)
Spec == Init /\ [][Next]_vars

File == data[dir["dest"]]
Whole == dir["dest"] # 0 => Len(File) = 2 /\ File[1] # 0 /\ File[2] # 0
OneVersion == dir["dest"] # 0 /\ Len(File) = 2 => 0 \in {File[1], File[2]} \/ File[1] = File[2]
Kept == installed => dir["dest"] # 0
RecordHonest == Quiet /\ dir["dest"] # 0 /\ record = server => File = <<record, record>>
=============================================================================
