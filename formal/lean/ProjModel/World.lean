import Std.Data.HashMap
import Std.Data.HashSet
import ProjModel.Text

/-!
# What the crate reads from the outside

Constants a proof knows nothing of. In the oracle they are read once, when the program starts: the environment,
the files of the directories of `PROJ_DATA`, and the rows of `proj.db` that `formal/oracle/answer.py` wrote to the
file `PROJ_FORMAL_RECORD` names. A query the record does not have is written on the error output, for the next run.
-/

namespace ProjModel.Rs.World

abbrev Record := Std.HashMap String (Array (Array String))

private def unescape (s : String) : String := Id.run do
  let mut out := ""
  let mut slash := false
  for c in s.toList do
    if slash then
      out := out.push (if c == 'n' then '\n' else if c == 't' then '\t' else c)
      slash := false
    else if c == '\\' then slash := true
    else out := out.push c
  return out

private def escape (s : String) : String :=
  ((s.replace "\\" "\\\\").replace "\n" "\\n").replace "\t" "\\t"

initialize variables : Std.HashMap String String ← do
  let out ← try IO.Process.output { cmd := "env", args := #["-0"] } catch _ => return {}
  return (out.stdout.splitOn "\x00").foldl (init := {}) fun m line =>
    match line.splitOn "=" with
    | name :: value@(_ :: _) => m.insert name ("=".intercalate value)
    | _ => m

/-- Bigger files are not grids. -/
private def tooBig : UInt64 := 50000000

initialize disk : Std.HashMap String ByteArray × Std.HashSet String ← do
  let mut files := {}
  let mut dirs := {}
  if variables.contains "PROJ_FORMAL_RECORD" then
    for root in ((variables.get? "PROJ_DATA").getD "").splitOn ":" do
      if root != "" && (← System.FilePath.isDir root) then
        dirs := dirs.insert root
        for path in ← System.FilePath.walkDir root do
          if ← path.isDir then dirs := dirs.insert path.toString
          else if (← path.metadata).byteSize < tooBig then
            files := files.insert path.toString (← IO.FS.readBinFile path)
  return (files, dirs)

initialize record : Record ← do
  let some path := variables.get? "PROJ_FORMAL_RECORD" | return {}
  unless ← System.FilePath.pathExists path do return {}
  let mut key := ""
  let mut rows : Array (Array String) := #[]
  let mut all : Record := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    match line.splitOn "\t" with
    | ["Q", k] =>
      if key != "" then all := all.insert key rows
      key := unescape k
      rows := #[]
    | "R" :: cells => rows := rows.push (cells.toArray.map unescape)
    | _ => pure ()
  if key != "" then all := all.insert key rows
  return all

/-- `a/./b` and `a//b` are `a/b`. -/
private def plain (path : String) : String :=
  let parts := path.splitOn "/"
  let kept := parts.drop 1 |>.filter fun p => p != "" && p != "."
  "/".intercalate (parts.take 1 ++ kept)

/-- The bytes of a file; `none` when there is none. -/
def files (path : String) : Option (Array Int) :=
  (disk.1.get? (plain path)).map fun b => b.data.map fun x => (x.toNat : Int)
def isDir (path : String) : Bool := disk.2.contains (plain path)
def isFile (path : String) : Bool := disk.1.contains (plain path)
def environment (name : String) : Option String := variables.get? name
/-- The vector unit of the processor: `avx512`, `avx2` or `neon`. -/
def hasUnit (name : String) : Bool := environment "PROJ_FORMAL_UNIT" == some name
/-- Whether a file can be written there. -/
opaque writable (path : String) : Bool
/-- The rows another database than `proj.db` gives to a query. -/
opaque answered (source sql : String) (params : Array String) : Option (Array (Array String))
/-- A name for a database given by its bytes. -/
opaque named (bytes : Array Int) : String
opaque hasVfs (name : String) : Bool
/-- What a deflate stream gives after the bytes `before`; `none` when its end is not there. -/
opaque inflated (stream before : Array Int) : Option (Array Int)
opaque addressOf (bytes : Array Int) : Int
opaque inode (path : String) : Int
/-- A variable of the environment the crate was built in. -/
opaque builtWith (name : String) : Option String
/-- The path of the running program. -/
opaque executable : Option String
/-- What the command was called with, its own name first. -/
opaque arguments : Array String
/-- The number of the process. -/
opaque process : Int
/-- Whether the chunk database at a path opens and gives its lock. -/
opaque cacheOpens (path : String) : Bool
/-- The names in a directory. -/
opaque entries (path : String) : Option (Array String)
/-- When a file was last written, in seconds since 1970. -/
opaque modified (path : String) : Option Int
/-- Whether a command starts. -/
opaque spawned (program : String) (args : Array String) : Bool
/-- What a stopwatch reads at its reading `count`, in milliseconds. -/
opaque elapsed (count : Int) : Int
/-- The time of the test. -/
opaque seconds : Int
/-- The nanoseconds of the clock within its second. -/
opaque nanoseconds : Int

/-- The rows `proj.db` gives to a query; `none` when the record does not have it. -/
def answer (sql : String) (params : Array String) : Option (Array (Array String)) :=
  let key := params.foldl (fun k p => k ++ "\x1f" ++ p) sql
  match record.get? key with
  | some rows => some rows
  | none => dbgTrace ("missed\t" ++ escape key) fun _ => none

end ProjModel.Rs.World
