import Std.Data.HashMap
import ProjModel.Text

/-!
# What the crate reads from the outside

Constants a proof knows nothing of. The oracle runs with the real files, the environment of its process, and
the answers of `proj.db` recorded by the Rust side (`PROJ_FORMAL_RECORD`).
-/

namespace ProjModel.Rs.World

private unsafe def run {β : Type} [Inhabited β] (x : IO β) : β :=
  match unsafeIO x with
  | .ok v => v
  | .error _ => default

private unsafe def filesImpl (path : String) : Option (Array Int) :=
  run do
    if ← System.FilePath.pathExists path then
      let b ← IO.FS.readBinFile path
      return some (b.data.map fun x => (x.toNat : Int))
    return none

private unsafe def isDirImpl (path : String) : Bool := run (System.FilePath.isDir path)
private unsafe def isFileImpl (path : String) : Bool :=
  run do return (← System.FilePath.pathExists path) && !(← System.FilePath.isDir path)
private unsafe def environmentImpl (name : String) : Option String := run (IO.getEnv name)

/-- The bytes of a file; `none` when there is none. -/
@[implemented_by filesImpl] opaque files (path : String) : Option (Array Int)
@[implemented_by isDirImpl] opaque isDir (path : String) : Bool
@[implemented_by isFileImpl] opaque isFile (path : String) : Bool
@[implemented_by environmentImpl] opaque environment (name : String) : Option String
/-- The time of the test. -/
opaque seconds : Int

abbrev Record := Std.HashMap String (Array (Array String))

initialize record : IO.Ref Record ← IO.mkRef {}

private unsafe def answerImpl (sql : String) (params : Array String) : Option (Array (Array String)) :=
  run do return (← record.get).get? (params.foldl (fun k p => k ++ "\x1f" ++ p) sql)

/-- The rows `proj.db` gives to a query; `none` when the record does not have it. -/
@[implemented_by answerImpl] opaque answer (sql : String) (params : Array String) : Option (Array (Array String))

end ProjModel.Rs.World
