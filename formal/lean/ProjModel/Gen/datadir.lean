-- Written by formal/extract from src/datadir.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.network

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.datadir.Lookup where
  home : (Option String)
  finder : (Option Gen.network.FileFinder)
  search_paths : (Array String)
  user_dir : (Option String)
  proj_data : (Option String)
  relative_share : (Option String)
  compiled : (Option String)
  hermetic : Bool
deriving Inhabited

def Gen.datadir.MODULE {α : Type} [Num α] : (Option String) :=
  none

inductive Gen.datadir.Os where
  | Windows
  | Apple
  | Unix
deriving Inhabited, Repr, DecidableEq
def Gen.datadir.Os.toIdx : Gen.datadir.Os → Int
  | .Windows => 0
  | .Apple => 1
  | .Unix => 2

def Gen.datadir.RELATIVE_SHARE {α : Type} [Num α] : (Option (Option String)) :=
  none

def Gen.datadir.relative_share_proj_for {α : Type} [Num α] (module' : String) (os : Gen.datadir.Os) : String := Id.run do
  let windows := decide (os = Gen.datadir.Os.Windows)
  let separator := if windows = true then '\\' else '/'
  let mut out := module'
  if ¬ (windows = true) then
    out := Rs.replace out (Rs.pStr "/bin/../") "/"
    match Rs.stripPrefix out (Rs.pStr "./") with
    | .some rest =>
      out := rest
    | _ =>
      pure ()
  let .some position := Rs.rfind out (Rs.pChar separator)
    | return "../share/proj"
  out := if position < Rs.slen out then Rs.sliceStr out 0 position else out
  let .some position'1 := Rs.rfind out (Rs.pChar separator)
    | return "share/proj"
  out := if position'1 < Rs.slen out then Rs.sliceStr out 0 position'1 else out
  out := out ++ "/share/proj"
  return out

def Gen.datadir.strip_quotes {α : Type} [Num α] (entry : String) : String :=
  (let text := entry; (let t'1 := (Rs.stripPrefix text (Rs.pChar '"')).bind (fun (rest : String) => Rs.stripSuffix rest (Rs.pChar '"')); match t'1 with | .some inner => (if ((Rs.slen text) ≥ (2 : Int)) then inner else (match t'1 with | _ => entry)) | _ => (match t'1 with | _ => entry)))

def Gen.datadir.user_directory_from {α : Type} [Num α] (os : Gen.datadir.Os) (env : (String → (Option String))) (writable : (String → Bool)) : String := Id.run do
  match (env "PROJ_USER_WRITABLE_DIRECTORY").filter (fun (dir : String) => !dir.isEmpty) with
  | .some dir =>
    return dir
  | _ =>
    pure ()
  let mut t'1 : String := default
  match os with
  | Gen.datadir.Os.Windows =>
    t'1 := (((env "LOCALAPPDATA").or (env "TEMP")).getD "c:/users")
  | Gen.datadir.Os.Apple | Gen.datadir.Os.Unix =>
    match env "XDG_DATA_HOME" with
    | .some xdg =>
      t'1 := xdg
    | .none =>
      match (env "HOME").filter (fun (home : String) => writable home) with
      | .some home =>
        let mut home := home
        home := Rs.pathJoin home (if os = Gen.datadir.Os.Apple then "/Library/Application Support" else "/.local/share")
        t'1 := home
      | .none =>
        t'1 := "/tmp"
  let mut path := t'1
  path := Rs.pathJoin path "/proj"
  return path

end ProjModel
