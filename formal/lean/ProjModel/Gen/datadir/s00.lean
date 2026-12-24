-- Written by formal/extract from src/datadir.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.datadir.Os where
  | Windows
  | Apple
  | Unix
deriving Inhabited, Repr, DecidableEq
def Gen.datadir.Os.toIdx : Gen.datadir.Os → Int
  | .Windows => 0
  | .Apple => 1
  | .Unix => 2

def Gen.datadir.Os.current {α : Type} [Num α] : Gen.datadir.Os :=
  if false = true then Gen.datadir.Os.Windows else (if false = true then Gen.datadir.Os.Apple else Gen.datadir.Os.Unix)

def Gen.datadir.home_is_writable {α : Type} [Num α] (path : String) : Bool :=
  (Gen.outside.is_dir (α := α)) path

def Gen.datadir.user_directory_from {α : Type} [Num α] (os : Gen.datadir.Os) (env : (String → (Option String))) (writable : (String → Bool)) : String := Id.run do
  match (env "PROJ_USER_WRITABLE_DIRECTORY").filter (fun (dir : String) => !dir.isEmpty) with
  | some dir =>
    return dir
  | _ =>
    pure ()
  let mut t'1 : String := default
  match os with
  | Gen.datadir.Os.Windows =>
    t'1 := ((env "LOCALAPPDATA").or (env "TEMP")).getD "c:/users"
  | Gen.datadir.Os.Apple | Gen.datadir.Os.Unix =>
    match env "XDG_DATA_HOME" with
    | some xdg =>
      t'1 := xdg
    | none =>
      match (env "HOME").filter (fun (home : String) => writable home) with
      | some home =>
        let mut home := home
        home := Rs.pathJoin home (if os = Gen.datadir.Os.Apple then "/Library/Application Support" else "/.local/share")
        t'1 := home
      | none =>
        t'1 := "/tmp"
  let mut path := t'1
  path := Rs.pathJoin path "/proj"
  return path

def Gen.datadir.user_directory {α : Type} [Num α] : String :=
  (Gen.datadir.user_directory_from (α := α)) (Gen.datadir.Os.current (α := α)) (fun (key : String) => (Gen.outside.var_os (α := α)) key) (Gen.datadir.home_is_writable (α := α))

def Gen.datadir.is_dir_char {α : Type} [Num α] (next : (Option Int)) : Bool :=
  match next with | none | some 47 => true | some 92 => false | some _ => false

def Gen.datadir.is_rel_or_absolute_filename {α : Type} [Num α] (name : String) : Bool :=
  (let bytes := Rs.bytes name; let at' := fun (index : Int) => Rs.getO bytes index; ((((Gen.datadir.is_dir_char (α := α)) (at' (0 : Int))) || ((decide ((at' (0 : Int)) = (some (46 : Int)))) && ((Gen.datadir.is_dir_char (α := α)) (at' (1 : Int))))) || ((#[(46 : Int), (46 : Int)].toList.isPrefixOf bytes.toList) && ((Gen.datadir.is_dir_char (α := α)) (at' (2 : Int))))) || (((!bytes.isEmpty) && (decide ((at' (1 : Int)) = (some (58 : Int))))) && ((Gen.datadir.is_dir_char (α := α)) (at' (2 : Int)))))

def Gen.datadir.is_tilde_slash {α : Type} [Num α] (name : String) : Bool :=
  (let bytes := Rs.bytes name; (decide ((Rs.getO bytes 0) = (some (126 : Int)))) && ((Gen.datadir.is_dir_char (α := α)) (Rs.getO bytes (1 : Int))))

def Gen.datadir.DIR_CHAR {α : Type} [Num α] : Char :=
  if false = true then '\\' else '/'

def Gen.datadir.join {α : Type} [Num α] (dir : String) (name : String) : String := Id.run do
  let mut path := dir
  path := Rs.pathJoin path (String.singleton (Gen.datadir.DIR_CHAR (α := α) : Char))
  path := Rs.pathJoin path name
  return path

def Gen.datadir.LIST_SEPARATOR {α : Type} [Num α] : Char :=
  if false = true then ';' else ':'

def Gen.datadir.split_list {α : Type} [Num α] (list : String) : (Array String) :=
  (Rs.split list (Rs.pChar (Gen.datadir.LIST_SEPARATOR (α := α) : Char))).map (fun (x__ : String) => x__)

def Gen.datadir.strip_quotes {α : Type} [Num α] (entry : String) : String :=
  (let text := entry; (let t'1 := (Rs.stripPrefix text (Rs.pChar '"')).bind (fun (rest : String) => Rs.stripSuffix rest (Rs.pChar '"')); match t'1 with | some inner => (if ((Rs.slen text) ≥ (2 : Int)) then inner else (match t'1 with | _ => entry)) | _ => (match t'1 with | _ => entry)))

opaque Gen.datadir.compiled_data_dir {α : Type} [Num α] : (Option String)

def Gen.datadir.proj_data_env {α : Type} [Num α] : (Option String) :=
  (((Gen.outside.var_os (α := α)) "PROJ_DATA").or ((Gen.outside.var_os (α := α)) "PROJ_LIB")).filter (fun (value : String) => !value.isEmpty)

opaque Gen.datadir.relative_share_proj {α : Type} [Num α] : (Option String)

def Gen.datadir.skip_user_directory {α : Type} [Num α] : Bool :=
  (Option.map (fun (value : String) => !value.isEmpty) ((Gen.outside.var_os (α := α)) "PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY")).getD false

def Gen.datadir.MODULE {α : Type} [Num α] : (Option String) :=
  none

def Gen.datadir.RELATIVE_SHARE {α : Type} [Num α] : (Option (Option String)) :=
  none

def Gen.datadir.relative_share_proj_for {α : Type} [Num α] (module' : String) (os : Gen.datadir.Os) : String := Id.run do
  let windows := decide (os = Gen.datadir.Os.Windows)
  let separator := if windows = true then '\\' else '/'
  let mut out := module'
  if ¬ (windows = true) then
    out := Rs.replace out (Rs.pStr "/bin/../") "/"
    match Rs.stripPrefix out (Rs.pStr "./") with
    | some rest =>
      out := rest
    | _ =>
      pure ()
  let some position := Rs.rfind out (Rs.pChar separator)
    | return "../share/proj"
  out := if position < Rs.slen out then Rs.sliceStr out 0 position else out
  let some position'1 := Rs.rfind out (Rs.pChar separator)
    | return "share/proj"
  out := if position'1 < Rs.slen out then Rs.sliceStr out 0 position'1 else out
  out := out ++ "/share/proj"
  return out

opaque Gen.datadir.set_module_path {α : Type} [Num α] (a0 : String) : Unit

end ProjModel
