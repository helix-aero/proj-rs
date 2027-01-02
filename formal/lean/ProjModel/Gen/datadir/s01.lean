-- Written by formal/extract from src/datadir.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.datadir.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.datadir.home_is_writable {α : Type} [Num α] (path : String) : Bool :=
  (Gen.outside.is_dir (α := α)) path

@[nospecialize] def Gen.datadir.user_directory {α : Type} [Num α] : String :=
  (Gen.datadir.user_directory_from (α := α)) (Gen.datadir.Os.current (α := α)) (fun (key : String) => (Gen.outside.var_os (α := α)) key) (Gen.datadir.home_is_writable (α := α))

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

@[nospecialize] def Gen.datadir.Lookup.find {α : Type} [Num α] (self : Gen.datadir.Lookup) (name : String) (exists' : (String → Bool)) : (Option String) := do
  let hit := fun (candidate : String) => if (exists' candidate) then some candidate else none
  if ((Gen.datadir.is_tilde_slash (α := α)) name) = true then
    let t'1 ← self.home
    return (← hit ((Gen.datadir.join (α := α)) t'1 name))
  if ((Gen.datadir.is_rel_or_absolute_filename (α := α)) name) = true then
    return (← hit name)
  match self.finder.bind (fun (finder : Gen.network.FileFinder) => finder.f0 name) with
  | some path =>
    return (← hit path)
  | _ =>
    pure ()
  if ¬ (self.search_paths.isEmpty = true) then
    return (← self.search_paths.findSome? (fun (dir : String) => hit ((Gen.datadir.join (α := α)) dir name)))
  match self.user_dir.bind (fun (dir : String) => hit ((Gen.datadir.join (α := α)) dir name)) with
  | some found =>
    return (← some found)
  | _ =>
    pure ()
  match self.proj_data with
  | some list =>
    return (← ((Gen.datadir.split_list (α := α)) list).findSome? (fun (dir : String) => hit ((Gen.datadir.join (α := α)) ((Gen.datadir.strip_quotes (α := α)) dir) name)))
  | _ =>
    pure ()
  match (self.relative_share.bind (fun (dir : String) => (Id.run do
          let mut path := dir
          path := path ++ "/"
          path := path ++ name
          return hit path))) with
  | some found =>
    return (← some found)
  | _ =>
    pure ()
  match self.compiled.bind (fun (dir : String) => hit ((Gen.datadir.join (α := α)) dir name)) with
  | some found =>
    return (← some found)
  | _ =>
    pure ()
  if self.hermetic = true then
    return (← none)
  hit name

@[nospecialize] def Gen.datadir.proj_data_env {α : Type} [Num α] : (Option String) :=
  (((Gen.outside.var_os (α := α)) "PROJ_DATA").or ((Gen.outside.var_os (α := α)) "PROJ_LIB")).filter (fun (value : String) => !value.isEmpty)

@[nospecialize] def Gen.datadir.skip_user_directory {α : Type} [Num α] : Bool :=
  (Option.map (fun (value : String) => !value.isEmpty) ((Gen.outside.var_os (α := α)) "PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY")).getD false

@[nospecialize] def Gen.datadir.Lookup.directories {α : Type} [Num α] (self : Gen.datadir.Lookup) : (Array String) := Id.run do
  if ¬ (self.search_paths.isEmpty = true) then
    return self.search_paths
  let mut dirs := self.user_dir.toArray
  match self.proj_data with
  | some list =>
    dirs := dirs ++ (((Gen.datadir.split_list (α := α)) list).map (fun (dir : String) => (Gen.datadir.strip_quotes (α := α)) dir))
  | _ =>
    dirs := dirs ++ self.relative_share.toArray
    dirs := dirs ++ self.compiled.toArray
  return dirs

@[nospecialize] def Gen.datadir.Lookup.searchpath {α : Type} [Num α] (self : Gen.datadir.Lookup) : String := Id.run do
  let mut t'1 : (Array String) := default
  if self.search_paths.isEmpty = true then
    let mut entries := self.user_dir.toArray.map (fun (dir : String) => dir)
    match self.proj_data with
    | some list =>
      entries := entries.push list
    | none =>
      entries := entries ++ (self.relative_share.toArray.map (fun (dir : String) => dir))
      entries := entries ++ (self.compiled.toArray.map (fun (dir : String) => dir))
    t'1 := entries
  else
    t'1 := self.search_paths.map (fun (dir : String) => dir)
  let entries := t'1
  return Rs.join ((entries.filter (fun (entry : String) => !entry.isEmpty)).map (fun (entry : String) => entry)) (String.singleton (Gen.datadir.LIST_SEPARATOR (α := α) : Char))

@[nospecialize] def Gen.datadir.compiled_data_dir_written {α : Type} [Num α] : (Option String) :=
  ((Gen.outside.built_with (α := α)) "PROJ_RS_DATA_DIR").filter (fun (dir : String) => !dir.isEmpty)

@[nospecialize] def Gen.datadir.home_is_writable_without_unix {α : Type} [Num α] (path : String) : Bool :=
  (Gen.outside.writable (α := α)) path

@[nospecialize] def Gen.datadir.home_is_writable_written {α : Type} [Num α] (path : String) : Bool :=
  (Gen.outside.writable (α := α)) path

@[nospecialize] def Gen.datadir.relative_share_proj_written {α : Type} [Num α] : (Option String) := do
  let mut t'1 : String := default
  match (Gen.datadir.MODULE (α := α) : (Option String)) with
  | some module' =>
    t'1 := module'
  | none =>
    let t'2 ← Gen.outside.executable (α := α)
    t'1 := t'2
  let module' := t'1
  let relative := (Gen.datadir.relative_share_proj_for (α := α)) module' (Gen.datadir.Os.current (α := α))
  if ¬ ((Gen.outside.is_file (α := α) relative || Gen.outside.is_dir (α := α) relative) = true) then
    return (← none)
  some relative

end ProjModel
