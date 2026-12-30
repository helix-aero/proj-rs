import ProjProofs.Core.M6NetContext
import ProjProofs.Core.M6Datadir
import ProjModel.Gen.network.s06
import ProjModel.Gen.gie
import ProjModel.Gen.math

/-! # `network`, `datadir`, `gie`: the context in force, what is set on it, and the search of a file by its name

These hold over any `Num`: no real number is involved. -/

namespace ProjModel.S3Network

open Gen.network

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {α : Type} [Num α]

/-! ## The context in force -/

theorem s3_not_suspended (c : GridContext α) : suspended (α := α) c = c := by
  unfold suspended
  simp [Gen.grid_info.network_suspended, Gen.grid_info.SUSPENDED]

/-- Where no context was set, the four ways to ask for one give the same: the one the environment and `proj.ini` describe. It has an
address to download from, no search path, no directory, no callback, no file function and no certificate of its own, and is not hermetic. -/
theorem s3_context :
    context (α := α) = GridContext.load ∧ default_context (α := α) = GridContext.load ∧
      active_or_environment (α := α) = GridContext.load ∧
      (GridContext.load (α := α)).endpoint ≠ "" ∧ (GridContext.load (α := α)).search_paths = #[] ∧
      (GridContext.load (α := α)).cache_dir = none ∧ (GridContext.load (α := α)).callbacks = none ∧
      (GridContext.load (α := α)).file_api = none ∧ (GridContext.load (α := α)).file_finder = none ∧
      (GridContext.load (α := α)).ca_bundle = none ∧ (GridContext.load (α := α)).hermetic = false := by
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := M6NetContext.m6_load_keeps (α := α) #[] none
  obtain ⟨c, k, -, e⟩ := M6NetContext.load_shape (α := α) #[] none
  refine ⟨s3_not_suspended _, rfl, s3_not_suspended _, M6NetContext.m6_load_endpoint _ _, k1, k2, k4, ?_, ?_, k5, k3⟩
  · unfold GridContext.load; rw [e]; exact k.file_api
  · unfold GridContext.load; rw [e]; exact k.file_finder

/-- Where no context was set, `PROJ_NETWORK`, when it has a value, alone says whether the network is on: it is on exactly for `on`, `yes` or `true`. -/
theorem s3_context_network (v : String) (h : nonempty_env (α := α) "PROJ_NETWORK" = some v) :
    (context (α := α)).enabled = true ↔
      Rs.eqIgnoreCase v "on" = true ∨ Rs.eqIgnoreCase v "yes" = true ∨ Rs.eqIgnoreCase v "true" = true := by
  rw [s3_context.1]
  unfold GridContext.load
  rw [M6NetContext.m6_load_network _ _ v h]
  simp [truthy, or_assoc]

/-- Where no context was set there are no file functions; on any context, the ones set are the ones read, and nothing else moves. -/
theorem s3_file_api (c : GridContext α) (api : Gen.file_api.FileApi α) :
    file_api (α := α) = none ∧ (c.set_file_api api).file_api' = some api ∧
      { c.set_file_api api with file_api := c.file_api } = c ∧ (c.file_api' = none ↔ c.file_api = none) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · unfold Gen.network.file_api GridContext.file_api'
    rw [s3_context.1, s3_context.2.2.2.2.2.2.2.1]; rfl
  · unfold GridContext.file_api'; simp

/-- The file finder set is the one read, the last one wins, and nothing else moves. -/
theorem s3_file_finder (c : GridContext α) (f g : FileFinder) :
    (c.set_file_finder f).finder = some f ∧ (c.set_file_finder f).set_file_finder g = c.set_file_finder g ∧
      { c.set_file_finder f with file_finder := c.file_finder } = c := ⟨rfl, rfl, rfl⟩

/-- The certificates set are the ones read; setting them leaves the file finder, the file functions and the grids met as they are. -/
theorem s3_ca_bundle (c : GridContext α) (path : String) :
    (c.set_ca_bundle path).ca_bundle' = some path ∧ (c.set_ca_bundle path).finder = c.finder ∧
      (c.set_ca_bundle path).file_api' = c.file_api' ∧ (c.set_ca_bundle path).grid_info' = c.grid_info' := ⟨rfl, rfl, rfl, rfl⟩

/-- After a reset no grid is known any more, whatever its name, and nothing else of the context moves. -/
theorem s3_reset_grid_info (c : GridContext α) (key : Gen.grid_info.GridKey) :
    (c.reset_grid_info.grid_info').get (α := α) key = none ∧ { c.reset_grid_info with grid_info := c.grid_info } = c := by
  refine ⟨?_, rfl⟩
  have e : Gen.grid_info.GridInfoCache.lock (α := α) c.reset_grid_info.grid_info' = #[] := rfl
  unfold Gen.grid_info.GridInfoCache.get Gen.grid_info.GridInfoCache.read
  simp [e, Id.run]

/-- The callbacks given to a set of callbacks are the ones read. -/
theorem s3_imp (i : NetworkCallbacks α) : (Callbacks.new (α := α) i).imp' = i := rfl

/-! ## The names -/

/-- The search path where no context was set, for any environment: the directory of the user unless it is switched off, then
`PROJ_DATA` as it is written, joined by `:`, an empty one left out. Beside the program and at the build nothing is there in the model. -/
theorem s3_default_searchpath :
    default_searchpath (α := α) = Rs.join
      (((if Gen.datadir.skip_user_directory (α := α) = true then none else some (Gen.datadir.user_directory (α := α))).toArray ++
        (Gen.datadir.proj_data_env (α := α)).toArray).filter fun e => !e.isEmpty) ":" := by
  obtain ⟨h1, -, -, -, h2, h3, -, -, -, -, h4⟩ := s3_context (α := α)
  unfold default_searchpath
  rw [h1]
  generalize GridContext.load (α := α) = c at *
  unfold Gen.datadir.Lookup.of
  rw [if_neg (by simp [GridContext.is_hermetic, h4])]
  simp only [GridContext.has_explicit_user_directory, GridContext.cache_directory, GridContext.added_search_paths, h2, h3, h4,
    GridContext.writable_directory, Gen.datadir.relative_share_proj, Gen.datadir.compiled_data_dir]
  unfold Gen.datadir.Lookup.searchpath
  cases Gen.datadir.skip_user_directory (α := α) <;> cases Gen.datadir.proj_data_env (α := α) <;>
    simp [LotC.id_run, LotC.id_pure, Gen.datadir.LIST_SEPARATOR, List.filter_cons]
  · split <;> rfl

/-- The directory of the user is left out exactly when `PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY` is set to something: an empty value counts as none. -/
theorem s3_skip_user_directory :
    Gen.datadir.skip_user_directory (α := α) = true ↔
      ∃ v, Gen.outside.var_os (α := α) "PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY" = some v ∧ v ≠ "" := by
  unfold Gen.datadir.skip_user_directory
  cases Gen.outside.var_os (α := α) "PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY" <;> simp

/-- The program of the model is one for Linux, with no directory set when it was built and none found beside it; the home directory can be
written exactly when it is a directory of the disk. -/
theorem s3_datadir_build (home : String) :
    Gen.datadir.Os.current (α := α) = .Unix ∧ Gen.datadir.compiled_data_dir (α := α) = none ∧ Gen.datadir.relative_share_proj (α := α) = none ∧
      (Gen.datadir.home_is_writable (α := α) home = true ↔ Rs.World.isDir home = true) :=
  ⟨by simp [Gen.datadir.Os.current], rfl, rfl, Iff.rfl⟩

/-- What a test file runs with where no context was set, for any environment: the network as the context has it, and as directories of the
grids the one of the user unless it is switched off, then each one of `PROJ_DATA` in its order, without its quotes. -/
theorem s3_config_from_env :
    (Gen.gie.config_from_env (α := α)).network = (GridContext.load (α := α)).enabled ∧
      (Gen.gie.config_from_env (α := α)).grid_dirs =
        (if Gen.datadir.skip_user_directory (α := α) = true then #[] else #[Gen.datadir.user_directory (α := α)]) ++
          match Gen.datadir.proj_data_env (α := α) with
          | some list => (Gen.datadir.split_list (α := α) list).map fun dir => Gen.datadir.strip_quotes (α := α) dir
          | none => #[] := by
  obtain ⟨h1, -, -, -, h2, h3, -, -, -, -, h4⟩ := s3_context (α := α)
  refine ⟨by unfold Gen.gie.config_from_env; rw [h1], ?_⟩
  unfold Gen.gie.config_from_env
  dsimp only
  rw [h1]
  generalize GridContext.load (α := α) = c at *
  have e : Gen.datadir.Lookup.of (α := α) c =
      { home := Gen.outside.var_os (α := α) "HOME", finder := c.finder, search_paths := #[],
        user_dir := if Gen.datadir.skip_user_directory (α := α) = true then none else some (Gen.datadir.user_directory (α := α)),
        proj_data := Gen.datadir.proj_data_env (α := α), relative_share := none, compiled := none, hermetic := false } := by
    unfold Gen.datadir.Lookup.of
    rw [if_neg (by simp [GridContext.is_hermetic, h4])]
    simp only [GridContext.has_explicit_user_directory, GridContext.cache_directory, GridContext.added_search_paths, h2, h3, h4,
      GridContext.writable_directory, Gen.datadir.relative_share_proj, Gen.datadir.compiled_data_dir]
    cases Gen.datadir.skip_user_directory (α := α) <;> cases Gen.datadir.proj_data_env (α := α) <;> rfl
  rw [e, M6Datadir.m6_directories]
  cases Gen.datadir.skip_user_directory (α := α) <;> cases Gen.datadir.proj_data_env (α := α) <;> simp

/-- The report holds the counts and the notes of the run, the counts first, and nothing else. -/
theorem s3_run_text (text : String) (config : Gen.gie.Config) :
    ((Gen.gie.run_text (α := α) text config).counts, (Gen.gie.run_text (α := α) text config).notes) = Gen.gie.run_gie (α := α) text config := rfl

/-- Every answer of the search of a file: the place of the name itself, or, when it has none, the place of the other name of the grid, which
is then a different one, and never for a path, an address or `proj.db`. -/
theorem s3_find_file (name p : String) :
    find_file (α := α) name = some p ↔ Gen.gridpath.locate (α := α) name = some p ∨
      (Gen.gridpath.locate (α := α) name = none ∧ Gen.datadir.is_tilde_slash (α := α) name = false ∧
        Gen.datadir.is_rel_or_absolute_filename (α := α) name = false ∧ is_http (α := α) name = false ∧ name ≠ "proj.db" ∧
        ∃ other, (if Rs.contains name (Rs.pStr ".tif") = true then old_grid_filename (α := α) name else proj_grid_filename (α := α) name) = some other ∧
          other ≠ name ∧ Gen.gridpath.locate (α := α) other = some p) := by
  unfold find_file Gen.gridpath.resolve
  cases Gen.gridpath.locate (α := α) name with
  | some q => simp
  | none =>
    simp only [Option.none_or, reduceCtorEq, true_and, false_or]
    by_cases h : (((Gen.datadir.is_tilde_slash (α := α) name = true ∨ Gen.datadir.is_rel_or_absolute_filename (α := α) name = true) ∨
        is_http (α := α) name = true) ∨ name = "proj.db")
    · rw [if_pos h]
      constructor
      · intro e; cases e
      · rintro ⟨h1, h2, h3, h4, -⟩
        simp [h1, h2, h3, h4] at h
    · rw [if_neg h]
      simp only [not_or] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      simp only [Bool.eq_false_iff, h1, h2, h3, h4, ne_eq, not_false_eq_true, true_and]
      cases Rs.contains name (Rs.pStr ".tif") with
      | true =>
        cases old_grid_filename (α := α) name with
        | none => simp
        | some o => by_cases e : o = name <;> simp [e]
      | false =>
        cases proj_grid_filename (α := α) name with
        | none => simp
        | some o => by_cases e : o = name <;> simp [e]

/-! ## What is written, what is run -/

/-- Each is written as its own words after what is there, and writing never fails. -/
theorem s3_fmt (c : Callbacks α) (h : FileApiHandle α) (e : Gen.math.Phi2Error) (f : String) :
    c.fmt f = .ok (f ++ "Callbacks") ∧ h.fmt f = .ok (f ++ "FileApi") ∧
      e.fmt (α := α) f = .ok (f ++ "inverse isometric latitude did not converge") := ⟨rfl, rfl, rfl⟩

/-- Running something under a context or with a flag gives the answer of what is run, unchanged. -/
theorem s3_with {T : Type} [Inhabited T] (c : GridContext α) (body : Unit → T) :
    with_context c body = body () ∧ with_deferred_grids (α := α) body = body () ∧ with_grids_deferred_at_creation (α := α) body = body () ∧
      with_inverse_probe (α := α) body = body () ∧ with_candidate_grids (α := α) body = body () := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Outside of everything that sets them, the four flags of a thread are down. -/
theorem s3_flags :
    grids_may_be_deferred (α := α) = false ∧ grids_defer_at_creation (α := α) = false ∧ inverse_probe_only (α := α) = false ∧
      last_fetch_not_found (α := α) = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Without the feature `network`, no address answers. Callbacks that say nothing of their headers have none, and the ones of the crate are
among them. -/
theorem s3_no_answer (url name : String) (c : NetworkCallbacks α) (h : NetworkHandle) :
    http_get_validated (α := α) url = none ∧ c.header' h name = none ∧ (builtin_callbacks (α := α)).imp'.header h name = none :=
  ⟨rfl, rfl, rfl⟩

end ProjModel.S3Network
