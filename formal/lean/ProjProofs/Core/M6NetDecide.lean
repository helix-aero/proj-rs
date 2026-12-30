import ProjProofs.LemmasC
import ProjModel.Gen.network.s06

/-! # `network`: when a grid is asked from the network

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6NetDecide

open Gen.network LotC

variable {α : Type} [Num α]

/-- Nothing is asked from the network when it is off, nor for a file that is on the disk, nor for one that has no address. -/
theorem m6_decide_download (name : String) :
    ((context (α := α)).enabled = false → decide_download (α := α) name = none) ∧
    ((Gen.gridpath.resolve (α := α) name).isSome = true → decide_download (α := α) name = none) ∧
    (remote_url_in (context (α := α)) name = none → decide_download (α := α) name = none) ∧
    (∀ d, decide_download (α := α) name = some d → remote_url_in (context (α := α)) name = some d.url ∧
      (cache_file_name_for (α := α) d.url name).isSome = true) := by
  unfold decide_download
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun d h => ?_⟩
  · rw [ite_eq_left (.inl (by simp [h]))]
  · rw [ite_eq_left (.inr h)]
  · rw [h]; split <;> rfl
  · by_cases c : ¬ (context (α := α)).enabled = true ∨ (Gen.gridpath.resolve (α := α) name).isSome = true
    · rw [ite_eq_left c] at h; cases h
    · rw [ite_eq_right c] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.1 h
      have h := Option.some.inj h
      subst h
      exact ⟨hu, by rw [hf]; rfl⟩

/-- A path written as such is never looked for on the network; an address is asked as it is, and its copy has the name of
the address. -/
theorem m6_explicit (c : GridContext α) (name url : String) :
    (is_explicit_path (α := α) name = true → remote_url_in c name = none) ∧
    (is_http (α := α) name = true → build_url c name = name ∧ cache_file_name_for (α := α) url name = cache_file_name (α := α) url) := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · unfold remote_url_in; simp only [id_run, id_pure]; rw [ite_eq_left h]
  · unfold build_url; simp only [id_run, id_pure]; rw [ite_eq_left (.inl h)]
  · unfold cache_file_name_for; rw [ite_eq_left h]

/-- The file of the copies that is told is the one that is used, when the copies are on and there is a place for them. -/
theorem m6_cache_settings (c : GridContext α) (s : Gen.network_cache.Settings) (h : GridContext.chunk_cache c = some s) :
    GridContext.cache_settings c = s ∧ c.cache_enabled = true := by
  unfold GridContext.chunk_cache at h
  by_cases k : c.cache_enabled = true
  · rw [ite_eq_right (not_not.2 k)] at h
    refine ⟨?_, k⟩
    unfold GridContext.cache_settings GridContext.cache_directory
    cases p : c.cache_path with
    | some path => rw [p] at h; exact Option.some.inj h
    | none =>
      rw [p] at h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
      rw [hd]; exact Option.some.inj h
  · rw [ite_eq_left k] at h; cases h

/-- A context that is closed starts with the network off, tells that it is closed, and gives no directory of its own; the
paths it was given are the ones it has. -/
theorem m6_hermetic (p : Array String) (d : Option String) :
    GridContext.is_hermetic (GridContext.hermetic' (α := α) p d) = true ∧ (GridContext.hermetic' (α := α) p d).enabled = false ∧
      GridContext.writable_directory (GridContext.hermetic' (α := α) p none) = none ∧
      GridContext.added_search_paths (GridContext.hermetic' (α := α) p d) = p ∧ GridContext.network_possible (GridContext.hermetic' (α := α) p d) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Giving a directory then taking it away leaves none; giving callbacks opens the network; a path is added after the
others. -/
theorem m6_setters (c : GridContext α) (d : String) (b : Callbacks α) :
    GridContext.has_explicit_user_directory (GridContext.set_cache_dir c d) = true ∧
      GridContext.writable_directory (GridContext.set_cache_dir c d) = some d ∧
      GridContext.has_explicit_user_directory (GridContext.clear_cache_dir (GridContext.set_cache_dir c d)) = false ∧
      GridContext.network_possible (GridContext.set_callbacks c b) = true ∧
      GridContext.added_search_paths (GridContext.push_search_path c d) = (GridContext.added_search_paths c).push d ∧
      GridContext.ca_bundle' (GridContext.set_ca_bundle c d) = some d ∧ (GridContext.finder (GridContext.clear_file_finder c)).isNone = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A file is looked for with the functions of the caller when there are some, on the disk else. -/
theorem m6_is_file_with (a : Gen.file_api.FileApi α) (p : String) :
    is_file_with (some a) p = a.exists' p ∧ is_file_with (α := α) none p = Gen.outside.is_file (α := α) p := ⟨rfl, rfl⟩

/-- With the network off no remote grid is opened. -/
theorem m6_open_nothing (name : String) (f : String → Unit) (h : (context (α := α)).enabled = false) :
    open_remote_grid_with (α := α) name f = none := by
  unfold open_remote_grid_with
  rw [(m6_decide_download (α := α) name).1 h]; rfl

end ProjModel.M6NetDecide
