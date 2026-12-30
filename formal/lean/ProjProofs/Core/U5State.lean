import ProjProofs.LemmasC
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.grid_info.s01
import ProjModel.Gen.log_channel
import ProjModel.Gen.network.s02
import ProjModel.Gen.network_cache.s01

/-! # Flags of a thread, directories, records of the grids, clock -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5State

open LotC

variable {α : Type} [Num α]

/-! ## Flags set for the time of a call -/

open Gen.network in
/-- A call made under a setting of the thread runs with it on, answers what the call answers, and the setting is then the one from before: the context
of the grids, the grids left for later, the grids left for later at creation, the probe of an inverse. The plain name of the model runs the same call. -/
theorem u5_restore {T : Type} [Inhabited T] (ctx : GridContext α) (f : Option (GridContext α) → T) (g : Bool → T) :
    with_context_written ctx f = (f (some ctx), ACTIVE (α := α)) ∧
    with_deferred_grids_written (α := α) g = (g true, DEFER_GRIDS (α := α)) ∧
    with_grids_deferred_at_creation_written (α := α) g = (g true, DEFER_AT_CREATION (α := α)) ∧
    with_inverse_probe_written (α := α) g = (g true, INVERSE_PROBE (α := α)) ∧
    (with_context_written ctx f).1 = with_context ctx (fun _ => f (some ctx)) ∧
    (with_deferred_grids_written (α := α) g).1 = with_deferred_grids (α := α) (fun _ => g true) ∧
    (with_grids_deferred_at_creation_written (α := α) g).1 = with_grids_deferred_at_creation (α := α) (fun _ => g true) ∧
    (with_inverse_probe_written (α := α) g).1 = with_inverse_probe (α := α) (fun _ => g true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Gen.grid_info in
/-- The network is off, and the records are untouched, one level deeper for the time of the call, and the level is then the one from before. -/
theorem u5_levels {T : Type} [Inhabited T] (f : Int → T) :
    with_network_off_written (α := α) f = (f (SUSPENDED (α := α) + 1), SUSPENDED (α := α)) ∧
    with_records_untouched_written (α := α) f = (f (UNTOUCHED (α := α) + 1), UNTOUCHED (α := α)) ∧
    (with_network_off_written (α := α) f).1 = with_network_off (α := α) (fun _ => f (SUSPENDED (α := α) + 1)) ∧
    (with_records_untouched_written (α := α) f).1 = with_records_untouched (α := α) (fun _ => f (UNTOUCHED (α := α) + 1)) :=
  ⟨rfl, rfl, rfl, rfl⟩

open Gen.log_channel in
/-- Another sink takes the place of the one of the thread, which is given back: putting that one back leaves the channel as it was. -/
theorem u5_replace_log_sink (sink : Option LogSink) :
    replace_log_sink_written (α := α) sink = (SINK (α := α), sink) ∧
      (replace_log_sink_written (α := α) (replace_log_sink_written (α := α) sink).1).2 = SINK (α := α) := ⟨rfl, rfl⟩

/-! ## Directories -/

open Gen.datadir in
/-- The directory of the build is the variable `PROJ_RS_DATA_DIR` of the build, when it was set to something. -/
theorem u5_compiled_data_dir (d : String) :
    compiled_data_dir_written (α := α) = some d ↔ Gen.outside.built_with (α := α) "PROJ_RS_DATA_DIR" = some d ∧ d ≠ "" := by
  unfold compiled_data_dir_written
  rw [Option.filter_eq_some_iff]
  simp

open Gen.datadir in
/-- Whether the home can be written is asked of the system, on the two kinds of systems. -/
theorem u5_home_is_writable (path : String) :
    home_is_writable_written (α := α) path = Gen.outside.writable (α := α) path ∧
      home_is_writable_without_unix (α := α) path = Gen.outside.writable (α := α) path := ⟨rfl, rfl⟩

open Gen.datadir in
/-- The directory next to the module is given exactly when the module is known, by the path set, else as the running program, and a file or a directory
is there; it is the one computed from this path. -/
theorem u5_relative_share_proj (d : String) :
    relative_share_proj_written (α := α) = some d ↔ ∃ m, (MODULE (α := α)).or (Gen.outside.executable (α := α)) = some m ∧
      d = relative_share_proj_for (α := α) m (Os.current (α := α)) ∧ (Gen.outside.is_file (α := α) d = true ∨ Gen.outside.is_dir (α := α) d = true) := by
  have key : ∀ m : String, ((if ¬ ((Gen.outside.is_file (α := α) (relative_share_proj_for (α := α) m (Os.current (α := α))) ||
      Gen.outside.is_dir (α := α) (relative_share_proj_for (α := α) m (Os.current (α := α)))) = true) then none
      else some (relative_share_proj_for (α := α) m (Os.current (α := α)))) = some d) ↔
      d = relative_share_proj_for (α := α) m (Os.current (α := α)) ∧ (Gen.outside.is_file (α := α) d = true ∨ Gen.outside.is_dir (α := α) d = true) := by
    intro m
    split
    · next h =>
      rw [Bool.or_eq_true] at h
      constructor
      · intro k; cases k
      · rintro ⟨rfl, k⟩; exact absurd k h
    · next h =>
      rw [Bool.or_eq_true] at h
      constructor
      · intro k; cases k; exact ⟨rfl, not_not.1 h⟩
      · rintro ⟨rfl, _⟩; rfl
  unfold relative_share_proj_written
  rw [show MODULE (α := α) = none from rfl, Option.none_or]
  cases Gen.outside.executable (α := α) with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨m, h, _⟩; cases h
  | some m =>
    refine (key m).trans ⟨fun h => ⟨m, rfl, h⟩, ?_⟩
    rintro ⟨m', h, k⟩; cases h; exact k

/-! ## The records of the grids -/

open Gen.grid_info in
/-- Reading a record: the answer is the one kept under this very key, or nothing when there is none, and then the records stay as they are. A record
found goes to the end, the place of the last used, and the others keep their order: none is lost and none is added. -/
theorem u5_read_record (c : GridInfoCache) (key : GridKey) :
    ((c.read (α := α) key).1 = (c.entries.find? fun e => decide (e.1 = key)).map (·.2)) ∧
    ((c.read (α := α) key).1 = none → (c.read (α := α) key).2 = c.entries) ∧
    ∀ found, (c.read (α := α) key).1 = some found → ∃ before after, c.entries = before ++ #[(key, found)] ++ after ∧
      (∀ e ∈ before, e.1 ≠ key) ∧ (c.read (α := α) key).2 = before ++ after ++ #[(key, found)] := by
  have lk : c.lock (α := α) = c.entries := rfl
  unfold GridInfoCache.read
  simp only [id_run, id_pure, lk]
  cases h : c.entries.findIdx? (fun e => decide (e.1 = key)) with
  | none =>
    rw [Array.findIdx?_eq_none_iff] at h
    have : (c.entries.find? fun e => decide (e.1 = key)) = none := by
      rw [Array.find?_eq_none]; intro x hx; rw [h x hx]; simp
    simp [this]
  | some i =>
    rw [Array.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hi, h1, h2⟩ := h
    have h1 : (c.entries[i]).1 = key := by simpa using h1
    have cut : c.entries = c.entries.extract 0 i ++ #[(key, (c.entries[i]).2)] ++ c.entries.extract (i + 1) c.entries.size := by
      apply Array.toList_inj.1
      have e : (key, (c.entries[i]).2) = c.entries.toList[i]'(by simpa using hi) := by rw [← h1]; rfl
      simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, e]
      rw [List.append_assoc, List.singleton_append, List.take_of_length_le (l := c.entries.toList.drop (i + 1)) (by simp), List.getElem_cons_drop, List.take_append_drop]
    have front : ∀ e ∈ c.entries.extract 0 i, e.1 ≠ key := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem he
      rw [Array.size_extract] at hj
      have := h2 j (by omega)
      simpa using this
    have fnd : (c.entries.find? fun e => decide (e.1 = key)) = some (key, (c.entries[i]).2) := by
      refine (congrArg (Array.find? _) cut).trans ?_
      rw [Array.find?_append, Array.find?_append, Array.find?_eq_none.2 (fun e he => by simpa using front e he)]
      simp
    have at' : Rs.idx c.entries (Int.ofNat i) = (key, (c.entries[i]).2) := by
      rw [← h1]; simp [Rs.idx, Array.getD, hi]
    have rest : c.entries.eraseIdxIfInBounds (Int.ofNat i).toNat = c.entries.extract 0 i ++ c.entries.extract (i + 1) c.entries.size := by
      apply Array.toList_inj.1
      simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Array.toList_eraseIdxIfInBounds, Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      rw [List.take_of_length_le (l := c.entries.toList.drop (i + 1)) (by simp), List.eraseIdx_eq_take_drop_succ]
    have off : ¬ records_untouched (α := α) = true := by
      show ¬ decide ((0 : Int) > 0) = true
      decide
    simp only [Option.map_some, off, at', fnd, rest]
    refine ⟨rfl, fun h => (by cases h), fun found h => ?_⟩
    cases h
    exact ⟨_, _, cut, front, by simp⟩

end ProjModel.U5State
