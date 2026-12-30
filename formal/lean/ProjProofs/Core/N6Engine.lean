import ProjProofs.LemmasC
import ProjModel.Gen.engine.s16
import ProjModel.Gen.context.s04
import ProjModel.Gen.transform
import ProjModel.Gen.engine.s19

/-! # `engine`, `context`: definitions, their words and what is made of them

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Engine

open Gen.engine LotC

variable {α : Type} [Num α]

/-- What a definition tells of its parameters: each one was given, can be seen, and is the first of its key; no key comes
twice, and every key that `lookup` finds is there with the value it finds. -/
theorem n6_first_visible (p : Params) :
    (∀ it ∈ p.first_visible (α := α), it ∈ p.items ∧ it.visible = true ∧ p.lookup (α := α) it.key = some it) ∧
      (∀ k it, p.lookup (α := α) k = some it → it ∈ p.first_visible (α := α)) := by
  have shadow : ∀ (k : Nat) (it : Item), (Rs.slice p.items (0 : Int) (k : Int)).any (fun earlier => earlier.visible && decide (earlier.key = it.key)) = true ↔
      ∃ j < k, ∃ e, p.items[j]? = some e ∧ e.visible = true ∧ e.key = it.key := by
    intro k it
    rw [Array.any_eq_true']
    unfold Rs.slice
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨j, hj, hj'⟩ := Array.getElem_of_mem he
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hk : j < k := by simp at hj; omega
      refine ⟨j, hk, e, ?_, h.1, h.2⟩
      rw [Array.getElem_extract] at hj'
      have hs : j < p.items.size := by simp at hj; omega
      rw [Array.getElem?_eq_getElem hs]; simpa using hj'
    · rintro ⟨j, hj, e, he, h1, h2⟩
      have hs : j < p.items.size := by
        by_contra c; rw [Array.getElem?_eq_none (by omega)] at he; cases he
      rw [Array.getElem?_eq_getElem hs] at he
      refine ⟨e, ?_, by simp [h1, h2]⟩
      cases he
      exact Array.mem_extract_iff_getElem.2 ⟨j, by simp; omega, by simp⟩
  have mem : ∀ it, it ∈ p.first_visible (α := α) ↔ ∃ i : Nat, p.items[i]? = some it ∧ it.visible = true ∧
      ¬ ∃ j < i, ∃ e, p.items[j]? = some e ∧ e.visible = true ∧ e.key = it.key := by
    intro it
    unfold Params.first_visible
    simp only [Array.mem_filterMap, Array.mem_mapIdx, Prod.exists]
    constructor
    · rintro ⟨i, x, ⟨k, hk, e⟩, h⟩
      cases e
      split at h
      · next c =>
        cases h
        rw [Bool.and_eq_true, Bool.not_eq_true'] at c
        refine ⟨k, by simp [hk], c.1, fun q => ?_⟩
        rw [← shadow] at q
        rw [q] at c; cases c.2
      · cases h
    · rintro ⟨i, hi, hv, hn⟩
      have hs : i < p.items.size := by
        by_contra c; rw [Array.getElem?_eq_none (by omega)] at hi; cases hi
      rw [Array.getElem?_eq_getElem hs] at hi
      cases hi
      refine ⟨(i : Int), p.items[i], ⟨i, hs, rfl⟩, ?_⟩
      rw [← shadow] at hn
      rw [Bool.not_eq_true] at hn
      rw [hn]; simp [hv]
  have look : ∀ k it, p.lookup (α := α) k = some it ↔ ∃ i : Nat, p.items[i]? = some it ∧ (it.visible = true ∧ it.key = k) ∧
      ¬ ∃ j < i, ∃ e, p.items[j]? = some e ∧ e.visible = true ∧ e.key = k := by
    intro k it
    unfold Params.lookup
    rw [Array.find?_eq_some_iff_getElem]
    constructor
    · rintro ⟨h, i, hi, e, hn⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨i, by rw [Array.getElem?_eq_getElem hi, e], h, ?_⟩
      rintro ⟨j, hj, e', he', h1, h2⟩
      have := hn j hj
      rw [Array.getElem?_eq_getElem (by omega)] at he'
      cases he'
      simp [h1, h2] at this
    · rintro ⟨i, hi, h, hn⟩
      have hs : i < p.items.size := by
        by_contra c; rw [Array.getElem?_eq_none (by omega)] at hi; cases hi
      rw [Array.getElem?_eq_getElem hs] at hi
      refine ⟨by simp [h.1, h.2], i, hs, Option.some.inj hi, fun j hj => ?_⟩
      by_contra c
      apply hn
      refine ⟨j, hj, p.items[j], by rw [Array.getElem?_eq_getElem], ?_⟩
      simpa using c
  constructor
  · intro it h
    obtain ⟨i, h1, h2, h3⟩ := (mem it).1 h
    have hs : i < p.items.size := by
      by_contra c; rw [Array.getElem?_eq_none (by omega)] at h1; cases h1
    refine ⟨?_, h2, (look _ _).2 ⟨i, h1, ⟨h2, rfl⟩, h3⟩⟩
    rw [Array.getElem?_eq_getElem hs] at h1
    cases h1; exact Array.getElem_mem hs
  · intro k it h
    obtain ⟨i, h1, ⟨h2, h4⟩, h3⟩ := (look _ _).1 h
    subst h4
    exact (mem it).2 ⟨i, h1, h2, h3⟩

/-- The parts of a pipeline are cut at the words `step`, and none of them is empty. -/
theorem n6_split_pipeline (d : String) : ∀ s ∈ split_pipeline (α := α) d, s ≠ "" := by
  unfold split_pipeline
  simp only [id_run, id_pure, id_bind]
  intro s hs
  rw [Array.mem_filter] at hs
  rintro rfl
  exact absurd hs.2 (by decide)

/-- A pair made of two EPSG codes is the operation made from the text of its pipeline, with the side that has its latitude
or its northing first. -/
theorem n6_crs_pipeline (s t : String) (p : CrsPipeline α) :
    CrsPipeline.create (α := α) s t = .ok p ↔ ∃ d, Gen.crs.epsg_pipeline (α := α) s t = .ok (d, p.lat_or_northing_first) ∧
      Operation.create (α := α) d = .ok p.operation := by
  unfold CrsPipeline.create
  constructor
  · intro h
    obtain ⟨⟨d, first⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨op, h2, h⟩ := bind_eq_ok h
    cases h
    exact ⟨d, h1, h2⟩
  · rintro ⟨d, h1, h2⟩
    rw [h1, except_bind_ok]
    dsimp only
    rw [h2, except_bind_ok]; rfl

/-- A step whose name, keys and frame are accepted keeps its keys checked: without the leave to keep unknown keys, a
definition with a key nobody reads gives no step. -/
theorem n6_finish_step (name : String) (p : Params) (f : Frame α) (s : Step α) (h : finish_step name p f .Refuse = .ok s) :
    check_keys (α := α) name p = .ok () := by
  unfold finish_step finish_step.once at h
  obtain ⟨inner, _, h⟩ := bind_eq_ok h
  rw [if_pos rfl] at h
  obtain ⟨u, h1, _⟩ := bind_eq_ok h
  exact h1

/-- The database of a context with a SQLite VFS is opened through it, and cannot have auxiliary databases: they are refused. -/
theorem n6_context_database (c : Gen.context.Context) :
    (∀ v, c.sqlite_vfs_name (α := α) = some v → c.settings.auxiliary.isEmpty = true →
      c.database (α := α) = Gen.iso19111.factory.DatabaseContext.open_with_vfs (α := α) (c.database_path (α := α)) v) ∧
    (∀ v, c.sqlite_vfs_name (α := α) = some v → c.settings.auxiliary.isEmpty = false → ∃ e, c.database (α := α) = .error e) ∧
    (c.sqlite_vfs_name (α := α) = none →
      c.database (α := α) = Gen.iso19111.factory.DatabaseContext.create_with_auxiliary (α := α) (c.database_path (α := α)) c.settings.auxiliary) := by
  unfold Gen.context.Context.database
  refine ⟨fun v h1 h2 => ?_, fun v h1 h2 => ?_, fun h1 => ?_⟩
  · simp only [h1, h2, if_true]
  · simp only [h1, h2, Bool.false_eq_true, if_false]; exact ⟨_, rfl⟩
  · simp only [h1]

/-- The number of an error of `Transform` is one of PROJ: never zero, in the range of the operations (1024), of the
transformations (2048) or of the others (4096). -/
theorem n6_error_codes (e : Gen.transform.TransformError) :
    (1024 ≤ e.code (α := α) ∧ e.code (α := α) ≤ 1029) ∨ (2048 ≤ e.code (α := α) ∧ e.code (α := α) ≤ 2055) ∨ (4096 ≤ e.code (α := α) ∧ e.code (α := α) ≤ 4099) := by
  unfold Gen.transform.TransformError.code Gen.proj.ProjCreateError.code Gen.proj.ProjError.code
  simp only [Gen.errno.PROJ_ERR_INVALID_OP, Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX, Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID, Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE, Gen.errno.PROJ_ERR_COORD_TRANSFM, Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN, Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD, Gen.errno.PROJ_ERR_OTHER, Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR]
  repeat' split
  all_goals omega

/-- What a step does in a pipeline when it has no stack of its own: the same as alone, and the stack is left as it is. -/
theorem n6_in_pipeline (s : Step α) (c : Coord α) (k : PipelineStack α) :
    s.forward_in_pipeline' c k = (s.forward c).map (fun x => (x, k)) ∧ s.inverse_in_pipeline' c k = (s.inverse c).map (fun x => (x, k)) := by
  constructor
  · unfold Step.forward_in_pipeline'
    cases s.forward c <;> rfl
  · unfold Step.inverse_in_pipeline'
    cases s.inverse c <;> rfl

end ProjModel.N6Engine
