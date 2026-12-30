import ProjProofs.Iso.PickBest

/-! # `iso19111::select`: the best pipeline between two names, with or without a filter, a log or an authority -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.select

open LotC

private theorem map_ok {ε β γ : Type} {f : β → γ} {x : Except ε β} {r : γ} (h : Except.map f x = .ok r) : ∃ y, x = .ok y ∧ f y = r := by
  cases x with
  | error _ => cases h
  | ok y => cases h; exact ⟨y, rfl, rfl⟩

/-- **`best_pipeline_logged_with_authority` hands out only what it can answer for**: the answer is honest about one candidate of the
pair of CRS the two names give, that the filter keeps (`Chose`). -/
theorem n2_best_logged_with_authority (source target : String) (only : OnlyBest) (filter : CandidateFilter ℝ) (authority : String)
    (b : BestOperation ℝ) (log : PipelineLog)
    (h : best_pipeline_logged_with_authority source target only filter authority = .ok (b, log)) :
    Chose source target only filter ⟨b, log⟩ := by
  obtain ⟨c, hc, e⟩ := map_ok h
  cases e
  exact best_operation_filtered_spec source target only filter authority c hc

/-- The same without an authority. -/
theorem n2_best_logged (source target : String) (only : OnlyBest) (filter : CandidateFilter ℝ)
    (b : BestOperation ℝ) (log : PipelineLog) (h : best_pipeline_logged source target only filter = .ok (b, log)) :
    Chose source target only filter ⟨b, log⟩ :=
  n2_best_logged_with_authority source target only filter "" b log h

/-- The same without the log: some log goes with the answer. -/
theorem n2_best_filtered_with_authority (source target : String) (only : OnlyBest) (filter : CandidateFilter ℝ) (authority : String)
    (b : BestOperation ℝ) (h : best_pipeline_filtered_with_authority source target only filter authority = .ok b) :
    ∃ log, Chose source target only filter ⟨b, log⟩ := by
  obtain ⟨c, hc, rfl⟩ := map_ok h
  exact ⟨c.log, best_operation_filtered_spec source target only filter authority c hc⟩

/-- The same with a filter that keeps everything. -/
theorem n2_best_with_authority (source target : String) (only : OnlyBest) (authority : String)
    (b : BestOperation ℝ) (h : best_pipeline_with_authority source target only authority = .ok b) :
    ∃ log, Chose source target only (CandidateFilter.NONE (α := ℝ)) ⟨b, log⟩ := by
  obtain ⟨c, hc, rfl⟩ := map_ok h
  exact ⟨c.log, best_operation_filtered_spec source target only _ authority c hc⟩

/-- `best_pipeline_with`: a pipeline goes with a candidate of the pair, whose export it is and whose grids are on disk; a refusal is
only given under `only_best`. -/
theorem n2_best_with (source target : String) (only : OnlyBest) (b : BestOperation ℝ) (h : best_pipeline_with source target only = .ok b) :
    (∃ log, Chose source target only (CandidateFilter.NONE (α := ℝ)) ⟨b, log⟩) ∧ ((∃ m, b = .Refused m) → only = .On) := by
  have k := n2_best_with_authority source target only "" b h
  refine ⟨k, ?_⟩
  rintro ⟨m, rfl⟩
  obtain ⟨log, db, s, t, -, -, -, op, c, honest, -⟩ := k
  exact honest.1

attribute [local irreducible] Gen.iso19111.json.create_from_user_input Gen.iso19111.factory.DatabaseContext.create
  Gen.iso19111.factory.add_type_crs_if_needed export_operation Gen.iso19111.compound.null_offset

/-- `same_datum_noop`: the choice is the null offset between the two CRS the names give, and its definition is the export of that
offset; the CRS handed back are these two. -/
theorem n2_same_datum_noop (source target : String) (c : ExactChoice ℝ) (h : same_datum_noop source target = .ok c) :
    ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
      Gen.iso19111.json.create_from_user_input (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) source) db = .ok c.source ∧
      Gen.iso19111.json.create_from_user_input (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) target) db = .ok c.target ∧
      Gen.iso19111.compound.null_offset c.source c.target = some c.operation ∧ export_operation c.operation db = .ok c.definition := by
  unfold same_datum_noop at h
  obtain ⟨db, hdb, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases h
  refine ⟨db, hdb, hs, ht, ?_, hd⟩
  dsimp only at ho ⊢
  cases q : Gen.iso19111.compound.null_offset s t with
  | none => rw [q] at ho; cases ho
  | some v => rw [q] at ho; cases ho; rfl

end ProjModel.Gen.iso19111.select
