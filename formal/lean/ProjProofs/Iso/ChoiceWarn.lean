import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.proj_iso.s04

/-! # The creation warning, and the epoch reported with an operation -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.select

open LotC

variable {α : Type} [Num α]

/-- The warning at creation only adds to the log: nothing when it says no, exactly one line when it says yes. -/
theorem creation_warning_spec (context : Gen.iso19111.factory.CoordinateOperationContext α) (s t : Gen.iso19111.model.Crs α)
    (filter : CandidateFilter α) (db : Gen.iso19111.factory.DatabaseContext α) (log log' : PipelineLog) (warned : Bool)
    (h : creation_warning context s t filter db log = .ok (warned, log')) :
    (warned = false ∧ log' = log) ∨
      (warned = true ∧ ∃ line, log' = { log with creation := log.creation.push line }) := by
  unfold creation_warning at h
  dsimp only at h
  obtain ⟨ops, _, h⟩ := bind_eq_ok h
  split_ifs at h
  all_goals first
    | (cases h; exact Or.inl ⟨rfl, rfl⟩)
    | (cases h; exact Or.inr ⟨rfl, _, rfl⟩)

end ProjModel.Gen.iso19111.select

namespace ProjModel.Gen.proj_iso

open LotC

variable {α : Type} [Num α]

/-- A year is reported for a mapped point only when the pipeline was given epochs, is that of the side reached, and the
reported definition has no `+proj=set` steps of its own. -/
theorem normalized_time_spec (self : IsoPipeline α) (way : Gen.proj.Direction) (year : α)
    (h : self.normalized_time way = some year) :
    ∃ times, self.times = some times ∧
      (match way with | .Forward => times.normalized.2 | .Inverse => times.normalized.1) = some year := by
  unfold IsoPipeline.normalized_time at h
  obtain ⟨times, ht, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨times, ht, ?_⟩
  obtain ⟨⟨source, target⟩, e⟩ : ∃ p, times.normalized = p := ⟨_, rfl⟩
  rw [e] at h ⊢
  dsimp only at h ⊢
  cases way
  all_goals
    dsimp only at h ⊢
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hy]
    split at h
    all_goals
      obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h
      exact h

/-- Years are added to a description only when both sides have one. -/
theorem added_years_spec (self : IsoPipeline α) (p : String × String) (h : self.added_years = some p) :
    ∃ times a b, self.times = some times ∧ times.normalized = (some a, some b) ∧ p = (format_year a, format_year b) := by
  unfold IsoPipeline.added_years at h
  obtain ⟨times, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨source, target⟩, e⟩ : ∃ q, times.normalized = q := ⟨_, rfl⟩
  rw [e] at h
  dsimp only at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨times, a, b, ht, by rw [e, ha, hb], rfl⟩

end ProjModel.Gen.proj_iso
