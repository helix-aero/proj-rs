import ProjProofs.LemmasC
import ProjModel.Gen.proj_iso.s03
import ProjModel.Gen.proj_iso.s04

/-! # `proj_iso`: which candidate is reported before any point, and the sides of a pair -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.proj_iso

open LotC

variable {α : Type} [Num α]

/-- Before any point, a pair reports the operation and PROJ string of one candidate of its list only when that is the
only one, or the only instantiable one: with two instantiable candidates nothing is reported. -/
theorem reported_candidate_spec (items : Array (Gen.iso19111.alternatives.Item α)) (r : Reported α)
    (h : reported_candidate items = some r) :
    ∃ item ∈ items, r.operation = item.iso ∧ item.definition = some r.definition ∧
      (items.size = 1 ∨ (item.instantiable = true ∧ (items.filter fun i => i.instantiable) = #[item])) := by
  unfold reported_candidate at h
  dsimp only at h
  by_cases one : items.size = 1
  · rw [if_pos one] at h
    have e : Rs.idx items 0 ∈ items := by
      rw [idx_eq _ _ (by simp [one])]
      exact Array.getElem_mem _
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨_, e, rfl, hd, Or.inl one⟩
  · rw [if_neg one] at h
    have sub : ∀ x ∈ (items.filter fun i => i.instantiable), x ∈ items ∧ x.instantiable = true := fun x hx =>
      Array.mem_filter.mp hx
    generalize hf : (items.filter fun i => i.instantiable) = f at h sub ⊢
    obtain ⟨l⟩ := f
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [Rs.getO, Rs.slice] at h
    · simp [Rs.getO, Rs.slice] at h
      cases hd : a.definition with
      | none => rw [hd] at h; cases h
      | some d =>
      rw [hd] at h
      cases h
      obtain ⟨m, i⟩ := sub a (by simp)
      exact ⟨a, m, rfl, hd, Or.inr ⟨i, rfl⟩⟩
    · simp [Rs.getO, Rs.slice] at h

/-- A vertical CRS of a pair is read in the axis order of the other side. -/
theorem sides_vertical (s t : Gen.iso19111.model.Crs α) (a b : Side) (h : sides s t = some (a, b))
    (v : (∃ c, s = .Vertical c) ∨ (∃ c, t = .Vertical c)) : a = b := by
  unfold sides at h
  dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e; rfl
  · obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e; rfl
  · rename_i h1 h2
    exfalso
    rcases v with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp_all

/-- A side leads with latitude or northing exactly when its axis order has to be switched. -/
theorem side_of_spec (crs : Gen.iso19111.model.Crs α) :
    ((Side.of crs).lead = .LatOrNorthing ↔ Gen.iso19111.normalize.must_axis_order_be_switched crs = true) ∧
      (Side.of crs).geographic = is_geographic crs := by
  unfold Side.of
  dsimp only
  by_cases h : Gen.iso19111.normalize.must_axis_order_be_switched crs = true <;> simp [h]

end ProjModel.Gen.proj_iso
