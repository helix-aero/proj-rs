import ProjProofs.LemmasC
import ProjModel.Gen.api.transformer

/-! # `api::transformer`: what goes into the engine and what comes back

These hold over any `Num`, floating point included. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.api.transformer

open LotC

variable {α : Type} [Num α]

/-- The points the facade takes: finite `x`, `y`, `z` and a time that is not NaN. -/
def Finite (p : Gen.api.point.Point α) : Prop :=
  Num.isFinite p.x = true ∧ Num.isFinite p.y = true ∧ Num.isFinite p.z = true ∧ Num.isNan p.t = false

theorem finite_iff (p : Gen.api.point.Point α) :
    (((Num.isFinite p.x = true ∧ Num.isFinite p.y = true) ∧ Num.isFinite p.z = true) ∧ ¬ Num.isNan p.t = true) ↔ Finite p := by
  simp [Finite, and_assoc]

/-- A point is refused exactly when it is not finite, and only as an invalid coordinate; else its first two axes are
swapped or not as asked, `z` is kept and a time of infinity becomes 0. -/
theorem to_coord_spec (p : Gen.api.point.Point α) (s : Swap) :
    (¬ Finite p → to_coord p s = .error .InvalidCoordinate) ∧
    (Finite p → to_coord p s = .ok
      { x := if s = .Swapped then p.y else p.x, y := if s = .Swapped then p.x else p.y, z := p.z,
        t := if Num.isInfinite p.t = true then (0.0 : α) else p.t }) := by
  constructor
  · intro h
    rw [← finite_iff] at h
    unfold to_coord
    rw [if_pos h]
    rfl
  · intro h
    rw [← finite_iff] at h
    unfold to_coord
    rw [if_neg (not_not.mpr h)]
    cases s <;> rfl

/-- The swap on the way in and the same swap on the way out give the point back, time included. -/
theorem from_to_coord (p : Gen.api.point.Point α) (s : Swap) (c : Gen.engine.Coord α) (h : to_coord p s = .ok c) :
    from_coord c p.t s = p := by
  have f : Finite p := by
    by_contra d
    rw [(to_coord_spec p s).1 d] at h
    cases h
  rw [(to_coord_spec p s).2 f] at h
  cases h
  obtain ⟨x, y, z, t⟩ := p
  unfold from_coord
  cases s <;> by_cases i : Num.isInfinite t = true <;> simp [i]

/-- A point given with no time comes out with none, whatever the operation did to the time. -/
theorem from_coord_no_time (c : Gen.engine.Coord α) (t : α) (s : Swap) (h : Num.isInfinite t = true) :
    (from_coord c t s).t = t := by
  unfold from_coord
  cases s <;> simp [h]

/-- In the authority's order nothing is swapped; in the normalised order the inverse swaps at its two ends what the
forward swaps at the other ones. -/
theorem swaps_mirror (self : Transformer α) :
    (self.order = .Authority → ∀ way, self.swaps way = (.Kept, .Kept)) ∧
      self.swaps .Inverse = (self.swaps .Forward).swap := by
  unfold Transformer.swaps
  constructor
  · intro h way
    simp [h]
  · by_cases h : self.order = .Authority <;> simp [h]

/-- An answer of `run` comes from a finite point: the engine's answer for it, its axes put in the order of the side it
comes out on, with the time of an undated point left out. -/
theorem run_spec (self : Transformer α) (p q : Gen.api.point.Point α) (way : Gen.proj.Direction) (h : self.run p way = .ok q) :
    Finite p ∧ ∃ c out, to_coord p (self.swaps way).1 = .ok c ∧
      Gen.network.with_context (α := α) self.context.net (fun (_ : Unit) => self.map c way) = .ok out ∧
      q = from_coord out p.t (self.swaps way).2 := by
  unfold Transformer.run at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨out, ho, h⟩ := bind_eq_ok h
  have f : Finite p := by
    by_contra d
    rw [(to_coord_spec p _).1 d] at hc
    cases hc
  exact ⟨f, c, out, hc, ho, (Except.ok.inj h).symm⟩

end ProjModel.Gen.api.transformer
