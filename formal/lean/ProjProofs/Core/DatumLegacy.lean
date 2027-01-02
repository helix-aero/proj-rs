import ProjProofs.LemmasC
import ProjModel.Gen.engine.legacy.s00
import ProjModel.Gen.engine.legacy.s02

/-! # `legacy.rs`: which inputs the cs2cs modifiers leave alone -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.legacy

open LotC ProjModel.Gen.engine

/-- The Helmert step runs on the way in of a Cartesian input only, never for `unitconvert`. -/
theorem cartesian_helmert_some (self : Legacy ℝ) (h : Step ℝ) :
    self.cartesian_helmert = some h ↔
      (∃ d, self.datum = some d ∧ d.helmert = some h) ∧ self.prepare = .Run ∧ self.in_kind = .Cartesian := by
  unfold Legacy.cartesian_helmert
  cases hd : self.datum with
  | none => simp
  | some d => simp [Option.filter_eq_some_iff]

/-- An input that is not angular gets no datum shift on the way out. -/
theorem after_inner_not_angular (self : Legacy ℝ) (c : Coord ℝ) (h : self.in_kind ≠ .Angular) :
    self.after_inner c = .ok c := by
  unfold Legacy.after_inner
  simp [h, pure, Except.pure]

/-- Nothing is done on the way in for a projected or degree input, nor for `unitconvert` without a Helmert. -/
theorem before_inner_identity (self : Legacy ℝ) (c : Coord ℝ)
    (h : self.in_kind ≠ .Angular ∧ self.in_kind ≠ .Cartesian ∨ self.prepare = .Skip) :
    self.before_inner c = .ok c := by
  have n : self.cartesian_helmert = none := by
    cases e : self.cartesian_helmert with
    | none => rfl
    | some s =>
      obtain ⟨-, hr, hk⟩ := (cartesian_helmert_some self s).mp e
      rcases h with ⟨-, h⟩ | h
      · exact absurd hk h
      · rw [hr] at h; cases h
  have g : self.prepare = .Skip ∨ self.in_kind ≠ .Angular := by
    rcases h with ⟨h, -⟩ | h
    · exact .inr h
    · exact .inl h
  unfold Legacy.before_inner
  rw [n]
  simp only [if_pos g, pure, Except.pure, bind, Except.bind]

/-- Without any datum, grid or geoid, an angular input is only prepared: range of the angles, `over`, `geoc`. -/
theorem before_inner_plain (self : Legacy ℝ) (c : Coord ℝ) (hk : self.in_kind = .Angular) (hr : self.prepare = .Run)
    (hh : self.horizontal = none) (hd : self.datum = none) (hv : self.vertical = none) :
    self.before_inner c = (prepare_forward self.entry c.x c.y).map (fun q => ⟨q.1, q.2, c.z, c.t⟩) := by
  have n : self.cartesian_helmert = none := by
    unfold Legacy.cartesian_helmert; rw [hd]; rfl
  unfold Legacy.before_inner Legacy.datum_forward
  rw [n]
  simp only [hk, hr, hh, hd, hv, reduceCtorEq, ne_eq, not_true_eq_false, or_self, if_false, num_isNan,
    Bool.false_eq_true]
  cases prepare_forward self.entry c.x c.y with
  | error e => rfl
  | ok q => rfl

end ProjModel.Gen.engine.legacy
