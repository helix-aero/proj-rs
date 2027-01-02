import ProjProofs.LemmasC
import ProjProofs.Core.DatumDeformation
import ProjModel.Gen.projections.models.horner.s01

/-! # `deformation`: the values without data; `horner`: how many numbers are read -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.deformation

open LotC ProjModel.Gen.engine

/-- In a GTX grid a value is missing when it is beyond 1000 either way, or exactly the mark -88.8888 as a 32-bit float; in a
grid that names no mark, none is. -/
theorem m7_missing_iff (g : grid.Grid ℝ) (v : ℝ) :
    (g.missing = .Gtx → (g.is_missing v = true ↔ 1000 < |v| ∨ v = -88.88880157470703125)) ∧
      (g.missing = .Never → g.is_missing v = false) := by
  refine ⟨fun h => ?_, fun h => by unfold grid.Grid.is_missing; rw [h]⟩
  unfold grid.Grid.is_missing
  rw [h]
  dsimp only
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  change ((1000.0 : ℝ) < v ∨ v < (-1000.0 : ℝ)) ∨ v = (-88.88880157470703125 : ℝ) ↔ _
  rw [lt_abs]
  constructor
  · rintro ((h | h) | h)
    · left; left; norm_num at h ⊢; exact h
    · left; right; norm_num at h ⊢; linarith
    · right; exact h
  · rintro ((h | h) | h)
    · left; left; norm_num; exact h
    · left; right; norm_num; linarith
    · right; exact h

/-- Outside every grid the horizontal velocity is refused, never taken as zero. -/
theorem m7_sample_horizontal_outside {α : Type} [Num α] (grids : Array (grid.Grid α)) (lam phi : α)
    (h : ∀ g ∈ grids, grid.Grid.contains g lam phi ((g.res_x + g.res_y) * REL) = false) :
    sample_horizontal grids lam phi = .error .OutsideGrid := by
  have e : pick grids lam phi = .error .OutsideGrid := by
    unfold pick
    rw [Array.find?_eq_none.mpr (by intro g hg; simp [h g hg])]
    rfl
  unfold sample_horizontal
  rw [e]
  rfl

end ProjModel.Gen.projections.models.deformation

namespace ProjModel.Gen.projections.models.horner

variable {α : Type} [Num α]

theorem m7_index (n : Int) : (0 ≤ n ∧ n ≤ 2 ^ 64 - 1 → index (α := α) n = n) ∧
    (n < 0 → index (α := α) n = 2 ^ 64 - 1) := by
  unfold index
  constructor <;> intro h
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right (by omega)]; rfl

/-- A real polynomial of degree `n` in two variables has `(n+1)(n+2)/2` coefficients, and a complex one `n+1` pairs. -/
theorem m7_counts (n : Int) (h : 0 ≤ n ∧ n ≤ 2 ^ 64 - 1) :
    2 * real_count (α := α) n = (n + 1) * (n + 2) ∧ complex_count (α := α) n = 2 * (n + 1) := by
  unfold real_count complex_count
  rw [(m7_index (α := α) n).1 h]
  refine ⟨?_, by ring⟩
  have e : (2 : Int) ∣ (n + 1) * (n + 2) := by
    have := Int.even_mul_succ_self (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at this
    exact this.two_dvd
  exact Int.mul_tdiv_cancel' e

/-- `horner` leaves the kind of coordinate open on both sides, and measures on the ellipsoid it was given. -/
theorem m7_horner_kinds (h : Horner α) :
    Horner.input_kind h = .Any ∧ Horner.output_kind h = Horner.input_kind h ∧
    Horner.distance_ellipsoid h = (h.a, h.es) := ⟨rfl, rfl, rfl⟩

/-- An origin that is not written is absent, and one that is refused is refused with the same words. -/
theorem m7_pair (p : engine.Params) (key : String) :
    (engine.Params.text (α := α) p key = none → pair (α := α) p key = .ok none) ∧
    (∀ e, coefficients (α := α) p key 2 = .error e → pair (α := α) p key = .error e) ∧
    (∀ v, coefficients (α := α) p key 2 = .ok (some v) → pair (α := α) p key = .ok (some (Rs.idx v 0, Rs.idx v 1))) := by
  unfold pair
  refine ⟨fun h => ?_, fun e h => ?_, fun v h => ?_⟩
  · unfold coefficients; rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; rfl

end ProjModel.Gen.projections.models.horner
