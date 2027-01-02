import ProjProofs.LemmasB
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projections.sphere2.s02

/-! # `hatano`, `mbtfpq` forward: straight parallels, evenly spaced meridians, the equator -/

namespace ProjModel.Gen.projections.sphere2

open Real LemmasB

/-- Parallels are straight and meridians evenly spaced: the answer at `lam` is the answer at `lam = 1` with its easting
multiplied by `lam`. -/
theorem Hatano.forward_cylE7 (o : Hatano) (lam phi : ℝ) :
    Hatano.forward o lam phi = (Hatano.forward o 1 phi).map (fun p => (p.1 * lam, p.2)) := by
  unfold Hatano.forward
  simp only [bind, Except.bind, pure, Except.pure]
  split <;> rename_i h <;> simp only [h, Except.map]
  split
  · rfl
  refine congrArg Except.ok (Prod.ext ?_ rfl)
  num_goal
  ring

theorem Mbtfpq.forward_cylE7 (o : Mbtfpq) (lam phi : ℝ) :
    Mbtfpq.forward o lam phi = (Mbtfpq.forward o 1 phi).map (fun p => (p.1 * lam, p.2)) := by
  unfold Mbtfpq.forward
  simp only [bind, Except.bind, pure, Except.pure]
  split <;> rename_i h <;> simp only [h, Except.map]
  refine congrArg Except.ok (Prod.ext ?_ rfl)
  num_goal
  ring

theorem Hatano.forward_equatorE7 (o : Hatano) (lam : ℝ) : Hatano.forward o lam 0 = .ok (0.85 * lam, 0) := by
  unfold Hatano.forward
  simp only [bind, Except.bind, pure, Except.pure]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (Rs.loopFuel - 0 + 1 - 1) / 1 = 999999 + 1 from rfl, List.range'_succ]
  have z : (0 : ℝ) * (if (0 : ℝ) < 0.0 then (2.43763 : ℝ) else 2.67595) = 0 := zero_mul _
  have h7 : (0 : ℝ) < 1.0e-7 := by norm_num
  have l0 : ¬ (0 : ℝ) < 0.0 := by norm_num
  num_goal
  simp only [List.forIn_cons, sin_zero, cos_zero, zero_mul, add_zero, sub_zero, zero_div, abs_zero, h7, ite_true,
    bind, Except.bind, pure, Except.pure, show (20 : ℤ) ≠ 0 by decide, ne_eq, not_false_eq_true, not_true_eq_false,
    ite_false, mul_zero]
  simp only [show ¬ (20 : ℤ) = 0 by decide, l0, ite_false, sin_zero, cos_zero, zero_mul, mul_zero, mul_one]

theorem Mbtfpq.forward_equatorE7 (o : Mbtfpq) (lam : ℝ) :
    Mbtfpq.forward o lam 0 = .ok (0.31245971410378249250 * lam * 3, 0) := by
  unfold Mbtfpq.forward
  simp only [bind, Except.bind, pure, Except.pure]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (Rs.loopFuel - 0 + 1 - 1) / 1 = 999999 + 1 from rfl, List.range'_succ]
  have h7 : (0 : ℝ) < 1.0e-7 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  num_goal
  simp only [List.forIn_cons, sin_zero, cos_zero, zero_mul, add_zero, sub_zero, zero_div, abs_zero, h7, ite_true,
    bind, Except.bind, pure, Except.pure, show (20 : ℤ) ≠ 0 by decide, ne_eq, not_false_eq_true, not_true_eq_false,
    ite_false, mul_zero]
  try simp only [two, one]
  norm_num

end ProjModel.Gen.projections.sphere2
