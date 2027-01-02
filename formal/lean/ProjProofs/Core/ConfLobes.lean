import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.projections.interrupt.s02

/-! # `interrupt`: the band of ordinates the inverses accept -/

namespace ProjModel.Gen.projections.interrupt

open Real LemmasB

set_option linter.all false

/-- The inverse of the interrupted Mollweide refuses every ordinate above `√2 + 1e-10` or below `-√2 - 1e-10`. The
tolerance is outward on both sides. PROJ puts it inward in the south, which refuses the pole. -/
theorem Imoll.inverse_band (self : Imoll ℝ) (x y : ℝ) (h : √2 + 1.0e-10 < y ∨ y < -√2 - 1.0e-10) :
    Imoll.inverse self x y = .error engine.TransformError.OutsideDomain := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold Imoll.inverse EPS
  num_goal
  simp only [two, if_pos h]

/-- The same band for the oceanic variant. -/
theorem ImollO.inverse_band (self : ImollO ℝ) (x y : ℝ) (h : √2 + 1.0e-10 < y ∨ y < -√2 - 1.0e-10) :
    ImollO.inverse self x y = .error engine.TransformError.OutsideDomain := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold ImollO.inverse EPS
  num_goal
  simp only [two, if_pos h]

/-- Interrupted Goode: the band is `±(dy0 + √2)`, with the same tolerances. -/
theorem Igh.inverse_band (self : Igh ℝ) (x y : ℝ)
    (h : self.dy0 + √2 + 1.0e-10 < y ∨ y < -(self.dy0 + √2) - 1.0e-10) :
    Igh.inverse self x y = .error engine.TransformError.OutsideDomain := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold Igh.inverse EPS
  num_goal
  simp only [two, if_pos h]

/-- The same band for the oceanic variant of Goode. -/
theorem IghO.inverse_band (self : IghO ℝ) (x y : ℝ)
    (h : self.dy0 + √2 + 1.0e-10 < y ∨ y < -(self.dy0 + √2) - 1.0e-10) :
    IghO.inverse self x y = .error engine.TransformError.OutsideDomain := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold IghO.inverse EPS
  num_goal
  simp only [two, if_pos h]

end ProjModel.Gen.projections.interrupt
