import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.s2.s00
import ProjModel.Gen.engine.s00

/-! # `s2`: the geocentric latitude of `+geoc` is undone -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.s2

open Real LemmasB LotC

/-- The latitude `s2` converts on the way in is converted back by the engine on the way out, when both values are more
than `1e-9` away from the poles. -/
theorem geocentric_latitude_back (phi k : ℝ) (hk : k ≠ 0) (hp : |phi| ≤ π / 2 - 1.0e-9)
    (hq : |geocentric_latitude phi k| ≤ π / 2 - 1.0e-9) :
    Gen.engine.geographic_to_geocentric (geocentric_latitude phi k) k = phi := by
  have h2 : (Rs.fracPi2 : ℝ) = π / 2 := by show π / (2.0 : ℝ) = π / 2; norm_num
  have e9 : (0 : ℝ) < 1.0e-9 := by norm_num
  by_cases one : k = 1
  · subst one
    have a : geocentric_latitude phi (1 : ℝ) = phi := by
      unfold geocentric_latitude
      num_goal
      rw [ite_eq_left (Or.inr (by norm_num))]
    rw [a]
    unfold Gen.engine.geographic_to_geocentric
    num_goal
    rw [ite_eq_left (Or.inr (by norm_num))]
  · have a : geocentric_latitude phi k = arctan (tan phi / k) := by
      unfold geocentric_latitude
      num_goal
      rw [ite_eq_right]
      rintro (c | c)
      · linarith
      · exact one c
    rw [a] at hq ⊢
    obtain ⟨q1, q2⟩ := abs_le.mp hq
    obtain ⟨p1, p2⟩ := abs_le.mp hp
    unfold Gen.engine.geographic_to_geocentric
    num_goal
    rw [ite_eq_right]
    · rw [tan_arctan, show k * (tan phi / k) = tan phi by field_simp]
      exact arctan_tan (by linarith) (by linarith)
    · rintro ((c | c) | c)
      · linarith
      · linarith
      · exact one c

end ProjModel.Gen.projections.s2
