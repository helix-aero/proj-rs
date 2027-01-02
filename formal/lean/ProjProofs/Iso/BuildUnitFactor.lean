import ProjProofs.Reals
import ProjModel.Gen.iso19111.model.s05

/-! # `Transformation::invert_unit_factor` on a one-parameter change of unit -/

namespace ProjProofs.BuildK3

open ProjModel ProjModel.Gen.iso19111.model

set_option linter.unusedSimpArgs false

/-- The single factor measure is replaced by the reciprocal of its SI value (0 stays 0), as a pure scale;
name and codes of the parameter are kept. -/
theorem unit_factor_inverted (t : Transformation ℝ) (p : Parameter ℝ) (m : Measure ℝ)
    (hp : t.parameters = #[p]) (hv : p.value = ParameterValue.Measure m) :
    t.invert_unit_factor = { t with parameters :=
      #[{ p with value := ParameterValue.scale (if m.si_value = 0 then 0 else 1 / m.si_value) }] } := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  have r : Rs.rangeI 0 1 = #[0] := by
    apply Array.toList_inj.1; simp [Rs.rangeI, List.range_succ]
  unfold Transformation.invert_unit_factor
  simp [hp, r, Rs.idx, Rs.setIdx, Parameter.value', hv, ← Array.forIn_toList, Id.run, pure, bind,
    num_ofScientific, z, o]

end ProjProofs.BuildK3
