import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # `iso19111::bound`: the values of `+towgs84` read from a transformation -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.model
open LotC

/-- Three translations X, Y and Z are the three first values of `+towgs84`, in SI units; the rotations and the scale are 0. -/
theorem m5_towgs84_three (t : Transformation ℝ) (p q r : Parameter ℝ) (x y z : Measure ℝ) (i : t.inverted = false)
    (k : bound.helmert_kind t = some .Translation) (h : t.parameters = #[p, q, r])
    (hp : p.value = .Measure x) (hq : q.value = .Measure y) (hr : r.value = .Measure z)
    (sp : bound.towgs84_slot p = some 0) (sq : bound.towgs84_slot q = some 1) (sr : bound.towgs84_slot r = some 2) :
    t.towgs84_strict = .ok (some #[x.si_value, y.si_value, z.si_value, 0, 0, 0, 0]) := by
  unfold Transformation.towgs84_strict Transformation.towgs84_strict.once Transformation.parameters' Parameter.value'
  simp only [i, k, h, Bool.false_eq_true, ite_false]
  have o : (0.0 : ℝ) = 0 := zero_lit
  simp [hp, hq, hr, sp, sq, sr, Rs.setIdx, Rs.slice, Array.replicate_succ, o]
  rfl

/-- A shift without its translation Z is refused, not completed by 0. -/
theorem m5_towgs84_missing (t : Transformation ℝ) (p q : Parameter ℝ) (x y : Measure ℝ) (i : t.inverted = false)
    (k : bound.helmert_kind t = some .Translation) (h : t.parameters = #[p, q])
    (hp : p.value = .Measure x) (hq : q.value = .Measure y)
    (sp : bound.towgs84_slot p = some 0) (sq : bound.towgs84_slot q = some 1) :
    t.towgs84_strict = .error (.Format "Missing required parameter values in transformation") := by
  unfold Transformation.towgs84_strict Transformation.towgs84_strict.once Transformation.parameters' Parameter.value'
  simp only [i, k, h, Bool.false_eq_true, ite_false]
  simp [hp, hq, sp, sq, Rs.setIdx, Rs.slice, Array.replicate_succ]
  rfl

/-- A transformation that is not a shift of three or seven parameters has no `+towgs84`, and that is no error. -/
theorem m5_towgs84_none (t : Transformation ℝ) (i : t.inverted = false) (k : bound.helmert_kind t = none) :
    t.towgs84_strict = .ok none := by
  unfold Transformation.towgs84_strict Transformation.towgs84_strict.once
  simp only [i, k, Bool.false_eq_true, ite_false]; rfl

/-- The seven values of a shift, in order: metres, then seconds of arc, whose sign changes for a coordinate frame, then parts per million. -/
theorem m5_towgs84_seven (t : Transformation ℝ) (p : Fin 7 → Parameter ℝ) (m : Fin 7 → Measure ℝ) (i : t.inverted = false)
    (h : t.parameters = #[p 0, p 1, p 2, p 3, p 4, p 5, p 6]) (hv : ∀ j, (p j).value = .Measure (m j))
    (hs : ∀ j, bound.towgs84_slot (p j) = some (j.val : Int)) (c : bound.Helmert) (k : bound.helmert_kind t = some c) (n : c ≠ .Translation) :
    let s : ℝ := if c = .CoordinateFrame then -1.0 else 1.0
    let a : ℝ := (Num.pi : ℝ) / 648000.0
    t.towgs84_strict = .ok (some #[(m 0).si_value, (m 1).si_value, (m 2).si_value, bound.fix_negative_zero (s * ((m 3).si_value / a)),
      bound.fix_negative_zero (s * ((m 4).si_value / a)), bound.fix_negative_zero (s * ((m 5).si_value / a)), (m 6).si_value / 1.0e-6]) := by
  unfold Transformation.towgs84_strict Transformation.towgs84_strict.once Transformation.parameters' Parameter.value'
  simp only [i, k, h, Bool.false_eq_true, ite_false]
  simp [hv, hs, n, Rs.setIdx, Rs.slice, Array.replicate_succ]
  rfl

end ProjModel.Gen.iso19111.model
