import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.bound.s03
import ProjModel.Gen.iso19111.buildop.s05

/-! # `Transformation::create_geocentric_translations`: the three values come back in `+towgs84` -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.model
open LotC ProjModel.Gen.iso19111.buildop

private theorem three (t : Transformation ℝ) (p q r : Parameter ℝ) (x y z : Measure ℝ) (i : t.inverted = false)
    (k : bound.helmert_kind t = some .Translation) (h : t.parameters = #[p, q, r])
    (hp : p.value = .Measure x) (hq : q.value = .Measure y) (hr : r.value = .Measure z)
    (sp : bound.towgs84_slot p = some 0) (sq : bound.towgs84_slot q = some 1) (sr : bound.towgs84_slot r = some 2) :
    t.towgs84_strict = .ok (some #[x.si_value, y.si_value, z.si_value, 0, 0, 0, 0]) := by
  unfold Transformation.towgs84_strict Transformation.towgs84_strict.once Transformation.parameters' Parameter.value'
  simp only [i, k, h, Bool.false_eq_true, ite_false]
  have o : (0.0 : ℝ) = 0 := zero_lit
  simp [hp, hq, hr, sp, sq, sr, Rs.setIdx, Rs.slice, Array.replicate_succ, o]
  rfl

private theorem kind (t : Transformation ℝ) (c : bound.epsg_method_code t = 9603 ∨ bound.epsg_method_code t = 1031 ∨ bound.epsg_method_code t = 1035)
    (n : t.parameters.size = 3) : bound.helmert_kind t = some .Translation := by
  unfold bound.helmert_kind
  have n' : (t.parameters').size = 3 := n
  rcases c with h | h | h <;> simp [h, n']

private theorem code (t : Transformation ℝ) (c : String) (n : Int) (h : t.method.code_space = "EPSG") (h' : t.method.code = c)
    (k : (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) c).toOption = some n) (z : n ≠ 0) : bound.epsg_method_code t = n := by
  unfold bound.epsg_method_code Transformation.method' OperationMethod.epsg_number
  simp only [Id.run, h, h', k, ite_true, Option.getD_some, ne_eq, z, not_false_eq_true]; rfl

private theorem metres (x : ℝ) : (Measure.length x).si_value = x := by
  show x * 1.0 = x
  norm_num

private noncomputable def shift (n c : String) (x : ℝ) : Parameter ℝ := { name := n, code_space := "EPSG", code := c, value := .length x }

private theorem number (n c : String) (x : ℝ) (k : Int) (h : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) c = .ok k) :
    (shift n c x).epsg_code = k := by
  unfold Parameter.epsg_code
  have a : Rs.eqIgnoreCase (shift n c x).code_space' "EPSG" = true := by
    show Rs.eqIgnoreCase "EPSG" "EPSG" = true
    decide +kernel
  have b : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (shift n c x).code' = .ok k := h
  simp only [Id.run, pure, bind, a, b, ite_true]

/-- A transformation built from three translations in metres gives these three numbers back in `+towgs84`, then four zeros, between
any two CRS it can be built for: geocentric, 2D geographic or 3D geographic. -/
theorem m5_translations_back (props : OpProps) (S T : Crs ℝ) (x y z : ℝ) (acc : Option ℝ) (d : transformations.HelmertDomain)
    (g : transformations.HelmertDomain.of S T = .ok d) :
    ∃ t, Transformation.create_geocentric_translations props S T x y z acc = .ok t ∧
      t.towgs84_strict = .ok (some #[x, y, z, 0, 0, 0, 0]) := by
  obtain ⟨a, s, c, r⟩ := props
  unfold Transformation.create_geocentric_translations
  rw [g]
  cases d <;> cases a <;>
  · refine ⟨_, rfl, ?_⟩
    refine (three _ (shift "X-axis translation" "8605" x) (shift "Y-axis translation" "8606" y) (shift "Z-axis translation" "8607" z)
      (Measure.length x) (Measure.length y) (Measure.length z) rfl ?_ ?_ rfl rfl rfl ?_ ?_ ?_).trans ?_
    · refine kind _ ?_ ?_
      · first
          | exact .inl (code _ "9603" 9603 rfl rfl (by decide +kernel) (by decide))
          | exact .inr (.inl (code _ "1031" 1031 rfl rfl (by decide +kernel) (by decide)))
          | exact .inr (.inr (code _ "1035" 1035 rfl rfl (by decide +kernel) (by decide)))
      · simp only [Array.size_map, Array.size_zip]; rfl
    · exact Array.toList_inj.mp (by simp only [Array.toList_map, Array.toList_zip]; rfl)
    · unfold bound.towgs84_slot; rw [number _ "8605" x 8605 (by rfl)]; rfl
    · unfold bound.towgs84_slot; rw [number _ "8606" y 8606 (by rfl)]; rfl
    · unfold bound.towgs84_slot; rw [number _ "8607" z 8607 (by rfl)]; rfl
    · rw [metres, metres, metres]

end ProjModel.Gen.iso19111.model
