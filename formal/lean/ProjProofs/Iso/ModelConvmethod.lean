import ProjProofs.LemmasC
import ProjProofs.Core.Lcc
import ProjModel.Gen.iso19111.convmethod.s04

/-! # `iso19111::convmethod`: Mercator A and B, LCC 1SP and 2SP -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace ProjModel.Gen.iso19111.convmethod

open LotC Gen.iso19111.model
/-- The integer that a parameter code text holds. -/
noncomputable def readCode (s : String) : Option ℤ := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) s).toOption

/-- What a lookup by code finds in a list of (code text, value). -/
noncomputable def pick (k : ℤ) (l : List (String × ParameterValue ℝ)) : Option (Measure ℝ) :=
  l.findSome? fun x => if readCode x.1 = some k then Gen.iso19111.buildop.measure_ref x.2 else none

theorem measure_of_code_pick (conv : Conversion ℝ) (k : ℤ) (m : Measure ℝ)
    (h : pick k (conv.parameters.toList.map fun p => (p.code, p.value)) = some m) : conv.measure_of_code k = some m := by
  have e : (conv.parameters.findSome? fun parameter => if (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) parameter.code).toOption = some k then
      Gen.iso19111.buildop.measure_ref parameter.value else none) = some m := by
    rw [← h, pick, List.findSome?_map, ← Array.findSome?_toList]; rfl
  unfold Conversion.measure_of_code
  simp only [id_run, id_pure, e, Option.isSome_some, if_true]

/-- A method of the table with these parameter codes, in this order. -/
def Shape (code : ℤ) (codes : List ℤ) : Prop :=
  ∃ m, Gen.iso19111.parammap.method_by_code (α := ℝ) code = some m ∧ m.epsg_code = code ∧ m.params.toList.map (·.epsg_code) = codes

theorem shape_merc_a : Shape 9804 [8801, 8802, 8805, 8806, 8807] := ⟨_, rfl, rfl, rfl⟩
theorem shape_merc_b : Shape 9805 [8823, 8802, 8806, 8807] := ⟨_, rfl, rfl, rfl⟩
theorem shape_lcc1 : Shape 9801 [8801, 8802, 8805, 8806, 8807] := ⟨_, rfl, rfl, rfl⟩
theorem shape_lcc2 : Shape 9802 [8821, 8822, 8823, 8824, 8826, 8827] := ⟨_, rfl, rfl, rfl⟩
/-- `build` succeeds when it gets one value for each parameter of the method, and pairs them in the order of the table. -/
theorem build_spec (code : ℤ) (codes : List ℤ) (h : Shape code codes) (c0 : code ≠ 0) (nz : ∀ c ∈ codes, c ≠ 0)
    (vals : List (ParameterValue ℝ)) (len : vals.length = codes.length) :
    ∃ conv, build (α := ℝ) code vals.toArray = some conv ∧ conv.method.code = toString code ∧
      conv.parameters.toList.map (fun p => (p.code, p.value)) = (codes.map toString).zip vals := by
  obtain ⟨m, h1, h2, h3⟩ := h
  have n : m.params.size = vals.length := by
    rw [len, ← h3, List.length_map, Array.length_toList]
  unfold build Conversion.from_code
  rw [h1]
  simp only [Rs.okOr, bind, Except.bind, Conversion.from_mapped, Gen.iso19111.buildop.mapped_method, List.size_toArray, n,
    ne_eq, not_true, if_false, pure, Except.pure, Except.toOption]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [OperationMethod.named_code, h2, c0, OperationMethod.code']
  · simp only [Array.toList_map, Array.toList_zip, List.map_map]
    subst h3
    clear n len h1
    have nz' : ∀ p ∈ m.params.toList, p.epsg_code ≠ 0 := fun p hp => nz _ (List.mem_map_of_mem hp)
    clear nz
    generalize m.params.toList = l at nz' ⊢
    induction l generalizing vals with
    | nil => simp
    | cons a l ih =>
      cases vals with
      | nil => simp
      | cons v vs =>
        simp only [List.zip_cons_cons, List.map_cons, Function.comp_apply]
        rw [ih vs fun p hp => nz' p (List.mem_cons_of_mem _ hp)]
        simp [nz' a List.mem_cons_self]

theorem read8801 : readCode (toString (8801 : ℤ)) = some 8801 := id (by rfl)
theorem read8802 : readCode (toString (8802 : ℤ)) = some 8802 := id (by rfl)
theorem read8805 : readCode (toString (8805 : ℤ)) = some 8805 := id (by rfl)
theorem read8806 : readCode (toString (8806 : ℤ)) = some 8806 := id (by rfl)
theorem read8807 : readCode (toString (8807 : ℤ)) = some 8807 := id (by rfl)
theorem read8821 : readCode (toString (8821 : ℤ)) = some 8821 := id (by rfl)
theorem read8822 : readCode (toString (8822 : ℤ)) = some 8822 := id (by rfl)
theorem read8823 : readCode (toString (8823 : ℤ)) = some 8823 := id (by rfl)
theorem read8824 : readCode (toString (8824 : ℤ)) = some 8824 := id (by rfl)
theorem read8826 : readCode (toString (8826 : ℤ)) = some 8826 := id (by rfl)
theorem read8827 : readCode (toString (8827 : ℤ)) = some 8827 := id (by rfl)
/-- `build` and what each code reads, for values that are all measures. -/
theorem build_reads (code : ℤ) (codes : List ℤ) (h : Shape code codes) (c0 : code ≠ 0) (nz : ∀ c ∈ codes, c ≠ 0)
    (ms : List (Measure ℝ)) (len : ms.length = codes.length) :
    ∃ conv, build (α := ℝ) code (ms.map .Measure).toArray = some conv ∧ conv.method.code = toString code ∧
      ∀ k m, pick k ((codes.map toString).zip (ms.map .Measure)) = some m → conv.measure_of_code k = some m := by
  obtain ⟨conv, h1, h2, h3⟩ := build_spec code codes h c0 nz (ms.map .Measure) (by simpa using len)
  exact ⟨conv, h1, h2, fun k m p => measure_of_code_pick _ _ _ (h3 ▸ p)⟩

theorem pick_hit {s : String} {k : ℤ} {m : Measure ℝ} {l : List (String × ParameterValue ℝ)} (h : readCode s = some k) :
    pick k ((s, .Measure m) :: l) = some m := by
  unfold pick
  rw [List.findSome?_cons]
  simp only [h, if_true, Gen.iso19111.buildop.measure_ref]

theorem pick_miss {s : String} {j k : ℤ} {v : ParameterValue ℝ} {l : List (String × ParameterValue ℝ)} (h : readCode s = some j)
    (n : j ≠ k) : pick k ((s, v) :: l) = pick k l := by
  unfold pick
  rw [List.findSome?_cons]
  simp only [h, Option.some.injEq, n, if_false]

syntax "reads " ident : tactic
macro_rules
  | `(tactic| reads $h:ident) => `(tactic| (refine $h:ident _ _ ?_; simp only [List.map_cons, List.map_nil, List.zip_cons_cons]; repeat
      (first | with_reducible exact pick_hit read8801 | with_reducible exact pick_hit read8802 | with_reducible exact pick_hit read8805 | with_reducible exact pick_hit read8806 | with_reducible exact pick_hit read8807 | with_reducible exact pick_hit read8821 | with_reducible exact pick_hit read8822 | with_reducible exact pick_hit read8823 | with_reducible exact pick_hit read8824 | with_reducible exact pick_hit read8826 | with_reducible exact pick_hit read8827 | with_reducible rw [pick_miss read8801 (by decide)] | with_reducible rw [pick_miss read8802 (by decide)] | with_reducible rw [pick_miss read8805 (by decide)] | with_reducible rw [pick_miss read8806 (by decide)] | with_reducible rw [pick_miss read8807 (by decide)] | with_reducible rw [pick_miss read8821 (by decide)] | with_reducible rw [pick_miss read8822 (by decide)] | with_reducible rw [pick_miss read8823 (by decide)] | with_reducible rw [pick_miss read8824 (by decide)] | with_reducible rw [pick_miss read8826 (by decide)] | with_reducible rw [pick_miss read8827 (by decide)])))

/-! ## Mercator -/
theorem si_of {c : Conversion ℝ} {k : ℤ} {m : Measure ℝ} (h : c.measure_of_code k = some m) :
    si c k = m.value * m.unit.factor := by
  simp [si, Conversion.numeric_si, h, Measure.si_value]

/-- The latitude of the standard parallel that variant A turns into. -/
noncomputable def parallelOf (k0 e2 : ℝ) : ℝ := if 1 ≤ k0 then 0 else Real.arccos (√((1 - e2) / (1 / (k0 * k0) - e2)))

/-- What variant B holds: the parallel, and the three other values passed through with their units. -/
theorem merc_a_to_b_some (c : Conversion ℝ) (e2 : ℝ) (lat : si c 8801 = 0) (k0 : 0 < si c 8805) (k1 : si c 8805 ≤ 1 + 1e-10) :
    ∃ b, mercator_a_to_b c e2 = some b ∧ b.method.code = "9805" ∧ si b 8823 = parallelOf (si c 8805) e2 ∧
      b.measure_of_code 8802 = some (measure c 8802 degree) ∧ b.measure_of_code 8806 = some (measure c 8806 metre) ∧
      b.measure_of_code 8807 = some (measure c 8807 metre) := by
  have d : (degree (α := ℝ)).factor = Real.pi / 180 := by
    simp [degree, UnitOfMeasure.degree]; norm_num
  obtain ⟨b, h, hm, hr⟩ := build_reads 9805 _ shape_merc_b (by norm_num) (by decide)
    [⟨parallelOf (si c 8805) e2 / (degree (α := ℝ)).factor, degree⟩,
      measure c 8802 degree, measure c 8806 metre, measure c 8807 metre] rfl
  have m23 : b.measure_of_code 8823 = some ⟨parallelOf (si c 8805) e2 / (degree (α := ℝ)).factor, degree⟩ := by reads hr
  refine ⟨b, ?_, hm, ?_, by reads hr, by reads hr, by reads hr⟩
  · have z : (0.0 : ℝ) = 0 := by norm_num
    have u : si c 8805 ≤ (1.0 : ℝ) + 1.0e-10 := le_trans k1 (le_of_eq (by norm_num))
    unfold mercator_a_to_b
    simp only [id_run, id_pure, LATITUDE_NATURAL_ORIGIN, SCALE_FACTOR, MERCATOR_B, num_eq, num_gt, num_le, num_add,
      num_ofScientific, z, lat, not_true, if_false, k0, u, and_self]
    refine Eq.trans (congrArg (build (α := ℝ) 9805) ?_) h
    simp [parallelOf, angle_value, passthrough, LONGITUDE_NATURAL_ORIGIN, FALSE_EASTING, FALSE_NORTHING,
      UnitOfMeasure.conversion_to_si, num_ge, one_lit, sq]
  · rw [si_of m23, d]
    field_simp [Real.pi_ne_zero]

/-- Variant A is refused for an origin off the equator or a scale outside `(0, 1 + 1e-10]`, and for nothing else. -/
theorem merc_a_to_b_refused (c : Conversion ℝ) (e2 : ℝ) :
    mercator_a_to_b c e2 = none ↔ ¬ (si c 8801 = 0 ∧ 0 < si c 8805 ∧ si c 8805 ≤ 1 + 1e-10) := by
  have l : (1.0 : ℝ) + 1.0e-10 = 1 + 1e-10 := by norm_num
  have z : (0.0 : ℝ) = 0 := by norm_num
  constructor
  · rintro h ⟨a, b, d⟩
    obtain ⟨x, hx, -⟩ := merc_a_to_b_some c e2 a b d
    rw [h] at hx; cases hx
  · intro h
    unfold mercator_a_to_b
    simp only [id_run, id_pure, LATITUDE_NATURAL_ORIGIN, SCALE_FACTOR, num_eq, num_gt, num_le, num_add, num_ofScientific, z, l]
    split_ifs with a b
    all_goals first | rfl | exact absurd ⟨by simpa using a, b⟩ h | exact absurd ⟨a, b⟩ h

/-- The scale on the parallel found for `k0` is `k0`. -/
theorem msfn_parallelOf (k0 e2 : ℝ) (h0 : 0 < k0) (h1 : k0 ≤ 1) (e0 : 0 ≤ e2) (e1 : e2 < 1) :
    Gen.projmath.msfn (Real.sin (parallelOf k0 e2)) (Real.cos (parallelOf k0 e2)) e2 = k0 ∧ |parallelOf k0 e2| < Real.pi / 2 := by
  unfold parallelOf Gen.projmath.msfn
  simp only [num_sub, num_mul, num_div, num_sqrt, one_lit]
  split_ifs with h
  · have : k0 = 1 := le_antisymm h1 h
    simp [this, Real.pi_pos]
  · have k2 : 0 < 1 - e2 * (k0 * k0) := by nlinarith [mul_le_mul h1 h1 h0.le zero_le_one]
    set x := (1 - e2) / (1 / (k0 * k0) - e2) with hx
    have xe : x = k0 ^ 2 * (1 - e2) / (1 - e2 * (k0 * k0)) := by
      have : 1 / (k0 * k0) - e2 = (1 - e2 * (k0 * k0)) / (k0 * k0) := by field_simp
      rw [hx, this, div_div_eq_mul_div]; ring
    have x0 : 0 < x := by rw [xe]; exact div_pos (mul_pos (pow_pos h0 2) (by linarith)) k2
    have x1 : x ≤ 1 := by
      rw [xe, div_le_one k2]; nlinarith [mul_le_mul h1 h1 h0.le zero_le_one]
    have s1 : √x ≤ 1 := Real.sqrt_le_one.mpr x1
    have c : Real.cos (Real.arccos (√x)) = √x := Real.cos_arccos (by linarith [Real.sqrt_nonneg x]) s1
    have s : Real.sin (Real.arccos (√x)) * Real.sin (Real.arccos (√x)) = 1 - x := by
      rw [Real.sin_arccos, Real.mul_self_sqrt (by rw [Real.sq_sqrt x0.le]; linarith), Real.sq_sqrt x0.le]
    have den : 1 - e2 * (1 - x) = x / k0 ^ 2 := by
      have t : x * (1 - e2 * (k0 * k0)) = k0 ^ 2 * (1 - e2) := by rw [xe, div_mul_cancel₀ _ k2.ne']
      rw [eq_div_iff (pow_ne_zero 2 h0.ne')]
      linear_combination -t
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, s, c, den, Real.sqrt_div x0.le, Real.sqrt_sq h0.le]
      field_simp [(Real.sqrt_pos.mpr x0).ne']
    · rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr x0)

/-- Variant B is refused for a standard parallel at a pole or beyond, and for nothing else; otherwise variant A has its
origin on the equator and the scale of the parallel. -/
theorem merc_b_to_a_spec (c : Conversion ℝ) (e2 : ℝ) :
    (mercator_b_to_a c e2 = none ↔ ¬ |si c 8823| < Real.pi / 2) ∧ (|si c 8823| < Real.pi / 2 →
      ∃ a, mercator_b_to_a c e2 = some a ∧ a.method.code = "9804" ∧ si a 8801 = 0 ∧
        si a 8805 = Gen.projmath.msfn (Real.sin (si c 8823)) (Real.cos (si c 8823)) e2 ∧
        a.measure_of_code 8802 = some (measure c 8802 degree) ∧ a.measure_of_code 8806 = some (measure c 8806 metre) ∧
        a.measure_of_code 8807 = some (measure c 8807 metre)) := by
  have key : |si c 8823| < Real.pi / 2 → ∃ a, mercator_b_to_a c e2 = some a ∧ a.method.code = "9804" ∧ si a 8801 = 0 ∧
        si a 8805 = Gen.projmath.msfn (Real.sin (si c 8823)) (Real.cos (si c 8823)) e2 ∧
        a.measure_of_code 8802 = some (measure c 8802 degree) ∧ a.measure_of_code 8806 = some (measure c 8806 metre) ∧
        a.measure_of_code 8807 = some (measure c 8807 metre) := by
    intro hp
    obtain ⟨a, h, hm, hr⟩ := build_reads 9804 _ shape_merc_a (by norm_num) (by decide)
      [⟨0, degree⟩, measure c 8802 degree, Measure.scale (Gen.projmath.msfn (Real.sin (si c 8823)) (Real.cos (si c 8823)) e2),
        measure c 8806 metre, measure c 8807 metre] rfl
    have m1 : a.measure_of_code 8801 = some ⟨0, degree⟩ := by reads hr
    have m5 : a.measure_of_code 8805 =
        some (Measure.scale (Gen.projmath.msfn (Real.sin (si c 8823)) (Real.cos (si c 8823)) e2)) := by reads hr
    refine ⟨a, ?_, hm, ?_, ?_, by reads hr, by reads hr, by reads hr⟩
    · unfold mercator_b_to_a
      simp only [id_run, id_pure, LATITUDE_1ST_STD_PARALLEL, MERCATOR_A, num_abs, num_lt, fracPi2_real, hp, not_true, if_false]
      refine Eq.trans (congrArg (build (α := ℝ) 9804) ?_) h
      simp [angle_value, passthrough, LONGITUDE_NATURAL_ORIGIN, FALSE_EASTING, FALSE_NORTHING, zero_lit, num_ofScientific]
    · rw [si_of m1]; simp
    · rw [si_of m5]; simp [Measure.scale, UnitOfMeasure.unity, one_lit]
  refine ⟨⟨fun h hp => ?_, fun h => ?_⟩, key⟩
  · obtain ⟨a, ha, -⟩ := key hp
    rw [h] at ha; cases ha
  · unfold mercator_b_to_a
    simp only [id_run, id_pure, LATITUDE_1ST_STD_PARALLEL, num_abs, num_lt, fracPi2_real, h, not_false_eq_true, if_true]

/-- A then B gives the same scale back, on the equator, with the three other values unchanged. -/
theorem merc_a_b_a (c : Conversion ℝ) (e2 : ℝ) (e0 : 0 ≤ e2) (e1 : e2 < 1) (lat : si c 8801 = 0) (k0 : 0 < si c 8805)
    (k1 : si c 8805 ≤ 1) :
    ∃ b a, mercator_a_to_b c e2 = some b ∧ mercator_b_to_a b e2 = some a ∧ si a 8801 = 0 ∧ si a 8805 = si c 8805 ∧
      a.measure_of_code 8802 = some (measure c 8802 degree) ∧ a.measure_of_code 8806 = some (measure c 8806 metre) ∧
      a.measure_of_code 8807 = some (measure c 8807 metre) := by
  obtain ⟨b, hb, -, p, q, r, s⟩ := merc_a_to_b_some c e2 lat k0 (by linarith [show (0:ℝ) ≤ 1e-10 by norm_num])
  obtain ⟨m, hp⟩ := msfn_parallelOf _ _ k0 k1 e0 e1
  obtain ⟨a, ha, -, z, k, u, v, w⟩ := (merc_b_to_a_spec b e2).2 (p ▸ hp)
  refine ⟨b, a, hb, ha, z, ?_, ?_, ?_, ?_⟩
  · rw [k, p, m]
  · simpa [measure, q] using u
  · simpa [measure, r] using v
  · simpa [measure, s] using w

/-- The parallel found for the scale of the parallel `φ` is `|φ|`. -/
theorem parallelOf_msfn (φ e2 : ℝ) (h : |φ| < Real.pi / 2) (e0 : 0 ≤ e2) (e1 : e2 < 1) :
    let k := Gen.projmath.msfn (Real.sin φ) (Real.cos φ) e2
    0 < k ∧ k ≤ 1 ∧ parallelOf k e2 = |φ| := by
  intro k
  obtain ⟨a, b⟩ := abs_lt.mp h
  have c0 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨a, b⟩
  have sc := Real.sin_sq_add_cos_sq φ
  have D : 0 < 1 - e2 * Real.sin φ * Real.sin φ := by
    nlinarith [sq_nonneg (Real.sin φ), mul_nonneg e0 (sq_nonneg (Real.cos φ))]
  have ke : k = Real.cos φ / √(1 - e2 * Real.sin φ * Real.sin φ) := by
    simp [k, Gen.projmath.msfn, one_lit]
  have k2 : k * k = Real.cos φ ^ 2 / (1 - e2 * Real.sin φ * Real.sin φ) := by
    rw [ke, div_mul_div_comm, Real.mul_self_sqrt D.le, sq]
  have kp : 0 < k := by rw [ke]; exact div_pos c0 (Real.sqrt_pos.mpr D)
  have k1 : k * k ≤ 1 := by
    rw [k2, div_le_one D]
    nlinarith [mul_nonneg (sub_nonneg.mpr e1.le) (sq_nonneg (Real.sin φ))]
  have kle : k ≤ 1 := by nlinarith
  refine ⟨kp, kle, ?_⟩
  unfold parallelOf
  split_ifs with g
  · have k11 : k = 1 := le_antisymm kle g
    rw [k11, one_mul, eq_comm, div_eq_one_iff_eq D.ne'] at k2
    have s0 : Real.sin φ ^ 2 = 0 := by
      have : (1 - e2) * Real.sin φ ^ 2 = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    have : Real.sin φ = 0 := pow_eq_zero_iff two_ne_zero |>.mp s0
    have : φ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp this
    simp [this]
  · have x : (1 - e2) / (1 / (k * k) - e2) = Real.cos φ ^ 2 := by
      have : 1 / (k * k) - e2 = (1 - e2) / Real.cos φ ^ 2 := by
        rw [k2, one_div_div, div_sub' (pow_pos c0 2).ne']
        congr 1
        linear_combination (-e2) * sc
      rw [this, div_div_cancel₀ (by linarith : (1 - e2) ≠ 0)]
    rw [x, Real.sqrt_sq c0.le, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]

/-- B then A gives the standard parallel back without its sign: both signs name the same projection. -/
theorem merc_b_a_b (c : Conversion ℝ) (e2 : ℝ) (e0 : 0 ≤ e2) (e1 : e2 < 1) (h : |si c 8823| < Real.pi / 2) :
    ∃ a b, mercator_b_to_a c e2 = some a ∧ mercator_a_to_b a e2 = some b ∧ si b 8823 = |si c 8823| ∧
      b.measure_of_code 8802 = some (measure c 8802 degree) ∧ b.measure_of_code 8806 = some (measure c 8806 metre) ∧
      b.measure_of_code 8807 = some (measure c 8807 metre) := by
  obtain ⟨a, ha, -, z, k, u, v, w⟩ := (merc_b_to_a_spec c e2).2 h
  obtain ⟨kp, kle, hp⟩ := parallelOf_msfn _ _ h e0 e1
  obtain ⟨b, hb, -, p, q, r, s⟩ := merc_a_to_b_some a e2 z (k ▸ kp)
    (k ▸ kle.trans (by linarith [show (0:ℝ) ≤ 1e-10 by norm_num]))
  refine ⟨a, b, ha, hb, ?_, ?_, ?_, ?_⟩
  · rw [p, k, hp]
  · simpa [measure, u] using q
  · simpa [measure, v] using r
  · simpa [measure, w] using s

/-! ## Lambert Conformal Conic -/
theorem measure_si (c : Conversion ℝ) (k : ℤ) (u : UnitOfMeasure ℝ) : (measure c k u).si_value = si c k := by
  unfold measure si Conversion.numeric_si
  cases c.measure_of_code k <;> simp [Measure.si_value, zero_lit]

/-- A tangent cone (scale 1 at the origin) goes to LCC 2SP and back: scale exactly 1, the latitude within `1e-11` degree,
longitude and easting unchanged, the same northing in metres. -/
theorem lcc_tangent_round_trip (c : Conversion ℝ) (e2 a : ℝ) (e0 : 0 ≤ e2) (e1 : e2 < 1) (lat : |si c 8801| < Real.pi / 2)
    (off : 1e-10 ≤ |Real.sin (si c 8801)|) (k0 : 0 < si c 8805) (k1 : |si c 8805 - 1| ≤ 1e-10) :
    ∃ b d, lcc_1sp_to_2sp c e2 a = some b ∧ lcc_2sp_to_1sp b e2 a = some d ∧ si d 8805 = 1 ∧
      si d 8801 = round_thousandth_if_close (rad_to_deg (si c 8801)) * (Real.pi / 180) ∧
      d.measure_of_code 8802 = some (measure c 8802 degree) ∧ d.measure_of_code 8806 = some (measure c 8806 metre) ∧
      si d 8807 = si c 8807 := by
  have l : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  have ku : si c 8805 ≤ 1 + 1e-10 := by have := (abs_le.mp k1).2; linarith
  obtain ⟨b, hb, -, rb⟩ := build_reads 9802 _ shape_lcc2 (by norm_num) (by decide)
    [measure c 8801 degree, measure c 8802 degree, measure c 8801 degree, measure c 8801 degree, measure c 8806 metre,
      measure c 8807 metre] rfl
  have b1 : b.measure_of_code 8821 = some (measure c 8801 degree) := by reads rb
  have b2 : b.measure_of_code 8822 = some (measure c 8802 degree) := by reads rb
  have b3 : b.measure_of_code 8823 = some (measure c 8801 degree) := by reads rb
  have b4 : b.measure_of_code 8824 = some (measure c 8801 degree) := by reads rb
  have b6 : b.measure_of_code 8826 = some (measure c 8806 metre) := by reads rb
  have b7 : b.measure_of_code 8827 = some (measure c 8807 metre) := by reads rb
  have hb' : lcc_1sp_to_2sp c e2 a = some b := by
    unfold lcc_1sp_to_2sp
    simp only [id_run, id_pure, LATITUDE_NATURAL_ORIGIN, SCALE_FACTOR, LCC_2SP, measure_si, num_abs, num_lt, fracPi2_real,
      lat, not_true, if_false, num_gt, num_le, num_add, num_sub, num_sin, num_ofScientific, l, z, o, k0, ku, and_self,
      not_lt.mpr off, k1, if_true]
    refine Eq.trans (congrArg (build (α := ℝ) 9802) ?_) hb
    simp [passthrough, LONGITUDE_NATURAL_ORIGIN, FALSE_EASTING, FALSE_NORTHING]
  have p1 : si b 8823 = si c 8801 := by rw [si_of b3]; exact measure_si c 8801 degree
  have p2 : si b 8824 = si c 8801 := by rw [si_of b4]; exact measure_si c 8801 degree
  have pf : (measure b 8821 (degree (α := ℝ))).si_value = si c 8801 := by
    simp only [measure, b1, Option.getD_some]; exact measure_si c 8801 degree
  have nb : si b 8827 = si c 8807 := by rw [si_of b7]; exact measure_si c 8807 metre
  have asn : Real.arcsin (Real.sin (si c 8801)) = si c 8801 :=
    Real.arcsin_sin (abs_lt.mp lat).1.le (abs_lt.mp lat).2.le
  have mp : 0 < Gen.projmath.msfn (Real.sin (si c 8801)) (Real.cos (si c 8801)) e2 := by
    have c0 := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp lat).1, (abs_lt.mp lat).2⟩
    have D : 0 < 1 - e2 * Real.sin (si c 8801) * Real.sin (si c 8801) := by
      nlinarith [sq_nonneg (Real.cos (si c 8801)), Real.sin_sq_add_cos_sq (si c 8801), sq_nonneg (Real.sin (si c 8801))]
    simpa [Gen.projmath.msfn, o] using div_pos c0 (Real.sqrt_pos.mpr D)
  have n0 : Real.sin (si c 8801) ≠ 0 := fun h => by rw [h, abs_zero] at off; norm_num at off
  have t0 := Real.rpow_pos_of_pos (ProjModel.Gen.lcc.tsfn_pos (e := √e2) lat) (Real.sin (si c 8801))
  have q := div_self (div_ne_zero mp.ne' (mul_ne_zero n0 t0.ne'))
  obtain ⟨d, hd, -, rd⟩ := build_reads 9801 _ shape_lcc1 (by norm_num) (by decide)
    [⟨round_thousandth_if_close (rad_to_deg (si c 8801)), degree⟩, measure c 8802 degree, Measure.scale 1,
      measure c 8806 metre, ⟨si c 8807, metre⟩] rfl
  have d1 : d.measure_of_code 8801 = some ⟨round_thousandth_if_close (rad_to_deg (si c 8801)), degree⟩ := by reads rd
  have d5 : d.measure_of_code 8805 = some (Measure.scale 1) := by reads rd
  have d7 : d.measure_of_code 8807 = some ⟨si c 8807, metre⟩ := by reads rd
  have d2 : d.measure_of_code 8802 = some (measure c 8802 degree) := by reads rd
  have d6 : d.measure_of_code 8806 = some (measure c 8806 metre) := by reads rd
  refine ⟨b, d, hb', ?_, ?_, ?_, d2, d6, ?_⟩
  · have tiny : |(0:ℝ)| < 1e-10 := by norm_num
    have big : ¬ (1.0e-8 : ℝ) < |(0:ℝ)| := by norm_num
    unfold lcc_2sp_to_1sp
    simp only [id_run, id_pure, LATITUDE_FALSE_ORIGIN, LATITUDE_1ST_STD_PARALLEL, LATITUDE_2ND_STD_PARALLEL,
      NORTHING_FALSE_ORIGIN, LCC_1SP, pf, p1, p2, nb, num_abs, num_lt, num_gt, fracPi2_real, lat, not_true, or_self, if_false,
      num_sin, num_cos, num_sqrt, num_ln, num_sub, num_div, num_mul, num_add, num_powf, num_asin, sub_self, tiny, if_true,
      num_ofScientific, l, not_lt.mpr off, asn, mul_zero, big, z, add_zero]
    refine Eq.trans (congrArg (build (α := ℝ) 9801) ?_) hd
    simp [angle_value, passthrough, length_value, q, measure, b2, b6, LONGITUDE_FALSE_ORIGIN, EASTING_FALSE_ORIGIN]
  · rw [si_of d5]; simp [Measure.scale, UnitOfMeasure.unity, o]
  · have dg : (degree (α := ℝ)).factor = Real.pi / 180 := by
      simp [degree, UnitOfMeasure.degree]; norm_num
    rw [si_of d1, dg]
  · rw [si_of d7]; simp [metre, UnitOfMeasure.metre, o]

end ProjModel.Gen.iso19111.convmethod
