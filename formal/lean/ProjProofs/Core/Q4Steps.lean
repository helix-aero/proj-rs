import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.gie
import ProjModel.Gen.root
import ProjModel.Gen.engine.s03

/-! # `gie::transform`, angles written as text, the plane inverse of `cart` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Steps

open LotC

section any
variable {α : Type} [Num α]

/-- The operation of a block without candidates is the one it was given, and `NoInverse` when there is none. -/
theorem q4_gie_operation (s : Gen.gie.OpState α) (h : s.candidates = none) :
    (s.operation = none → Gen.gie.operation_of s = .error .NoInverse) ∧ ∀ op, s.operation = some op → Gen.gie.operation_of s = .ok op := by
  constructor
  · intro k; unfold Gen.gie.operation_of; rw [h]; dsimp only; rw [k]; rfl
  · intro op k; unfold Gen.gie.operation_of; rw [h]; dsimp only; rw [k]; rfl

/-- A point of a test file goes through the operation of the block, or through the candidate chosen for this point, in the direction asked: without an operation
the refusal is the one of the choice, and the two angles of the point are turned into radians exactly when this direction reads radians. -/
theorem q4_gie_transform (s : Gen.gie.OpState α) : (∀ e, Gen.gie.operation_of s = .error e → Gen.gie.transform s = .error e) ∧
    ∀ op, Gen.gie.operation_of s = .ok op → ∃ c, Gen.gie.transform s = (if s.inverse = true then op.inverse c else op.forward c) ∧
      (op.angular_input s.inverse = true → c = Gen.gie.deg_to_rad s.accepted) ∧ (op.angular_input s.inverse = false → c = s.accepted) := by
  constructor
  · intro e h; unfold Gen.gie.transform; rw [h]; rfl
  · intro op h
    refine ⟨if op.angular_input s.inverse = true then Gen.gie.deg_to_rad s.accepted else s.accepted, ?_, fun k => by rw [ite_eq_left k], fun k => by rw [ite_eq_right (by simp [k])]⟩
    unfold Gen.gie.transform; rw [h]; rfl

theorem q4_dropWs_append (w t : List Char) (h : ∀ c ∈ w, Rs.isWs c = true) : Rs.dropWs (w ++ t) = Rs.dropWs t := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold Rs.dropWs at ih ⊢
    rw [List.cons_append, List.dropWhile_cons, ite_eq_left (h a (by simp))]
    exact ih fun c hc => h c (by simp [hc])

theorem q4_trim_blanks (w v : List Char) (t : String) (hw : ∀ c ∈ w, Rs.isWs c = true) (hv : ∀ c ∈ v, Rs.isWs c = true) :
    Rs.trim (String.ofList (w ++ t.toList ++ v)) = Rs.trim t := by
  unfold Rs.trim Rs.trimEnd Rs.trimStart
  simp only [String.toList_ofList, List.append_assoc]
  rw [q4_dropWs_append w _ hw]
  congr 2
  by_cases h : ∀ c ∈ t.toList, Rs.isWs c = true
  · have e1 : Rs.dropWs (t.toList ++ v) = [] := by
      unfold Rs.dropWs; rw [List.dropWhile_eq_nil_iff]
      intro c hc; rcases List.mem_append.1 hc with hc | hc
      · exact h c hc
      · exact hv c hc
    have e2 : Rs.dropWs t.toList = [] := by unfold Rs.dropWs; rw [List.dropWhile_eq_nil_iff]; exact h
    rw [e1, e2]
  · have e : Rs.dropWs (t.toList ++ v) = Rs.dropWs t.toList ++ v := by
      unfold Rs.dropWs; rw [List.dropWhile_append, ite_eq_right]
      simpa using h
    rw [e, List.reverse_append, q4_dropWs_append _ _ (fun c hc => hv c (List.mem_reverse.1 hc))]

/-- The blanks around an angle change nothing to its value, nor to its refusal. -/
theorem q4_parse_dms_degrees (w v : List Char) (t : String) (hw : ∀ c ∈ w, Rs.isWs c = true) (hv : ∀ c ∈ v, Rs.isWs c = true) :
    Gen.engine.parse_dms_degrees (α := α) (String.ofList (w ++ t.toList ++ v)) = Gen.engine.parse_dms_degrees (α := α) t := by
  unfold Gen.engine.parse_dms_degrees; rw [q4_trim_blanks w v t hw hv]

/-- The path the crate tells for its batches is one of four names; a processor it has no name for is `portable`. -/
theorem q4_batch_path : Gen.root.batch_path (α := α) ∈ ["avx512", "avx2", "neon", "portable"] ∧
    (Gen.root.batch_path (α := α) ≠ "portable" → Gen.root.batch_path (α := α) = Gen.simd.batch_path (α := α)) := by
  unfold Gen.root.batch_path
  split <;> simp_all

/-- A step that is not a pipeline has no message for a failure of its inverse. -/
theorem q4_failure_message (op : Gen.engine.Operation α) (c : Gen.engine.Coord α) (h : op.step.pipeline_failure c true = none) :
    op.failure_message c .Inverse = none := by
  unfold Gen.engine.Operation.failure_message Gen.log_channel.muted
  simp [h]

end any

/-- The plane inverse of `cart` reads a point of the equatorial plane: its longitude is its direction, and its latitude is 0 as soon as it is out of the ring of
the centres of curvature (`p > es * a`). -/
theorem q4_cart_unit_inverse (s : Gen.engine.CartStep ℝ) (x y : ℝ) (ha : 0 < s.frame.earth.ra) (hf : s.frame.earth.f < 1)
    (hp : s.frame.earth.es < √(x ^ 2 + y ^ 2) * s.frame.earth.ra) (he : 0 ≤ s.frame.earth.es) :
    s.unit_inverse x y = .ok (Complex.arg ⟨x, y⟩, 0) := by
  set E := s.frame.earth with hE
  have l0 : (0.0 : ℝ) = 0 := by norm_num
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have p1 : √(x * E.ra * (x * E.ra) + y * E.ra * (y * E.ra)) = √(x ^ 2 + y ^ 2) * E.ra := by
    rw [show x * E.ra * (x * E.ra) + y * E.ra * (y * E.ra) = (x ^ 2 + y ^ 2) * E.ra ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
  set p := √(x ^ 2 + y ^ 2) * E.ra with hpd
  have p0 : 0 < p := lt_of_le_of_lt he hp
  have b0 : 0 < 1 - E.f := by linarith
  have pb : 0 < p * (1 - E.f) := mul_pos p0 b0
  have n1 : √(0 * E.ra * (0 * E.ra) + p * (1 - E.f) * (p * (1 - E.f))) = p * (1 - E.f) := by
    rw [show 0 * E.ra * (0 * E.ra) + p * (1 - E.f) * (p * (1 - E.f)) = (p * (1 - E.f)) ^ 2 by ring, Real.sqrt_sq pb.le]
  have key : ∃ h, Gen.engine.cartesian_to_geodetic E x y (0.0 : ℝ) = (Complex.arg ⟨x, y⟩, 0, h) := by
    unfold Gen.engine.cartesian_to_geodetic
    simp only [num_add, num_sub, num_mul, num_div, num_neg, num_lt, num_le, num_ge, num_gt, num_sqrt, num_eq, num_ofScientific, num_atan, num_atan2, num_abs, l0, l1,
      Gen.ellipsoid.Ellipsoid.ra', Gen.ellipsoid.Ellipsoid.flattening, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a', p1, n1, ← hpd, pb.ne',
      not_false_eq_true, ite_true, mul_one_div_cancel pb.ne']
    have x0 : 0 < p - E.es * 1 * 1 * 1 := by linarith
    have y0 : 0 * E.ra + Gen.ellipsoid.Ellipsoid.e2s E * (1 - E.f) * (0 * E.ra * (1 / (p * (1 - E.f)))) * (0 * E.ra * (1 / (p * (1 - E.f)))) *
        (0 * E.ra * (1 / (p * (1 - E.f)))) = 0 := by ring
    have x1 : √(0 * 0 + (p - E.es * 1 * 1 * 1) * (p - E.es * 1 * 1 * 1)) ≠ 0 := by
      rw [show 0 * 0 + (p - E.es * 1 * 1 * 1) * (p - E.es * 1 * 1 * 1) = (p - E.es * 1 * 1 * 1) ^ 2 by ring, Real.sqrt_sq x0.le]; exact x0.ne'
    simp only [y0, not_le.2 x0, x1, ite_false, not_false_eq_true, ite_true, zero_div, Real.arctan_zero]
    refine ⟨_, Prod.ext ?_ (Prod.ext rfl rfl)⟩
    show Complex.arg ⟨x * E.ra, y * E.ra⟩ = Complex.arg ⟨x, y⟩
    rw [show (⟨x * E.ra, y * E.ra⟩ : ℂ) = (E.ra : ℂ) * ⟨x, y⟩ by apply Complex.ext <;> simp <;> ring, Complex.arg_real_mul _ ha]
  obtain ⟨h, hk⟩ := key
  unfold Gen.engine.CartStep.unit_inverse
  rw [← hE, hk]

end ProjModel.Q4Steps
