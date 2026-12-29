import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.s2.s01

/-! # `s2`: the latitude on the sphere and back -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.s2

open LotC
open ProjModel.Gen.ellipsoid

/-- The geodetic latitude of the sphere latitude of `phi` is `phi`, on a sphere and on an ellipsoid. -/
theorem S2.geodetic_of_sphere_latitude (self : S2 ℝ) (phi : ℝ) (ha : 0 < Ellipsoid.a' self.frame.earth)
    (hb : 0 < Ellipsoid.b self.frame.earth) (h0 : -(Real.pi / 2) < phi) (h1 : phi < Real.pi / 2) :
    self.geodetic_latitude (self.sphere_latitude phi) = phi := by
  have zero : (0.0 : ℝ) = 0 := by norm_num
  unfold S2.geodetic_latitude S2.sphere_latitude
  by_cases es : Num.eq (Ellipsoid.es' self.frame.earth) (0.0 : ℝ)
  · simp only [es, ite_true, id_run, pure]
  simp only [es, ite_false, id_run, pure, bind]
  generalize Ellipsoid.a' self.frame.earth = a at ha ⊢
  generalize Ellipsoid.b self.frame.earth = b at hb ⊢
  set r := b / a with hr
  have rp : 0 < r := div_pos hb ha
  have br : b = r * a := by rw [hr]; field_simp
  set t := Real.tan phi with ht
  have e1 : (Num.tan phi : ℝ) = t := rfl
  have e2 : ∀ x : ℝ, (Num.atan x : ℝ) = Real.arctan x := fun _ => rfl
  have e3 : ∀ x : ℝ, (Num.sqrt x : ℝ) = Real.sqrt x := fun _ => rfl
  have e4 : ∀ x : ℝ, (Num.tan x : ℝ) = Real.tan x := fun _ => rfl
  have c : (r * r * t * (r * r * t) + r * r) = (r * r) * (r * r * (t * t) + 1) := by ring
  simp only [e1, e2, e3, e4, num_mul, num_div, num_add, num_sub, Real.tan_arctan]
  set s := Real.sqrt (r * r * (t * t) + 1) with hs
  have q : 0 < r * r * (t * t) + 1 := by nlinarith [mul_nonneg (mul_self_nonneg r) (mul_self_nonneg t)]
  have sp : 0 < s := Real.sqrt_pos.mpr q
  have ss : s * s = r * r * (t * t) + 1 := Real.mul_self_sqrt q.le
  have root : Real.sqrt (r * r * t * (r * r * t) + r * r) = r * s := by
    rw [c, Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self rp.le]
  rw [root]
  have xa : b / (r * s) = a / s := by rw [br]; field_simp
  rw [xa]
  have leg : a * a - a / s * (a / s) = (a * r * |t| / s) * (a * r * |t| / s) := by
    have sq : (a * r * |t| / s) * (a * r * |t| / s) = (a * r * t / s) * (a * r * t / s) := by
      have : |t| * |t| = t * t := abs_mul_abs_self t
      calc _ = a * r * (a * r) * (|t| * |t|) / (s * s) := by ring
        _ = _ := by rw [this]; ring
    rw [sq]
    field_simp
    linear_combination ss
  have nn : 0 ≤ a * r * |t| / s := by positivity
  rw [leg, Real.sqrt_mul_self nn]
  have quo : a * r * |t| / s / (r * (a / s)) = |t| := by field_simp
  rw [quo]
  have sign : Real.arctan (r * r * t) < 0 ↔ phi < 0 := by
    rw [Real.arctan_lt_zero]
    have rr : 0 < r * r := mul_pos rp rp
    constructor
    · intro h
      by_contra n
      have : 0 ≤ t := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (not_lt.mp n) h1.le
      exact absurd h (not_lt.mpr (mul_nonneg rr.le this))
    · intro h
      have : t < 0 := Real.tan_neg_of_neg_of_pi_div_two_lt h h0
      exact mul_neg_of_pos_of_neg rr this
  have back : Real.arctan t = phi := Real.arctan_tan h0 h1
  by_cases neg : phi < 0
  · have tn : t < 0 := Real.tan_neg_of_neg_of_pi_div_two_lt neg h0
    have d : decide (Real.arctan (r * r * t) < (0.0 : ℝ)) = true := by
      rw [zero]; exact decide_eq_true (sign.mpr neg)
    simp only [d, ite_true, num_neg, abs_of_neg tn, Real.arctan_neg, neg_neg, back]
  · have tn : 0 ≤ t := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (not_lt.mp neg) h1.le
    have d : decide (Real.arctan (r * r * t) < (0.0 : ℝ)) = false := by
      rw [zero]; exact decide_eq_false (fun h => neg (sign.mp h))
    simp only [d, Bool.false_eq_true, ite_false, abs_of_nonneg tn, back]

/-- `st_to_uv` undoes `uv_to_st`, except for the tangent mapping, which adds `TAN_EPS`. -/
theorem st_uv_of_lat (u : ℝ) (uv : Uv) (huv : uv ≠ .Tangent) : st_to_uv (uv_to_st u uv) uv = u := by
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  have three : (3.0 : ℝ) = 3 := by norm_num
  have four : (4.0 : ℝ) = 4 := by norm_num
  have e3 : ∀ x : ℝ, (Num.sqrt x : ℝ) = Real.sqrt x := fun _ => rfl
  unfold st_to_uv uv_to_st
  cases uv
  · simp only [num_mul, num_add, num_sub, half, one, two]
    ring
  · simp only [num_mul, num_add, num_sub, num_div, e3, zero, half, one, three, four]
    by_cases p : u ≥ 0
    · rw [ite_eq_left p]
      have q : (0 : ℝ) ≤ 1 + 3 * u := by linarith
      have r := Real.mul_self_sqrt q
      have big : 1 ≤ Real.sqrt (1 + 3 * u) := Real.one_le_sqrt.mpr (by linarith)
      rw [ite_eq_left (show 1 / 2 * Real.sqrt (1 + 3 * u) ≥ 1 / 2 by linarith)]
      linear_combination (1 / 3 : ℝ) * r
    · rw [ite_eq_right p]
      have q : (0 : ℝ) ≤ 1 - 3 * u := by linarith [not_le.mp p]
      have r := Real.mul_self_sqrt q
      have big : 1 < Real.sqrt (1 - 3 * u) := Real.lt_sqrt_of_sq_lt (by linarith [not_le.mp p])
      rw [ite_eq_right (show ¬ 1 - 1 / 2 * Real.sqrt (1 - 3 * u) ≥ 1 / 2 by intro h; linarith)]
      linear_combination (-1 / 3 : ℝ) * r
  · exact absurd rfl huv
  · rfl

/-- How far the point `(x, y, z)` is on the side of the face. -/
def front (face : ℤ) (x y z : ℝ) : ℝ :=
  match face with | 0 => x | 1 => y | 2 => z | 3 => -x | 4 => -y | _ => -z

private theorem major_eq (u v k : ℝ) (k0 : 0 < k) (h : 1 + u * u + v * v = (1 / k) ^ 2) :
    (1.0 : ℝ) / Num.sqrt ((1.0 : ℝ) + u * u + v * v) = k := by
  have one : (1.0 : ℝ) = 1 := by norm_num
  have es : ∀ x : ℝ, (Num.sqrt x : ℝ) = Real.sqrt x := fun _ => rfl
  rw [one, es, h, Real.sqrt_sq (by positivity), one_div_one_div]

/-- A unit vector in front of a face is recovered from its face coordinates. -/
theorem xyz_uv_of_lat (face : ℤ) (f0 : 0 ≤ face) (f5 : face ≤ 5) (x y z : ℝ) (unit : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (h : 0 < front face x y z) :
    face_uv_to_xyz face (xyz_to_face_uv face x y z).1 (xyz_to_face_uv face x y z).2 = (x, y, z) := by
  interval_cases face <;> simp only [front] at h <;>
    simp only [xyz_to_face_uv, face_uv_to_xyz, num_mul, num_add, num_div, num_neg]
  · have ne : x ≠ 0 := by intro e; simp [e] at h
    rw [major_eq (y / x) (z / x) x h (by field_simp; linear_combination unit)]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> field_simp
  · have ne : y ≠ 0 := by intro e; simp [e] at h
    rw [major_eq (-x / y) (z / y) y h (by field_simp; linear_combination unit)]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> field_simp
  · have ne : z ≠ 0 := by intro e; simp [e] at h
    rw [major_eq (-x / z) (-y / z) z h (by field_simp; linear_combination unit)]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> field_simp
  · have ne : x ≠ 0 := by intro e; simp [e] at h
    rw [major_eq (z / x) (y / x) (-x) h (by field_simp; linear_combination unit)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp
  · have ne : y ≠ 0 := by intro e; simp [e] at h
    rw [major_eq (z / y) (-x / y) (-y) h (by field_simp; linear_combination unit)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp
  · have ne : z ≠ 0 := by intro e; simp [e] at h
    rw [major_eq (-y / z) (-x / z) (-z) h (by field_simp; linear_combination unit)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp

/-- `unit_inverse` undoes `unit_forward` for a point in front of the face (every mapping but the tangent one). -/
theorem S2.unit_round_trip (self : S2 ℝ) (f0 : 0 ≤ self.face) (f5 : self.face ≤ 5) (huv : self.uv ≠ .Tangent)
    (ha : 0 < Ellipsoid.a' self.frame.earth) (hb : 0 < Ellipsoid.b self.frame.earth) (lam phi : ℝ)
    (l0 : -Real.pi < lam) (l1 : lam ≤ Real.pi) (h0 : -(Real.pi / 2) < phi) (h1 : phi < Real.pi / 2)
    (inFront : 0 < front self.face (Real.cos (self.sphere_latitude phi) * Real.cos lam)
      (Real.cos (self.sphere_latitude phi) * Real.sin lam) (Real.sin (self.sphere_latitude phi))) :
    (do let p ← self.unit_forward lam phi; self.unit_inverse p.1 p.2) = .ok (lam, phi) := by
  have ec : ∀ x : ℝ, (Num.cos x : ℝ) = Real.cos x := fun _ => rfl
  have esin : ∀ x : ℝ, (Num.sin x : ℝ) = Real.sin x := fun _ => rfl
  have eac : ∀ x : ℝ, (Num.acos x : ℝ) = Real.arccos x := fun _ => rfl
  have half : (Rs.fracPi2 : ℝ) = Real.pi / 2 := by
    show Real.pi / (2.0 : ℝ) = Real.pi / 2
    norm_num
  have back := S2.geodetic_of_sphere_latitude self phi ha hb h0 h1
  have lat : -(Real.pi / 2) < self.sphere_latitude phi ∧ self.sphere_latitude phi < Real.pi / 2 := by
    unfold S2.sphere_latitude
    split_ifs
    · exact ⟨h0, h1⟩
    · exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  unfold S2.unit_forward S2.unit_inverse
  generalize self.sphere_latitude phi = q at back lat inFront ⊢
  have cq : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo ⟨lat.1, lat.2⟩
  have unit : (Real.cos q * Real.cos lam) ^ 2 + (Real.cos q * Real.sin lam) ^ 2 + Real.sin q ^ 2 = 1 := by
    linear_combination (Real.cos q ^ 2) * Real.sin_sq_add_cos_sq lam + Real.sin_sq_add_cos_sq q
  have xyz := xyz_uv_of_lat self.face f0 f5 _ _ _ unit inFront
  simp only [bind, Except.bind, st_uv_of_lat _ _ huv, ec, esin, eac, half, num_mul, num_sub, num_neg, num_atan2, xyz]
  have ac : Real.arccos (-Real.sin q) - Real.pi / 2 = q := by
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_sin lat.1.le lat.2.le]
    ring
  have ar : Complex.arg ⟨Real.cos q * Real.cos lam, Real.cos q * Real.sin lam⟩ = lam := by
    have e : (⟨Real.cos q * Real.cos lam, Real.cos q * Real.sin lam⟩ : ℂ)
        = (Real.cos q : ℂ) * (Complex.cos lam + Complex.sin lam * Complex.I) := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]
    rw [e]
    exact Complex.arg_mul_cos_add_sin_mul_I cq ⟨l0, l1⟩
  rw [ac, back, ar]

/-- The whole step: without `+geoc` or `+over`, with units that invert each other, `inverse` undoes `forward`,
height and time included, for a point in front of the face. -/
theorem S2.round_trip_answers (self : S2 ℝ) (f0 : 0 ≤ self.face) (f5 : self.face ≤ 5) (huv : self.uv ≠ .Tangent)
    (ha : 0 < Ellipsoid.a' self.frame.earth) (hb : 0 < Ellipsoid.b self.frame.earth)
    (hg : self.frame.geoc = false) (ho : self.frame.over = false)
    (hm : self.frame.to_meter * self.frame.fr_meter = 1) (vm : self.frame.vto_meter * self.frame.vfr_meter = 1)
    (c : Gen.engine.Coord ℝ) (l0 : -Real.pi < c.x) (l1 : c.x ≤ Real.pi)
    (h0 : -(Real.pi / 2) < c.y) (h1 : c.y < Real.pi / 2)
    (inFront : 0 < front self.face (Real.cos (self.sphere_latitude c.y) * Real.cos c.x)
      (Real.cos (self.sphere_latitude c.y) * Real.sin c.x) (Real.sin (self.sphere_latitude c.y))) :
    (do let p ← self.forward c; self.inverse p) = .ok c := by
  have key := S2.unit_round_trip self f0 f5 huv ha hb c.x c.y l0 l1 h0 h1 inFront
  have half : (Rs.fracPi2 : ℝ) = Real.pi / 2 := by
    show Real.pi / (2.0 : ℝ) = Real.pi / 2
    norm_num
  have ab : ∀ x : ℝ, (Num.abs x : ℝ) = |x| := fun _ => rfl
  have inside : ¬ Num.abs c.y > (Rs.fracPi2 : ℝ) := by
    rw [ab, half]
    exact not_lt.mpr (abs_le.mpr ⟨h0.le, h1.le⟩)
  have prep : self.prepare c.x c.y = .ok (c.x, c.y) := by
    unfold S2.prepare
    simp only [num_isFinite, not_true, or_self, ite_false, ite_eq_right inside, hg, ho, Bool.false_eq_true,
      not_false_eq_true, ite_true, LemmasB.adjlon_id (abs_le.mpr ⟨l0.le, l1⟩), bind, Except.bind, pure, Except.pure]
  unfold S2.unit_forward at key
  unfold S2.forward S2.inverse
  simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, prep, bind, Except.bind, pure, Except.pure] at key ⊢
  have unscale : ∀ s o : ℝ, self.frame.to_meter * (self.frame.fr_meter * (s + o)) - o = s := by
    intro s o
    linear_combination (s + o) * hm
  have vert : self.frame.vto_meter * (self.frame.vfr_meter * (c.z + self.frame.z0)) - self.frame.z0 = c.z := by
    linear_combination (c.z + self.frame.z0) * vm
  simp only [num_mul, num_add, num_sub, unscale, vert, key, hg, Bool.false_eq_true, ite_false]

end ProjModel.Gen.projections.s2
