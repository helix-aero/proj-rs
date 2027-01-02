import ProjProofs.Projections.Tpeqd
import ProjProofs.LemmasC
import ProjModel.Gen.projections.tpeqd.s02
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # `tpeqd`: what `build` stores, and the two distances with no side condition -/

namespace ProjModel.Gen.projections.tpeqd

open Real ProjModel.LotA InnerProductGeometry

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- The unit vector of latitude `phi`, longitude `lam`. -/
noncomputable def sphPoint (phi lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos phi * cos lam, cos phi * sin lam, sin phi]

theorem sphPoint_norm (phi lam : ℝ) : ‖sphPoint phi lam‖ = 1 := by
  have h : ‖sphPoint phi lam‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphPoint, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (cos phi) ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi
  nlinarith [norm_nonneg (sphPoint phi lam)]

theorem sphPoint_angle (p l q m : ℝ) :
    angle (sphPoint p l) (sphPoint q m) = arccos (sin p * sin q + cos p * cos q * cos (l - m)) := by
  unfold angle
  rw [sphPoint_norm, sphPoint_norm]
  congr 1
  simp only [sphPoint, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  rw [cos_sub]; ring

theorem scalar_abs_le (p l q m : ℝ) : |sin p * sin q + cos p * cos q * cos (l - m)| ≤ 1 := by
  have h := abs_real_inner_le_norm (sphPoint p l) (sphPoint q m)
  rw [sphPoint_norm, sphPoint_norm, mul_one] at h
  have e : inner ℝ (sphPoint p l) (sphPoint q m) = sin p * sin q + cos p * cos q * cos (l - m) := by
    simp only [sphPoint, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
    rw [cos_sub]; ring
  rwa [e] at h

/-- The `atan2` form of the source is the spherical distance `arccos` of the scalar product. -/
theorem atan2_distance (a b d : ℝ) :
    Complex.arg ⟨sin a * sin b + cos a * cos b * cos d,
        √((cos b * sin d) ^ 2 + (cos a * sin b - sin a * cos b * cos d) ^ 2)⟩ =
      arccos (sin a * sin b + cos a * cos b * cos d) := by
  set c := sin a * sin b + cos a * cos b * cos d with hc
  set s := (cos b * sin d) ^ 2 + (cos a * sin b - sin a * cos b * cos d) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : c ^ 2 + s = 1 := by
    rw [hc, hs]
    linear_combination (cos b ^ 2) * sin_sq_add_cos_sq d + sin_sq_add_cos_sq b +
      (sin b ^ 2 + cos b ^ 2 * cos d ^ 2) * sin_sq_add_cos_sq a
  have hn : ‖(⟨c, √s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show c * c + √s * √s = 1 by rw [mul_self_sqrt hs0, ← sq]; exact h1, sqrt_one]
  have hz : (⟨c, √s⟩ : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  rw [Complex.arg_of_im_nonneg_of_ne_zero (by exact sqrt_nonneg _) hz, hn, div_one]

/-- What `build` puts in the structure: `z0` is the angular distance between the two control points, not 0, and the three
constants that `Tpeqd.distances` assumes are the ones it says. -/
theorem build_ok (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build (α := ℝ) name params frame = .ok (some st)) :
    ∃ (self : Tpeqd ℝ) (p1 l1 p2 l2 z0 : ℝ),
      (∃ o, Gen.engine.Params.radians (α := ℝ) params "lat_1" = .ok o ∧ p1 = o.getD 0) ∧
      (∃ o, Gen.engine.Params.radians (α := ℝ) params "lat_2" = .ok o ∧ p2 = o.getD 0) ∧
      self.dlam2 = Gen.angle.adjlon (l2 - l1) * (1 / 2) ∧
      self.sp1 = sin p1 ∧ self.cp1 = cos p1 ∧ self.sp2 = sin p2 ∧ self.cp2 = cos p2 ∧
      z0 = arccos (sin p1 * sin p2 + cos p1 * cos p2 * cos (Gen.angle.adjlon (l2 - l1))) ∧ z0 ≠ 0 ∧
      self.r2z0 = 1 / 2 / z0 ∧ self.z02 = z0 * z0 ∧ self.hz0 = 1 / 2 * z0 ∧
      self.thz0 = tan self.hz0 ∧ self.rhshz0 = 1 / 2 / sin self.hz0 ∧
      (∃ a12, a12 = Complex.arg ⟨cos p1 * sin p2 - sin p1 * cos p2 * cos (Gen.angle.adjlon (l2 - l1)),
          cos p2 * sin (Gen.angle.adjlon (l2 - l1))⟩ ∧
        self.ca = cos (arcsin (cos p1 * sin a12)) ∧ self.sa = sin (arcsin (cos p1 * sin a12)) ∧
        self.lp = Gen.angle.adjlon (Complex.arg ⟨sin p1, cos p1 * cos a12⟩ - self.hz0) ∧
        self.lamc = π / 2 - Complex.arg ⟨cos a12, sin a12 * sin p1⟩ - self.dlam2) ∧
      st = Gen.engine.classic_step { frame with lam0 := Gen.angle.adjlon (l1 + 1 / 2 * Gen.angle.adjlon (l2 - l1)) } self.toKernel := by
  unfold build at h
  by_cases hn : name ≠ "tpeqd"
  · rw [ite_eq_left hn] at h; cases h
  rw [ite_eq_right hn] at h
  simp only [pure_ok, ok_bind] at h
  match e1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" with
  | .error e => rw [e1] at h; cases h
  | .ok o1 =>
  match e2 : Gen.engine.Params.radians (α := ℝ) params "lon_1" with
  | .error e => rw [e1, e2] at h; cases h
  | .ok o2 =>
  match e3 : Gen.engine.Params.radians (α := ℝ) params "lat_2" with
  | .error e => rw [e1, e2, e3] at h; cases h
  | .ok o3 =>
  match e4 : Gen.engine.Params.radians (α := ℝ) params "lon_2" with
  | .error e => rw [e1, e2, e3, e4] at h; cases h
  | .ok o4 =>
  rw [e1, e2, e3, e4] at h
  simp only [ok_bind, lit0, litHalf, num_sin, num_cos, num_atan2, num_hypot, num_tan, num_eq, num_abs] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i _ hz
  obtain ⟨hz, -⟩ := not_or.mp hz
  rw [atan2_distance] at hz h
  generalize hq : Gen.projmath.aasin (α := ℝ) _ = q at h
  match q, hq with
  | .error e, _ => cases h
  | .ok pp, hq =>
    obtain ⟨-, hpp⟩ := aasin_eq_ok hq
    simp only [mapError_ok, ok_bind, pure_ok] at h
    injection h with h
    injection h with h
    exact ⟨_, o1.getD 0, o2.getD 0, o3.getD 0, o4.getD 0, _, ⟨o1, rfl, rfl⟩, ⟨o3, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
      rfl, hz, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, by rw [hpp], by rw [hpp], rfl, by rw [fracPi2_real]⟩, h.symm⟩

/-- For every projection that `build` makes, the forward never refuses and the plane distances to `(∓z0 / 2, 0)` are the
spherical distances to the two control points: the triangle inequality of the sphere replaces the side condition. -/
theorem built_distances (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build (α := ℝ) name params frame = .ok (some st)) :
    ∃ (self : Tpeqd ℝ) (l0 : ℝ), st = Gen.engine.classic_step { frame with lam0 := l0 } self.toKernel ∧
      ∀ lam phi x y, Tpeqd.forward self lam phi = .ok (x, y) →
        (x + self.hz0) ^ 2 + y ^ 2 = arccos (self.sp1 * sin phi + self.cp1 * cos phi * cos (lam + self.dlam2)) ^ 2 ∧
        (x - self.hz0) ^ 2 + y ^ 2 = arccos (self.sp2 * sin phi + self.cp2 * cos phi * cos (lam - self.dlam2)) ^ 2 := by
  obtain ⟨self, p1, l1, p2, l2, z0, -, -, hd, s1, c1, s2, c2, hz, hz0, h1, h2, h3, -, -, -, hst⟩ := build_ok _ _ _ _ h
  refine ⟨self, _, hst, fun lam phi x y ok => ?_⟩
  obtain ⟨d1, d2, e1, e2, k⟩ := Tpeqd.distances self z0 lam phi x y hz0 h1 h2 h3 ok
  rw [← e1, ← e2]
  refine k ?_
  have hD : Gen.angle.adjlon (l2 - l1) = self.dlam2 - (-self.dlam2) := by rw [hd]; ring
  have a1 : d1 = angle (sphPoint phi lam) (sphPoint p1 (-self.dlam2)) := by
    rw [sphPoint_angle, e1, s1, c1, sub_neg_eq_add]; congr 1; ring
  have a2 : d2 = angle (sphPoint phi lam) (sphPoint p2 self.dlam2) := by
    rw [sphPoint_angle, e2, s2, c2]; congr 1; ring
  have a0 : z0 = angle (sphPoint p2 self.dlam2) (sphPoint p1 (-self.dlam2)) := by
    rw [sphPoint_angle, hz, hD]; congr 1; ring
  have t1 : d1 ≤ d2 + z0 := by rw [a1, a2, a0]; exact angle_le_angle_add_angle _ _ _
  have t2 : d2 ≤ d1 + z0 := by
    rw [a1, a2, a0, angle_comm (sphPoint p2 _) (sphPoint p1 _)]; exact angle_le_angle_add_angle _ _ _
  have t3 : z0 ≤ d2 + d1 := by
    rw [a1, a2, a0, angle_comm (sphPoint phi lam) (sphPoint p2 _)]; exact angle_le_angle_add_angle _ _ _
  have n1 : 0 ≤ d1 := by rw [a1]; exact angle_nonneg _ _
  have n2 : 0 ≤ d2 := by rw [a2]; exact angle_nonneg _ _
  have n0 : 0 ≤ z0 := by rw [a0]; exact angle_nonneg _ _
  have u : d1 ^ 2 ≤ (d2 + z0) ^ 2 := pow_le_pow_left₀ n1 t1 2
  have v : (z0 - d2) ^ 2 ≤ d1 ^ 2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  have w : (z0 ^ 2 - (d1 ^ 2 - d2 ^ 2)) ^ 2 ≤ (2 * z0 * d2) ^ 2 := by
    apply sq_le_sq' <;> nlinarith
  calc _ ≤ (2 * z0 * d2) ^ 2 := w
    _ = _ := by ring

/-- The forward of the formulae never refuses a point when the control points are on the sphere. -/
theorem forward_total (self : Tpeqd ℝ) (p1 p2 lam phi : ℝ) (s1 : self.sp1 = sin p1) (c1 : self.cp1 = cos p1)
    (s2 : self.sp2 = sin p2) (c2 : self.cp2 = cos p2) : ∃ x y, Tpeqd.forward self lam phi = .ok (x, y) := by
  have b : ∀ p m : ℝ, |sin p * sin phi + cos p * cos phi * cos (lam - m)| ≤ 1.00000000000001 := by
    intro p m
    have := scalar_abs_le p m phi lam
    rw [show cos (m - lam) = cos (lam - m) by rw [← cos_neg, neg_sub]] at this
    exact this.trans (by norm_num)
  have q1 := b p1 (-self.dlam2)
  rw [sub_neg_eq_add] at q1
  have q2 := b p2 self.dlam2
  unfold Tpeqd.forward acos_or
  simp only [num_sin, num_cos, s1, c1, s2, c2, pure_ok]
  rw [aacos_ok q1, aacos_ok q2]
  simp only [mapError_ok, ok_bind]
  split <;> exact ⟨_, _, rfl⟩

/-- The same control point twice is refused. -/
theorem build_same_point (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (o1 o2 o3 o4 : Option ℝ)
    (e1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" = .ok o1)
    (e2 : Gen.engine.Params.radians (α := ℝ) params "lon_1" = .ok o2)
    (e3 : Gen.engine.Params.radians (α := ℝ) params "lat_2" = .ok o3)
    (e4 : Gen.engine.Params.radians (α := ℝ) params "lon_2" = .ok o4)
    (hp : o1.getD 0 = o3.getD 0) (hl : o2.getD 0 = o4.getD 0) :
    build (α := ℝ) "tpeqd" params frame = .error (.IllegalValue "lat_1") := by
  unfold build
  rw [ite_eq_right (by simp)]
  simp only [pure_ok, ok_bind]
  rw [e1, e2, e3, e4]
  simp only [ok_bind, lit0, num_eq]
  rw [ite_eq_left ⟨hp, hl⟩]; rfl

theorem adjlon_turns (x : ℝ) : ∃ k : ℤ, Gen.angle.adjlon x = x - k * (2 * π) := by
  unfold Gen.angle.adjlon
  simp only [num_abs, num_pi, num_floor, ProjModel.LotC.tau_real]
  split
  · exact ⟨0, by simp⟩
  · refine ⟨⌊(x + π) / (2 * π)⌋, ?_⟩
    show x + π - 2 * π * _ - π = _
    ring

/-- The plane point `(-z0 / 2, 0)`, image of the first control point, is sent by the inverse back to the first control
point: its latitude exactly, its longitude `-dlam2` up to a whole turn. Excluded: the first point on the equator with an
azimuth of exactly ±90°, where the two `atan2` of the setup are of `(0, 0)` over the reals. -/
theorem inverse_first_point (self : Tpeqd ℝ) (p1 a12 h : ℝ) (hk0 : sin p1 ≠ 0 ∨ cos a12 ≠ 0) (hp : |p1| < π / 2) (h0 : 0 < h) (h1 : h < π / 2)
    (e3 : self.hz0 = h) (e4 : self.thz0 = tan h) (e5 : self.rhshz0 = 1 / 2 / sin h)
    (ca : self.ca = cos (arcsin (cos p1 * sin a12))) (sa : self.sa = sin (arcsin (cos p1 * sin a12)))
    (lp : self.lp = Gen.angle.adjlon (Complex.arg ⟨sin p1, cos p1 * cos a12⟩ - self.hz0))
    (lc : self.lamc = π / 2 - Complex.arg ⟨cos a12, sin a12 * sin p1⟩ - self.dlam2) :
    ∃ lam, Tpeqd.inverse self (-h) 0 = .ok (lam, p1) ∧ cos lam = cos (-self.dlam2) ∧ sin lam = sin (-self.dlam2) := by
  have hpi := pi_pos
  have cp := cos_pos_of_abs hp
  have sh : 0 < sin h := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  set v := cos p1 * sin a12 with hv
  have vb : |v| ≤ 1 := by
    rw [hv, abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_sin_le_one _)
  obtain ⟨v1, v2⟩ := abs_le.mp vb
  have sa' : self.sa = v := by rw [sa, sin_arcsin v1 v2]
  set k := √(1 - v ^ 2) with hk
  have ca' : self.ca = k := by rw [ca, cos_arcsin]
  have k2 : k ^ 2 = sin p1 ^ 2 + (cos p1 * cos a12) ^ 2 := by
    rw [hk, sq_sqrt (by nlinarith [(sq_le_one_iff_abs_le_one v).mpr vb]), hv]
    linear_combination -(sin_sq_add_cos_sq p1) - cos p1 ^ 2 * sin_sq_add_cos_sq a12
  have kp : 0 < k := by
    have q : 0 < sin p1 ^ 2 + (cos p1 * cos a12) ^ 2 := by
      rcases hk0 with z | z
      · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero z) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (mul_ne_zero cp.ne' z))
    rw [← k2] at q
    exact lt_of_le_of_ne (hk ▸ sqrt_nonneg _) (fun z => by rw [← z] at q; norm_num at q)
  set z1 : ℂ := ⟨sin p1, cos p1 * cos a12⟩ with hz1
  have n1 : ‖z1‖ = k := by
    rw [Complex.norm_def, hz1, Complex.normSq_mk]
    rw [show sin p1 * sin p1 + cos p1 * cos a12 * (cos p1 * cos a12) = k ^ 2 by rw [k2]; ring, sqrt_sq kp.le]
  have c1 : k * cos z1.arg = sin p1 := by rw [← n1]; exact Complex.norm_mul_cos_arg z1
  have s1 : k * sin z1.arg = cos p1 * cos a12 := by rw [← n1]; exact Complex.norm_mul_sin_arg z1
  set z2 : ℂ := ⟨cos a12, sin a12 * sin p1⟩ with hz2
  have n2 : ‖z2‖ = k := by
    rw [Complex.norm_def, hz2, Complex.normSq_mk]
    rw [show cos a12 * cos a12 + sin a12 * sin p1 * (sin a12 * sin p1) = k ^ 2 by
      rw [k2]; linear_combination (sin p1 ^ 2) * sin_sq_add_cos_sq a12 - (cos a12 ^ 2) * sin_sq_add_cos_sq p1,
      sqrt_sq kp.le]
  have c2 : k * cos z2.arg = cos a12 := by rw [← n2]; exact Complex.norm_mul_cos_arg z2
  have s2 : k * sin z2.arg = sin a12 * sin p1 := by rw [← n2]; exact Complex.norm_mul_sin_arg z2
  obtain ⟨m, hm⟩ := adjlon_turns (z1.arg - h)
  have side : -h - self.lp = -z1.arg + m * (2 * π) := by rw [lp, e3, hm]; ring
  have cz2 : √((0 : ℝ) ^ 2 + (-h - h) ^ 2) = 2 * h := by
    rw [show (0 : ℝ) ^ 2 + (-h - h) ^ 2 = (2 * h) ^ 2 by ring, sqrt_sq (by linarith)]
  have cz1 : √((0 : ℝ) ^ 2 + (-h + h) ^ 2) = 0 := by
    rw [show (0 : ℝ) ^ 2 + (-h + h) ^ 2 = 0 by ring, sqrt_zero]
  have hs : (1 + cos (2 * h)) * tan h = 2 * cos h * sin h := by
    rw [cos_two_mul, tan_eq_sin_div_cos]; field_simp; ring
  have hd : 1 - cos (2 * h) = 2 * sin h * sin h := by rw [cos_two_mul]; linear_combination (-2) * sin_sq_add_cos_sq h
  have lq : Complex.arg ⟨2 * cos h * sin h, 2 * sin h * sin h⟩ = h := by
    have := arg_polar (r := 2 * sin h) (t := h) (by positivity) (by linarith) (by linarith)
    rw [show (⟨2 * cos h * sin h, 2 * sin h * sin h⟩ : ℂ) = ⟨2 * sin h * cos h, 2 * sin h * sin h⟩ by
      apply Complex.ext <;> simp <;> ring]
    exact this
  have hy : √((tan h * (1 + cos (2 * h))) ^ 2 + (1 - cos (2 * h)) ^ 2) * (1 / 2 / sin h) = 1 := by
    rw [mul_comm (tan h), hs, hd]
    rw [show (2 * cos h * sin h) ^ 2 + (2 * sin h * sin h) ^ 2 = (2 * sin h) ^ 2 by
      linear_combination (4 * sin h ^ 2) * sin_sq_add_cos_sq h, sqrt_sq (by positivity)]
    field_simp
  have acos1 : acos_or (1 : ℝ) = .ok 0 := by
    unfold acos_or; rw [aacos_ok (by rw [abs_one]; norm_num), arccos_one]; rfl
  have asin1 : asin_or (sin p1) = .ok p1 := by
    have b := abs_lt.mp hp
    unfold asin_or
    rw [aasin_of_le_one (abs_sin_le_one _), arcsin_sin b.1.le b.2.le]; rfl
  have cside : cos (-h - self.lp) = cos z1.arg := by rw [side, cos_add_int_mul_two_pi, cos_neg]
  have sside : sin (-h - self.lp) = -sin z1.arg := by rw [side, sin_add_int_mul_two_pi, sin_neg]
  have latq : self.sa * sin (0 : ℝ) + self.ca * cos 0 * cos (-h - self.lp) = sin p1 := by
    rw [cside, sin_zero, cos_zero, ca', mul_zero, zero_add, mul_one, c1]
  refine ⟨Complex.arg ⟨self.sa * cos 0 * cos (-h - self.lp) - self.ca * sin 0, cos 0 * sin (-h - self.lp)⟩ + self.lamc,
    ?_, ?_⟩
  · have latq' : self.sa * 0 + self.ca * 1 * cos (-h - self.lp) = sin p1 := by
      rw [cside, ca', mul_zero, zero_add, mul_one, c1]
    unfold Tpeqd.inverse
    simp only [e3, e4, e5, lit0, num_hypot, num_cos, num_atan2, num_sin, cz1, cz2, cos_zero, sin_zero, hs, hd, lq]
    have hy' : √((tan h * (1 + cos (2 * h))) ^ 2 + (2 * sin h * sin h) ^ 2) * (1 / 2 / sin h) = 1 := by
      rw [← hd]; exact hy
    change (acos_or (√((tan h * (1 + cos (2 * h))) ^ 2 + (2 * sin h * sin h) ^ 2) * (1 / 2 / sin h)) >>= _) = _
    rw [hy', acos1]
    simp only [ok_bind]
    rw [ite_eq_right (show ¬((0 : ℝ) < 0) from lt_irrefl 0)]
    simp only [pure_ok, ok_bind, sin_zero, cos_zero]
    change (asin_or (self.sa * 0 + self.ca * 1 * cos (-h - self.lp)) >>= _) = _
    rw [latq', asin1]
    rfl
  · set t := Complex.arg ⟨self.sa * cos 0 * cos (-h - self.lp) - self.ca * sin 0, cos 0 * sin (-h - self.lp)⟩ with ht
    have re : self.sa * cos 0 * cos (-h - self.lp) - self.ca * sin 0 = cos p1 * cos (z2.arg - π / 2) := by
      rw [cside, cos_zero, sin_zero, mul_zero, sub_zero, mul_one, sa', hv, cos_sub_pi_div_two]
      have : k * (sin a12 * cos z1.arg) = k * sin z2.arg := by rw [s2, ← c1]; ring
      linear_combination cos p1 * mul_left_cancel₀ kp.ne' this
    have im : cos 0 * sin (-h - self.lp) = cos p1 * sin (z2.arg - π / 2) := by
      rw [sside, cos_zero, one_mul, sin_sub_pi_div_two]
      have : k * sin z1.arg = k * (cos p1 * cos z2.arg) := by rw [s1, ← c2]; ring
      linear_combination -(mul_left_cancel₀ kp.ne' this)
    rw [re, im] at ht
    have nz : ‖(⟨cos p1 * cos (z2.arg - π / 2), cos p1 * sin (z2.arg - π / 2)⟩ : ℂ)‖ = cos p1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      rw [show cos p1 * cos (z2.arg - π / 2) * (cos p1 * cos (z2.arg - π / 2)) +
          cos p1 * sin (z2.arg - π / 2) * (cos p1 * sin (z2.arg - π / 2)) = cos p1 ^ 2 by
        linear_combination (cos p1 ^ 2) * sin_sq_add_cos_sq (z2.arg - π / 2), sqrt_sq cp.le]
    have ct : cos p1 * cos t = cos p1 * cos (z2.arg - π / 2) := by
      have := Complex.norm_mul_cos_arg (⟨cos p1 * cos (z2.arg - π / 2), cos p1 * sin (z2.arg - π / 2)⟩ : ℂ)
      rw [nz, ← ht] at this; exact this
    have st' : cos p1 * sin t = cos p1 * sin (z2.arg - π / 2) := by
      have := Complex.norm_mul_sin_arg (⟨cos p1 * cos (z2.arg - π / 2), cos p1 * sin (z2.arg - π / 2)⟩ : ℂ)
      rw [nz, ← ht] at this; exact this
    have ct := mul_left_cancel₀ cp.ne' ct
    have st' := mul_left_cancel₀ cp.ne' st'
    have tot : t + self.lamc = (t - (z2.arg - π / 2)) + (-self.dlam2) := by rw [lc]; ring
    have c0 : cos (t - (z2.arg - π / 2)) = 1 := by
      rw [cos_sub, ct, st']; linear_combination sin_sq_add_cos_sq (z2.arg - π / 2)
    have s0 : sin (t - (z2.arg - π / 2)) = 0 := by rw [sin_sub, ct, st']; ring
    rw [tot, cos_add, sin_add, c0, s0]; constructor <;> ring

end ProjModel.Gen.projections.tpeqd
