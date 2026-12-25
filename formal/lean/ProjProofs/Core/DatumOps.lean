import ProjProofs.LemmasC
import ProjModel.Gen.engine.datum_ops.s03

/-! # `datum_ops`: Helmert, Molodensky-Badekas, Molodensky, web Mercator -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.datum_ops

open LotC

section
variable (f t p : ℝ)
theorem rot_exact_cf : rotation_matrix f t p .Exact .CoordinateFrame =
    #[#[Real.cos t * Real.cos p, Real.cos f * Real.sin p + Real.sin f * Real.sin t * Real.cos p, Real.sin f * Real.sin p - Real.cos f * Real.sin t * Real.cos p],
      #[-Real.cos t * Real.sin p, Real.cos f * Real.cos p - Real.sin f * Real.sin t * Real.sin p, Real.sin f * Real.cos p + Real.cos f * Real.sin t * Real.sin p],
      #[Real.sin t, -Real.sin f * Real.cos t, Real.cos f * Real.cos t]] := rfl
theorem rot_exact_pv : rotation_matrix f t p .Exact .PositionVector =
    #[#[Real.cos t * Real.cos p, -Real.cos t * Real.sin p, Real.sin t],
      #[Real.cos f * Real.sin p + Real.sin f * Real.sin t * Real.cos p, Real.cos f * Real.cos p - Real.sin f * Real.sin t * Real.sin p, -Real.sin f * Real.cos t],
      #[Real.sin f * Real.sin p - Real.cos f * Real.sin t * Real.cos p, Real.sin f * Real.cos p + Real.cos f * Real.sin t * Real.sin p, Real.cos f * Real.cos t]] := rfl
theorem rot_linear_cf : rotation_matrix f t p .Linear .CoordinateFrame =
    #[#[1, p, -t], #[-p, 1, f], #[t, -f, 1]] := by rw [← one_lit]; rfl
theorem rot_linear_pv : rotation_matrix f t p .Linear .PositionVector =
    #[#[1, -p, t], #[p, 1, -f], #[-t, f, 1]] := by rw [← one_lit]; rfl
end

/-- The inverse of the plane similarity gives the point back, for every angle and every scale but zero. -/
theorem planar_round_trip (now : PlanarNow ℝ) (x y z : ℝ) (hs : now.scale ≠ 0) :
    let q := planar_kernel now x y z .Forward
    planar_kernel now q.1 q.2.1 q.2.2 .Inverse = (x, y, z) := by
  simp only [planar_kernel, num_add, num_sub, num_mul, num_div, num_neg, num_cos, num_sin,
    add_sub_cancel_right, Prod.mk.injEq, and_true]
  have h := Real.sin_sq_add_cos_sq now.theta
  constructor
  · field_simp; linear_combination x * h
  · field_simp; linear_combination y * h

theorem planar_round_trip' (now : PlanarNow ℝ) (x y z : ℝ) (hs : now.scale ≠ 0) :
    let q := planar_kernel now x y z .Inverse
    planar_kernel now q.1 q.2.1 q.2.2 .Forward = (x, y, z) := by
  simp only [planar_kernel, num_add, num_sub, num_mul, num_div, num_neg, num_cos, num_sin, Prod.mk.injEq, and_true]
  have h := Real.sin_sq_add_cos_sq now.theta
  constructor
  · field_simp; linear_combination (x - now.tx) * h
  · field_simp; linear_combination (y - now.ty) * h

/-- `rotation_matrix`, as a matrix of Mathlib. -/
noncomputable def asMatrix (m : Array (Array ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => Rs.idx (Rs.idx m (i : ℕ)) (j : ℕ)

/-- With `+exact` the matrix is a rotation: orthogonal and of determinant 1, under both conventions. -/
theorem rotation_matrix_exact (rx ry rz : ℝ) (c : Convention) :
    asMatrix (rotation_matrix rx ry rz .Exact c) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hx := Real.sin_sq_add_cos_sq rx
  have hy := Real.sin_sq_add_cos_sq ry
  have hz := Real.sin_sq_add_cos_sq rz
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    cases c <;> fin_cases i <;> fin_cases j <;>
      simp [asMatrix, rot_exact_cf, rot_exact_pv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      grind
  · cases c <;> simp [asMatrix, rot_exact_cf, rot_exact_pv, Matrix.det_fin_three] <;> grind

/-- The exact forms undo each other wherever the scale is not zero: `+s` other than `-1000000` ppm. -/
theorem spatial_round_trip_exact (now : SpatialNow ℝ) (x y z : ℝ) (he : now.angles = .Exact)
    (hs : now.ppm ≠ -1000000) :
    let q := spatial_kernel now x y z .Forward
    spatial_kernel now q.1 q.2.1 q.2.2 .Inverse = (x, y, z) := by
  have hf : (1 + now.ppm * (1.0e-6 : ℝ)) ≠ 0 := by
    intro h; apply hs; norm_num at h; linarith
  have hx := Real.sin_sq_add_cos_sq now.rx
  have hy := Real.sin_sq_add_cos_sq now.ry
  have hz := Real.sin_sq_add_cos_sq now.rz
  simp only [spatial_kernel, matvec, num_add, num_sub, num_mul, num_div, num_neg, num_ofScientific,
    show (1.0 : ℝ) = 1 by norm_num, add_sub_cancel_right, mul_div_cancel_left₀ _ hf, Prod.mk.injEq, he]
  cases now.convention <;>
    simp [rot_exact_cf, rot_exact_pv, rot_linear_cf, rot_linear_pv] <;>
    refine ⟨?_, ?_, ?_⟩ <;> grind

/-- With the first order rotation (the default) the inverse is off by `|r|²` times the distance to the pivot. -/
theorem spatial_round_trip_linear (now : SpatialNow ℝ) (x y z : ℝ) (he : now.angles = .Linear)
    (hs : now.ppm ≠ -1000000) :
    let q := spatial_kernel now x y z .Forward
    let p := spatial_kernel now q.1 q.2.1 q.2.2 .Inverse
    (p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2 ≤
      (now.rx ^ 2 + now.ry ^ 2 + now.rz ^ 2) ^ 2 * ((x - now.px) ^ 2 + (y - now.py) ^ 2 + (z - now.pz) ^ 2) := by
  have hf : (1 + now.ppm * (1.0e-6 : ℝ)) ≠ 0 := by
    intro h; apply hs; norm_num at h; linarith
  simp only [spatial_kernel, matvec, num_add, num_sub, num_mul, num_div, num_neg, num_ofScientific,
    show (1.0 : ℝ) = 1 by norm_num, add_sub_cancel_right, mul_div_cancel_left₀ _ hf, he]
  generalize hu : x - now.px = u
  generalize hv : y - now.py = v
  generalize hw : z - now.pz = w
  obtain rfl : x = u + now.px := by linarith
  obtain rfl : y = v + now.py := by linarith
  obtain rfl : z = w + now.pz := by linarith
  have pos : 0 ≤ (now.rx ^ 2 + now.ry ^ 2 + now.rz ^ 2) * (now.rx * u + now.ry * v + now.rz * w) ^ 2 := by positivity
  cases now.convention <;> simp [rot_exact_cf, rot_exact_pv, rot_linear_cf, rot_linear_pv] <;> nlinarith [pos]

/-- The same, for the point the inverse starts from. -/
theorem spatial_round_trip_exact' (now : SpatialNow ℝ) (x y z : ℝ) (he : now.angles = .Exact)
    (hs : now.ppm ≠ -1000000) :
    let q := spatial_kernel now x y z .Inverse
    spatial_kernel now q.1 q.2.1 q.2.2 .Forward = (x, y, z) := by
  have hf : (1 + now.ppm * (1.0e-6 : ℝ)) ≠ 0 := by
    intro h; apply hs; norm_num at h; linarith
  have hx := Real.sin_sq_add_cos_sq now.rx
  have hy := Real.sin_sq_add_cos_sq now.ry
  have hz := Real.sin_sq_add_cos_sq now.rz
  simp only [spatial_kernel, matvec, num_add, num_sub, num_mul, num_div, num_neg, num_ofScientific,
    show (1.0 : ℝ) = 1 by norm_num, add_sub_cancel_right, Prod.mk.injEq, he]
  generalize h1 : (x - now.tx) / (1 + now.ppm * 1.0e-6) = u
  generalize h2 : (y - now.ty) / (1 + now.ppm * 1.0e-6) = v
  generalize h3 : (z - now.tz) / (1 + now.ppm * 1.0e-6) = w
  rw [div_eq_iff hf] at h1 h2 h3
  obtain rfl : x = u * (1 + now.ppm * 1.0e-6) + now.tx := by linarith
  obtain rfl : y = v * (1 + now.ppm * 1.0e-6) + now.ty := by linarith
  obtain rfl : z = w * (1 + now.ppm * 1.0e-6) + now.tz := by linarith
  clear h1 h2 h3
  cases now.convention <;> simp [rot_exact_cf, rot_exact_pv, rot_linear_cf, rot_linear_pv] <;>
    refine ⟨?_, ?_, ?_⟩ <;> rw [mul_comm] <;> congr 1 <;> grind

/-- Scale at the time of the point: what must not vanish for the inverse to exist. -/
def EpochShift.regular (self : EpochShift ℝ) (t : ℝ) : Prop :=
  match self.law with
  | .Planar scale dscale _ _ => scale + dscale * (t - self.t_epoch) ≠ 0
  | .Spatial angles _ ppm dppm _ _ _ _ _ _ _ _ _ =>
    angles = .Exact ∧ ppm + dppm * (t - self.t_epoch) ≠ -1000000

/-- `+proj=helmert +exact`, `+theta` and `+proj=molobadekas +exact`, at any epoch and in any output unit:
the inverse gives the point back, time included. -/
theorem EpochShift.round_trip (self : EpochShift ℝ) (coord q : Gen.engine.Coord ℝ)
    (hu : self.frame.to_meter * self.frame.fr_meter = 1)
    (hv : self.frame.vto_meter * self.frame.vfr_meter = 1)
    (hr : self.regular coord.t) (hq : self.forward coord = .ok q) : self.inverse q = .ok coord := by
  obtain ⟨x, y, z, t⟩ := coord
  simp only [forward, Except.ok.injEq] at hq
  subst hq
  simp only [inverse, Except.ok.injEq]
  have u (a : ℝ) : self.frame.to_meter * (self.frame.fr_meter * a) = a := by rw [← mul_assoc, hu, one_mul]
  have v (a : ℝ) : self.frame.vto_meter * (self.frame.vfr_meter * a) = a := by rw [← mul_assoc, hv, one_mul]
  unfold regular at hr
  cases hl : self.law with
  | Planar scale dscale theta dtheta =>
    simp only [hl] at hr
    simp only [apply, hl, observed_dt, num_isFinite, num_add, num_sub, num_mul, u, v, add_sub_cancel_right, if_true]
    rw [planar_round_trip _ x y z hr]
  | Spatial angles c ppm dppm rx ry rz drx dry drz px py pz =>
    simp only [hl] at hr
    simp only [apply, hl, observed_dt, num_isFinite, num_add, num_sub, num_mul, u, if_true, num_ofScientific, one_lit, one_mul]
    rw [spatial_round_trip_exact _ x y z hr.1 hr.2]

/-- Without `+exact`, the default, the inverse is off by the square of the angles times the distance to the
pivot, whatever the epoch and the scale. -/
theorem EpochShift.round_trip_linear (self : EpochShift ℝ) (coord q p : Gen.engine.Coord ℝ)
    (c : Convention) (ppm dppm rx ry rz drx dry drz px py pz : ℝ)
    (hu : self.frame.to_meter * self.frame.fr_meter = 1)
    (hl : self.law = .Spatial .Linear c ppm dppm rx ry rz drx dry drz px py pz)
    (hs : ppm + dppm * (coord.t - self.t_epoch) ≠ -1000000)
    (hq : self.forward coord = .ok q) (hp : self.inverse q = .ok p) :
    let dt := coord.t - self.t_epoch
    p.t = coord.t ∧ (p.x - coord.x) ^ 2 + (p.y - coord.y) ^ 2 + (p.z - coord.z) ^ 2 ≤
      ((rx + drx * dt) ^ 2 + (ry + dry * dt) ^ 2 + (rz + drz * dt) ^ 2) ^ 2 *
        ((coord.x - px) ^ 2 + (coord.y - py) ^ 2 + (coord.z - pz) ^ 2) := by
  obtain ⟨x, y, z, t⟩ := coord
  have u (a : ℝ) : self.frame.to_meter * (self.frame.fr_meter * a) = a := by rw [← mul_assoc, hu, one_mul]
  simp only [forward, inverse, Except.ok.injEq] at hq hp
  subst hp; subst hq
  simp only [apply, hl, observed_dt, num_isFinite, num_add, num_sub, num_mul, u, if_true, num_ofScientific, one_lit, one_mul, true_and]
  exact spatial_round_trip_linear _ x y z rfl hs

/-- The precomputed matrix of the batches is the kernel of the point by point way, at every epoch. -/
theorem fixed_eq_kernel (shift : EpochShift ℝ) (f : helmert_batch.Fixed ℝ) (h : helmert_batch.Fixed.new shift = some f) :
    ∃ now : SpatialNow ℝ, (∀ x y z, f.forward x y z = spatial_kernel now x y z .Forward) ∧
      (∀ x y z, f.inverse x y z = spatial_kernel now x y z .Inverse) ∧
      ∀ coord : Gen.engine.Coord ℝ, shift.forward coord = .ok
        { x := shift.frame.fr_meter * (f.forward coord.x coord.y coord.z).1,
          y := shift.frame.fr_meter * (f.forward coord.x coord.y coord.z).2.1,
          z := shift.frame.fr_meter * (f.forward coord.x coord.y coord.z).2.2, t := coord.t } := by
  unfold helmert_batch.Fixed.new at h
  cases hl : shift.law with
  | Planar => simp [hl] at h
  | Spatial angles c ppm dppm rx ry rz drx dry drz px py pz =>
    simp only [hl, Id.run, num_eq, num_isFinite] at h
    split_ifs at h with hr
    · simp at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      cases h
      refine ⟨⟨shift.tx, shift.ty, shift.tz, ppm, rx, ry, rz, px, py, pz, angles, c⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
      intro coord
      simp only [EpochShift.forward, EpochShift.apply, hl, num_add, num_mul, h1, h2, h3, h4, h5, h6, h7, zero_lit, zero_mul,
        add_zero, show ∀ a : ℝ, (1.0 : ℝ) * a = a from fun a => by rw [one_lit, one_mul]]
      rfl

/-- Web Mercator: every latitude but the poles comes back. -/
theorem WebMerc.round_trip (self : WebMerc) (lam phi : ℝ) (h : |phi| < Real.pi / 2) :
    ∃ y, WebMerc.forward self lam phi = .ok (lam, y) ∧ WebMerc.inverse self lam y = .ok (lam, phi) := by
  refine ⟨Real.arsinh (Real.tan phi), rfl, ?_⟩
  have := abs_lt.mp h
  have e : Real.arctan (Real.sinh (Real.arsinh (Real.tan phi))) = phi := by
    rw [Real.sinh_arsinh, Real.arctan_tan (by linarith) (by linarith)]
  show Except.ok (lam, Real.arctan (Real.sinh (Real.arsinh (Real.tan phi)))) = _
  rw [e]

/-- And every point of the plane is reached. -/
theorem WebMerc.round_trip' (self : WebMerc) (x y : ℝ) :
    ∃ phi, WebMerc.inverse self x y = .ok (x, phi) ∧ |phi| < Real.pi / 2 ∧ WebMerc.forward self x phi = .ok (x, y) := by
  refine ⟨Real.arctan (Real.sinh y), rfl, abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (Real.sinh y)], Real.arctan_lt_pi_div_two _⟩, ?_⟩
  show Except.ok (x, Real.arsinh (Real.tan (Real.arctan (Real.sinh y)))) = _
  rw [Real.tan_arctan, Real.arsinh_sinh]

/-- The radii of curvature of the code are the ones of the ellipse, the shortcuts of the equator and the poles
included. -/
theorem meridian_eq (a es phi : ℝ) (h1 : es < 1) (hp : |phi| ≤ Real.pi / 2) :
    meridian a es phi = a * (1 - es) / (1 - es * Real.sin phi ^ 2) ^ (3 / 2 : ℝ) := by
  simp only [meridian, Id.run, num_eq, num_ofScientific, num_abs, num_sin, num_sub, num_mul, num_div, num_powf, num_sqrt, one_lit,
    fracPi2_real, show (0.0 : ℝ) = 0 by norm_num]
  split_ifs with h h h
  · subst h; simp [id_pure]
  · subst h; simp [id_pure]
  · have hs : Real.sin phi ^ 2 = 1 := by
      rcases abs_eq (by positivity) |>.mp h with h | h <;> rw [h] <;> simp
    rw [hs]
    have : 0 < 1 - es := by linarith
    simp only [mul_one, pure]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add this, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp
  · simp only [pure]
    norm_num
    congr 2; ring

theorem prime_vertical_eq (a es phi : ℝ) : prime_vertical a es phi = a / √(1 - es * Real.sin phi ^ 2) := by
  simp only [prime_vertical, Id.run, num_eq, num_ofScientific, num_sin, num_sub, num_mul, num_div, num_sqrt, one_lit,
    show (0.0 : ℝ) = 0 by norm_num]
  split_ifs with h
  · subst h; simp
  · simp only [pure]; congr 3; ring

end ProjModel.Gen.engine.datum_ops
