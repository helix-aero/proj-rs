import ProjProofs.Core.Ellipsoid
import ProjProofs.Core.Frame
import ProjModel.Gen.projections.s2.s01

/-! # `s2`: the cube faces of the S2 grid -/

namespace ProjModel.Gen.projections.s2

open Real LemmasB

/-- The four `UVtoST` maps are undone; the tangent one up to the factor `1 + TAN_EPS` that Google's S2 puts there. -/
theorem st_uv (u : ℝ) (uv : Uv) :
    st_to_uv (uv_to_st u uv) uv = if uv = .Tangent then u * (1 + TAN_EPS) else u := by
  have h05 : ∀ v : ℝ, 0 ≤ v → 1 / 2 ≤ 1 / 2 * √(1 + 3 * v) := by
    intro v hv
    have : 1 ≤ √(1 + 3 * v) := one_le_sqrt.mpr (by linarith)
    linarith
  unfold st_to_uv uv_to_st
  cases uv
  · num_goal; simp
  · num_goal
    try simp only [show (3.0 : ℝ) = 3 by norm_num]
    split
    · rename_i h
      rw [ite_eq_left (h05 u h)]
      have := sq_sqrt (show 0 ≤ 1 + 3 * u by linarith)
      try simp only [reduceCtorEq, ite_false]
      linear_combination this / 3
    · rename_i h
      have h1 : 0 < -u := by linarith [not_le.mp h]
      have h2 : ¬ 1 / 2 ≤ 1 - 1 / 2 * √(1 - 3 * u) := by
        have : 1 < √(1 - 3 * u) := by rw [lt_sqrt (by norm_num)]; linarith
        linarith
      rw [ite_eq_right h2]
      have := sq_sqrt (show 0 ≤ 1 - 3 * u by linarith)
      try simp only [reduceCtorEq, ite_false]
      linear_combination -this / 3
  · num_goal
    have : π / 2 * (2 * Rs.frac1Pi * (arctan u + π / 4)) - π / 4 = arctan u := by
      have hf : (Rs.frac1Pi : ℝ) = 1 / π := by show (1.0 : ℝ) / π = 1 / π; norm_num
      rw [hf]
      have := pi_ne_zero
      field_simp
      ring
    rw [this, tan_arctan]
    ring
  · rfl

/-- The axis a face looks along: positive on the half of the sphere the face can show. -/
noncomputable def axis (face : Int) (x y z : ℝ) : ℝ :=
  match face with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => -x
  | 4 => -y
  | _ => -z

/-- A point of the unit sphere on the side of the face comes back from its face coordinates. -/
theorem xyz_uv (face : Int) (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (side : 0 < axis face x y z) :
    face_uv_to_xyz face (xyz_to_face_uv face x y z).1 (xyz_to_face_uv face x y z).2 = (x, y, z) := by
  have key : ∀ a b c : ℝ, a ≠ 0 → a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      √(1 + b / a * (b / a) + c / a * (c / a)) = 1 / |a| := by
    intro a b c ha hs
    rw [show 1 + b / a * (b / a) + c / a * (c / a) = (1 / |a|) ^ 2 by
      rw [div_pow, sq_abs]; field_simp; linarith]
    exact sqrt_sq (by positivity)
  unfold axis at side
  split at side
  · unfold face_uv_to_xyz xyz_to_face_uv
    num_goal
    rw [key x y z side.ne' h, abs_of_pos side]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · unfold face_uv_to_xyz xyz_to_face_uv
    num_goal
    rw [key y (-x) z side.ne' (by linarith [neg_sq x]), abs_of_pos side]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · unfold face_uv_to_xyz xyz_to_face_uv
    num_goal
    rw [key z (-x) (-y) side.ne' (by linarith [neg_sq x, neg_sq y]), abs_of_pos side]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · have hx : x < 0 := by linarith
    have hx0 := hx.ne
    unfold face_uv_to_xyz xyz_to_face_uv
    num_goal
    rw [key x z y hx.ne (by linarith), abs_of_neg hx]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · have hy : y < 0 := by linarith
    have hy0 := hy.ne
    unfold face_uv_to_xyz xyz_to_face_uv
    num_goal
    rw [key y z (-x) hy.ne (by linarith [neg_sq x]), abs_of_neg hy]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · have hz : z < 0 := by linarith
    have hz0 := hz.ne
    unfold face_uv_to_xyz xyz_to_face_uv
    num_goal
    rw [key z (-y) (-x) hz.ne (by linarith [neg_sq x, neg_sq y]), abs_of_neg hz]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The latitude on the sphere goes back to the geodetic one, sphere or ellipsoid. -/
theorem S2.latitude_round_trip (self : S2 ℝ) (hv : self.frame.earth.Valid) (phi : ℝ) (hp : |phi| < π / 2) :
    S2.geodetic_latitude self (S2.sphere_latitude self phi) = phi := by
  obtain ⟨ha, -, f0, f1, -, -, -, -, -⟩ := hv
  have hm := abs_lt.mp hp
  unfold S2.geodetic_latitude S2.sphere_latitude
  simp only [Id.run, Gen.ellipsoid.Ellipsoid.b, Gen.ellipsoid.Ellipsoid.a', Gen.ellipsoid.Ellipsoid.es']
  num_goal
  by_cases hes : self.frame.earth.es = 0
  · simp only [hes, ite_true]
  simp only [hes, ite_false]
  generalize self.frame.earth.a = a at *
  generalize self.frame.earth.f = f at *
  have hr : a * (1 - f) / a = 1 - f := by field_simp
  have hr0 : 0 < 1 - f := by linarith
  rw [hr, tan_arctan]
  generalize 1 - f = r at *
  set t := tan phi with ht
  have hd : 0 < √(r * r * t * (r * r * t) + r * r) := sqrt_pos.mpr (by nlinarith [mul_pos hr0 hr0, mul_self_nonneg (r * r * t)])
  have hd' : √(r * r * t * (r * r * t) + r * r) = r * √(1 + r ^ 2 * t ^ 2) := by
    rw [show r * r * t * (r * r * t) + r * r = r ^ 2 * (1 + r ^ 2 * t ^ 2) by ring, sqrt_mul (sq_nonneg r), sqrt_sq hr0.le]
  have hq : 0 < √(1 + r ^ 2 * t ^ 2) := sqrt_pos.mpr (by positivity)
  have hq2 : √(1 + r ^ 2 * t ^ 2) ^ 2 = 1 + r ^ 2 * t ^ 2 := sq_sqrt (by positivity)
  have hxa : a * r / √(r * r * t * (r * r * t) + r * r) = a / √(1 + r ^ 2 * t ^ 2) := by rw [hd']; field_simp
  have hs : √(a * a - a / √(1 + r ^ 2 * t ^ 2) * (a / √(1 + r ^ 2 * t ^ 2))) = a * r * |t| / √(1 + r ^ 2 * t ^ 2) := by
    rw [show a * a - a / √(1 + r ^ 2 * t ^ 2) * (a / √(1 + r ^ 2 * t ^ 2)) = (a * r * |t| / √(1 + r ^ 2 * t ^ 2)) ^ 2 by
      rw [div_pow, mul_pow, sq_abs, hq2]
      have h0 : 1 + r ^ 2 * t ^ 2 ≠ 0 := by positivity
      rw [show a / √(1 + r ^ 2 * t ^ 2) * (a / √(1 + r ^ 2 * t ^ 2)) = a ^ 2 / √(1 + r ^ 2 * t ^ 2) ^ 2 by field_simp, hq2]
      field_simp; ring]
    exact sqrt_sq (by positivity)
  rw [hxa, hs, show a * r * |t| / √(1 + r ^ 2 * t ^ 2) / (r * (a / √(1 + r ^ 2 * t ^ 2))) = |t| by field_simp]
  have htp : arctan t = phi := arctan_tan (by linarith) (by linarith)
  rcases lt_or_ge t 0 with h | h
  · have : arctan (r * r * t) < 0 := arctan_lt_zero.mpr (by nlinarith [mul_pos hr0 hr0])
    simp only [this, decide_true, ite_true]
    rw [abs_of_neg h, arctan_neg, neg_neg, htp]
  · have : ¬ arctan (r * r * t) < 0 := not_lt.mpr (arctan_nonneg.mpr (by positivity))
    simp only [this, decide_false, Bool.false_eq_true, ite_false]
    rw [abs_of_nonneg h, htp]

/-- The whole step, on the sphere or the ellipsoid, for the three maps without `TAN_EPS`: every point on the side of the
face comes back, height and time untouched. -/
theorem S2.round_trip (self : S2 ℝ) (hv : self.frame.earth.Valid) (huv : self.uv ≠ .Tangent)
    (hm1 : self.frame.fr_meter * self.frame.to_meter = 1) (hm2 : self.frame.vfr_meter * self.frame.vto_meter = 1)
    (hg : self.frame.geoc = false) (c : Gen.engine.Coord ℝ) (h1 : -π < c.x) (h2 : c.x ≤ π) (hp : |c.y| < π / 2)
    (side : 0 < axis self.face (cos (S2.sphere_latitude self c.y) * cos c.x)
      (cos (S2.sphere_latitude self c.y) * sin c.x) (sin (S2.sphere_latitude self c.y)))
    (c' : Gen.engine.Coord ℝ) (ok : S2.forward self c = .ok c') : S2.inverse self c' = .ok c := by
  have hprep : S2.prepare self c.x c.y = .ok (c.x, c.y) := by
    unfold S2.prepare
    dsimp only
    rw [Gen.engine.latitude_gate_ok c.y hp.le]
    num_goal
    simp only [hg, Bool.false_eq_true, ite_false, adjlon_id (abs_le.mpr ⟨h1.le, h2⟩), ite_self, bind, Except.bind]
  have hlat : |S2.sphere_latitude self c.y| < π / 2 := by
    unfold S2.sphere_latitude
    num_goal
    split
    · exact hp
    · exact abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  have hback := S2.latitude_round_trip self hv c.y hp
  have hst : ∀ u, st_to_uv (uv_to_st u self.uv) self.uv = u := fun u => by rw [st_uv, ite_eq_right huv]
  unfold S2.forward at ok
  rw [hprep] at ok
  num_at ok
  generalize S2.sphere_latitude self c.y = β at *
  have hsph : (cos β * cos c.x) ^ 2 + (cos β * sin c.x) ^ 2 + sin β ^ 2 = 1 := by
    linear_combination cos β ^ 2 * sin_sq_add_cos_sq c.x + sin_sq_add_cos_sq β
  have hxyz := xyz_uv self.face _ _ _ hsph side
  generalize hu : xyz_to_face_uv self.face (cos β * cos c.x) (cos β * sin c.x) (sin β) = uv at *
  simp only [or_self, ite_false, Except.ok.injEq] at ok
  have t1 : ∀ s o : ℝ, self.frame.to_meter * (self.frame.fr_meter * (s + o)) - o = s := by
    intro s o; linear_combination (s + o) * hm1
  have t2 : ∀ s o : ℝ, self.frame.vto_meter * (self.frame.vfr_meter * (s + o)) - o = s := by
    intro s o; linear_combination (s + o) * hm2
  unfold S2.inverse S2.unit_inverse
  num_goal
  rw [← ok]
  simp only [or_self, ite_false, t1, t2, hst, hxyz, hg, Bool.false_eq_true]
  have harc : arccos (-sin β) - π / 2 = β := by
    rw [arccos_neg, arccos_eq_pi_div_two_sub_arcsin, arcsin_sin' hlat.le]; ring
  rw [harc, hback, arg_of (r := cos β) (cos_pos' hlat) rfl rfl h1 h2]

end ProjModel.Gen.projections.s2
