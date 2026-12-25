import ProjProofs.LemmasB
import ProjModel.Gen.projections.sch.s01

/-! # `sch`: the radar coordinates of a local sphere -/

namespace ProjModel.Gen.projections.sch

open Real LemmasB Gen.engine

/-- What `build` stores: a sphere of radius `rcurv`, and the nine numbers of a rotation. -/
structure Sch.Built (o : Sch ℝ) : Prop where
  a : o.sphere.a = o.rcurv
  pos : 0 < o.rcurv
  es : o.sphere.es = 0
  f : o.sphere.f = 0
  ra : o.sphere.ra = 1 / o.rcurv
  rot : ∃ lat lon hdg : ℝ, o.rot = #[cos lat * cos lon, -sin hdg * sin lon - sin lat * cos lon * cos hdg,
    sin lon * cos hdg - sin lat * cos lon * sin hdg, cos lat * sin lon, cos lon * sin hdg - sin lat * sin lon * cos hdg,
    -cos lon * cos hdg - sin lat * sin lon * sin hdg, sin lat, cos lat * cos hdg, cos lat * sin hdg]
  offset : ∃ ox oy oz, o.offset = #[ox, oy, oz]

/-- The matrix of `build` is a rotation: its rows are orthonormal. -/
theorem rows (lat lon hdg : ℝ) :
    let r0 := cos lat * cos lon
    let r1 := -sin hdg * sin lon - sin lat * cos lon * cos hdg
    let r2 := sin lon * cos hdg - sin lat * cos lon * sin hdg
    let r3 := cos lat * sin lon
    let r4 := cos lon * sin hdg - sin lat * sin lon * cos hdg
    let r5 := -cos lon * cos hdg - sin lat * sin lon * sin hdg
    let r6 := sin lat
    let r7 := cos lat * cos hdg
    let r8 := cos lat * sin hdg
    r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 1 ∧ r3 ^ 2 + r4 ^ 2 + r5 ^ 2 = 1 ∧ r6 ^ 2 + r7 ^ 2 + r8 ^ 2 = 1 ∧
      r0 * r3 + r1 * r4 + r2 * r5 = 0 ∧ r0 * r6 + r1 * r7 + r2 * r8 = 0 ∧ r3 * r6 + r4 * r7 + r5 * r8 = 0 := by
  have a := sin_sq_add_cos_sq lat
  have b := sin_sq_add_cos_sq lon
  have c := sin_sq_add_cos_sq hdg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (sin lon ^ 2 + sin lat ^ 2 * cos lon ^ 2) * c + cos lon ^ 2 * a + b
  · linear_combination (cos lon ^ 2 + sin lat ^ 2 * sin lon ^ 2) * c + sin lon ^ 2 * a + b
  · linear_combination cos lat ^ 2 * c + a
  · linear_combination (sin lat ^ 2 - 1) * sin lon * cos lon * c + sin lon * cos lon * a
  · linear_combination -sin lat * cos lat * cos lon * c
  · linear_combination -sin lat * cos lat * sin lon * c

/-- On a sphere, geocentric coordinates to latitude, longitude and height and back lose nothing, but within `1e-6` of
its poles. -/
theorem sphere_back (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (hes : e.es = 0) (hf : e.f = 0) (hra : e.ra = 1 / e.a)
    (x y z : ℝ) (off : 0 < √(x ^ 2 + y ^ 2)) (pole : ¬ √(x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2 + z ^ 2) < 1e-6) :
    let g := cartesian_to_geodetic e x y z
    geodetic_to_cartesian e g.1 g.2.1 g.2.2 = (x, y, z) := by
  set p := √(x ^ 2 + y ^ 2) with hp
  set r := √(x ^ 2 + y ^ 2 + z ^ 2) with hr
  have hp2 : p ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := sq_sqrt (by positivity)
  have hr0 : 0 < r := sqrt_pos.mpr (by nlinarith [sq_nonneg z, pow_pos off 2])
  have k1 : √(x * (1 / e.a) * (x * (1 / e.a)) + y * (1 / e.a) * (y * (1 / e.a))) = p / e.a := by
    rw [show x * (1 / e.a) * (x * (1 / e.a)) + y * (1 / e.a) * (y * (1 / e.a)) = (p / e.a) ^ 2 by
      rw [div_pow, hp2]; field_simp, sqrt_sq (by positivity)]
  have k2 : √(z * (1 / e.a) * (z * (1 / e.a)) + p / e.a * (p / e.a)) = r / e.a := by
    rw [show z * (1 / e.a) * (z * (1 / e.a)) + p / e.a * (p / e.a) = (r / e.a) ^ 2 by
      rw [div_pow, hr2]; field_simp; rw [hp2]; ring, sqrt_sq (by positivity)]
  have hrn : ¬ r / e.a = 0 := by positivity
  have hpn : ¬ p / e.a ≤ 0 := not_le.mpr (by positivity)
  have c1 : p / e.a * (1 / (r / e.a)) = p / r := by field_simp
  have hat : arctan (z * (1 / e.a) / (p / e.a)) = arctan (z / p) := by congr 1; field_simp
  have hsq : √(1 + (z / p) ^ 2) = r / p := by
    rw [show 1 + (z / p) ^ 2 = (r / p) ^ 2 by rw [div_pow, div_pow, hr2]; field_simp; rw [hp2],
      sqrt_sq (by positivity)]
  have hcos : cos (arctan (z / p)) = p / r := by rw [cos_arctan, hsq, one_div_div]
  have hsin : sin (arctan (z / p)) = z / r := by rw [sin_arctan, hsq]; field_simp
  have hne : (⟨x * (1 / e.a), y * (1 / e.a)⟩ : ℂ) ≠ 0 := by
    intro h
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im, mul_eq_zero, one_div, inv_eq_zero, ha.ne', or_false] at a b
    rw [a, b] at hp
    simp at hp
    linarith
  have hnorm : ‖(⟨x * (1 / e.a), y * (1 / e.a)⟩ : ℂ)‖ = p / e.a := by
    rw [Complex.norm_def, Complex.normSq_mk, k1]
  have hcl : cos (Complex.arg ⟨x * (1 / e.a), y * (1 / e.a)⟩) = x / p := by
    rw [Complex.cos_arg hne, hnorm]; field_simp
  have hsl : sin (Complex.arg ⟨x * (1 / e.a), y * (1 / e.a)⟩) = y / p := by
    rw [Complex.sin_arg, hnorm]; field_simp
  have hpole : ¬ p / r < 1.0e-6 := by rw [show (1.0e-6 : ℝ) = 1e-6 by norm_num]; exact pole
  intro g
  have hg : g = (Complex.arg ⟨x * (1 / e.a), y * (1 / e.a)⟩, arctan (z / p), r - e.a) := by
    simp only [g]
    unfold cartesian_to_geodetic
    simp only [Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a', Gen.ellipsoid.Ellipsoid.ra',
      Gen.ellipsoid.Ellipsoid.flattening, Gen.ellipsoid.Ellipsoid.e2s, hes, hf, hra]
    num_goal
    simp only [sub_zero, mul_one, zero_div, zero_mul, add_zero, k1, k2, hrn, not_false_eq_true, ite_true, hpn, ite_false,
      c1, hat, ite_eq_right hpole]
    congr 2
    field_simp
  rw [hg]
  unfold geodetic_to_cartesian
  simp only [Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a', hes]
  num_goal
  simp only [ite_true, hcos, hsin, hcl, hsl, sub_zero, mul_one, add_sub_cancel]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp

/-- `sch` adds no error of its own: the inverse of a forward is what `cart` gives for the geocentric point of the
forward, out of the two axes of the local sphere. -/
theorem Sch.round_trip (self : Sch ℝ) (hb : self.Built) (hm1 : self.frame.fr_meter * self.frame.to_meter = 1)
    (hm2 : self.frame.vfr_meter * self.frame.vto_meter = 1) (c c' : Coord ℝ) (lam phi : ℝ)
    (prep : prepare_forward self.frame c.x c.y = .ok (lam, phi)) (gx gy gz : ℝ)
    (hg : geodetic_to_cartesian self.frame.earth lam phi c.z = (gx, gy, gz)) (px py pz : ℝ)
    (hp : px = Rs.idx self.rot 0 * (gx - Rs.idx self.offset 0) + Rs.idx self.rot 3 * (gy - Rs.idx self.offset 1) +
      Rs.idx self.rot 6 * (gz - Rs.idx self.offset 2) ∧
      py = Rs.idx self.rot 1 * (gx - Rs.idx self.offset 0) + Rs.idx self.rot 4 * (gy - Rs.idx self.offset 1) +
      Rs.idx self.rot 7 * (gz - Rs.idx self.offset 2) ∧
      pz = Rs.idx self.rot 2 * (gx - Rs.idx self.offset 0) + Rs.idx self.rot 5 * (gy - Rs.idx self.offset 1) +
      Rs.idx self.rot 8 * (gz - Rs.idx self.offset 2))
    (off : 0 < √(px ^ 2 + py ^ 2)) (pole : ¬ √(px ^ 2 + py ^ 2) / √(px ^ 2 + py ^ 2 + pz ^ 2) < 1e-6)
    (ok : Sch.forward self c = .ok c') :
    let g := cartesian_to_geodetic self.frame.earth gx gy gz
    let a := finish_angular self.frame g.1 g.2.1
    Sch.inverse self c' = .ok { x := a.1, y := a.2, z := g.2.2, t := c.t } := by
  obtain ⟨ha, hpos, hes, hf, hra, ⟨lat, lon, hdg, hrot⟩, ⟨ox, oy, oz, hoff⟩⟩ := hb
  have hsb := sphere_back self.sphere (ha ▸ hpos) hes hf (by rw [hra, ha]) px py pz off pole
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := rows lat lon hdg
  have i0 : ∀ a b c d e f g h i : ℝ, Rs.idx #[a, b, c, d, e, f, g, h, i] 0 = a ∧ Rs.idx #[a, b, c, d, e, f, g, h, i] 1 = b ∧
      Rs.idx #[a, b, c, d, e, f, g, h, i] 2 = c ∧ Rs.idx #[a, b, c, d, e, f, g, h, i] 3 = d ∧
      Rs.idx #[a, b, c, d, e, f, g, h, i] 4 = e ∧ Rs.idx #[a, b, c, d, e, f, g, h, i] 5 = f ∧
      Rs.idx #[a, b, c, d, e, f, g, h, i] 6 = g ∧ Rs.idx #[a, b, c, d, e, f, g, h, i] 7 = h ∧
      Rs.idx #[a, b, c, d, e, f, g, h, i] 8 = i := fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have j0 : ∀ a b c : ℝ, Rs.idx #[a, b, c] 0 = a ∧ Rs.idx #[a, b, c] 1 = b ∧ Rs.idx #[a, b, c] 2 = c :=
    fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have t1 : ∀ s o : ℝ, self.frame.to_meter * (self.frame.fr_meter * (s + o)) - o = s := by
    intro s o; linear_combination (s + o) * hm1
  have t2 : ∀ s o : ℝ, self.frame.vto_meter * (self.frame.vfr_meter * (s + o)) - o = s := by
    intro s o; linear_combination (s + o) * hm2
  unfold Sch.forward at ok
  simp only [prep, bind, Except.bind, hg] at ok
  num_at ok
  rw [← hp.1, ← hp.2.1, ← hp.2.2] at ok
  generalize cartesian_to_geodetic self.sphere px py pz = s at ok hsb
  simp only [Except.ok.injEq] at ok
  unfold Sch.inverse
  num_goal
  rw [← ok]
  simp only [t1, t2, mul_div_cancel_left₀ _ hpos.ne', hsb]
  obtain ⟨p1, p2, p3⟩ := hp
  simp only [hrot, hoff, (i0 _ _ _ _ _ _ _ _ _).1, (i0 _ _ _ _ _ _ _ _ _).2.1, (i0 _ _ _ _ _ _ _ _ _).2.2.1,
    (i0 _ _ _ _ _ _ _ _ _).2.2.2.1, (i0 _ _ _ _ _ _ _ _ _).2.2.2.2.1, (i0 _ _ _ _ _ _ _ _ _).2.2.2.2.2.1,
    (i0 _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1, (i0 _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1,
    (i0 _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2, (j0 _ _ _).1, (j0 _ _ _).2.1, (j0 _ _ _).2.2] at p1 p2 p3 ⊢
  generalize cos lat * cos lon = r0 at *
  generalize -sin hdg * sin lon - sin lat * cos lon * cos hdg = r1 at *
  generalize sin lon * cos hdg - sin lat * cos lon * sin hdg = r2 at *
  generalize cos lat * sin lon = r3 at *
  generalize cos lon * sin hdg - sin lat * sin lon * cos hdg = r4 at *
  generalize -cos lon * cos hdg - sin lat * sin lon * sin hdg = r5 at *
  generalize sin lat = r6 at *
  generalize cos lat * cos hdg = r7 at *
  generalize cos lat * sin hdg = r8 at *
  have e1 : r0 * px + r1 * py + r2 * pz + ox = gx := by
    rw [p1, p2, p3]; linear_combination (gx - ox) * q1 + (gy - oy) * q4 + (gz - oz) * q5
  have e2 : r3 * px + r4 * py + r5 * pz + oy = gy := by
    rw [p1, p2, p3]; linear_combination (gx - ox) * q4 + (gy - oy) * q2 + (gz - oz) * q6
  have e3 : r6 * px + r7 * py + r8 * pz + oz = gz := by
    rw [p1, p2, p3]; linear_combination (gx - ox) * q5 + (gy - oy) * q6 + (gz - oz) * q3
  rw [e1, e2, e3]

end ProjModel.Gen.projections.sch
