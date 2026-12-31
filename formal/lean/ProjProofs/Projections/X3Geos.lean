import ProjProofs.LemmasB
import ProjModel.Gen.projections.geos.s02

/-! # `geos`: the two angles at which the satellite looks at the place, and what the Earth hides -/

namespace ProjModel.X3Geos

noncomputable section

open Real LemmasB ProjModel.Gen.projections

abbrev V := ℝ × ℝ × ℝ

/-- The point of the ellipsoid of half-axes `1` and `√(1 - es)`, of latitude `phi`. -/
def spot (es lam phi : ℝ) : V :=
  (1 / √(1 - es * sin phi ^ 2) * cos phi * cos lam, 1 / √(1 - es * sin phi ^ 2) * cos phi * sin lam,
    1 / √(1 - es * sin phi ^ 2) * (1 - es) * sin phi)

def Inside (es : ℝ) (p : V) : Prop := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / (1 - es) < 1

def Hides (es : ℝ) (eye p : V) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Inside es (p + t • (eye - p))

/-- What `build` stores: `es = 0` on the sphere, `radius_g_1` the height of the satellite in radii of the Earth. -/
structure GeosStored (o : geos.Geos ℝ) (es : ℝ) : Prop where
  es0 : 0 ≤ es
  es1 : es < 1
  sphere : o.ellips = false → es = 0
  radius_p : o.radius_p = √(1 - es)
  radius_p2 : o.radius_p2 = 1 - es
  radius_p_inv2 : o.radius_p_inv2 = 1 / (1 - es)
  h : 0 < o.radius_g_1
  radius_g : o.radius_g = 1 + o.radius_g_1

def eye (o : geos.Geos ℝ) : V := (1 + o.radius_g_1, 0, 0)

theorem x3_g_w_pos {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (phi : ℝ) : 0 < 1 - es * sin phi ^ 2 := by
  nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]

theorem x3_g_on {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (lam phi : ℝ) :
    (spot es lam phi).1 ^ 2 + (spot es lam phi).2.1 ^ 2 + (spot es lam phi).2.2 ^ 2 / (1 - es) = 1 := by
  have hw := x3_g_w_pos h0 h1 phi
  have hb : 0 < 1 - es := by linarith
  obtain ⟨w, hwd⟩ : ∃ w, w = √(1 - es * sin phi ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwd]; exact sqrt_pos.mpr hw
  have hw2 : w ^ 2 = 1 - es * sin phi ^ 2 := by rw [hwd]; exact sq_sqrt hw.le
  simp only [spot, ← hwd]
  field_simp
  linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi - hw2

/-- On the axis of the satellite, at the distance `g`, the ellipsoid hides a point of itself exactly when the point is
behind the plane of the horizon. -/
theorem x3_g_hides_iff {es : ℝ} (h1 : es < 1) (g : ℝ) (p : V)
    (on : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / (1 - es) = 1) : Hides es (g, 0, 0) p ↔ g * p.1 < 1 := by
  have hb : 0 < 1 - es := by linarith
  obtain ⟨a, b, c⟩ := p
  simp only at on ⊢
  set N := (g - a) ^ 2 + b ^ 2 + c ^ 2 / (1 - es) with hN
  have hN0 : 0 ≤ N := by positivity
  have key : ∀ t : ℝ, Inside es ((a, b, c) + t • ((g, 0, 0) - (a, b, c))) ↔ 1 + 2 * t * (g * a - 1) + t ^ 2 * N < 1 := by
    intro t
    have : (a + t * (g - a)) ^ 2 + (b + t * (0 - b)) ^ 2 + (c + t * (0 - c)) ^ 2 / (1 - es) =
        1 + 2 * t * (g * a - 1) + t ^ 2 * N := by
      rw [hN]
      have e : (c + t * (0 - c)) ^ 2 / (1 - es) = (1 - t) ^ 2 * (c ^ 2 / (1 - es)) := by ring
      rw [e]
      linear_combination (1 - 2 * t) * on
    simp only [Inside, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [this]
  constructor
  · rintro ⟨t, h0, _, h⟩
    rw [key] at h
    by_contra hc
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr (not_lt.mp hc)), mul_nonneg (sq_nonneg t) hN0]
  · intro h
    set d := 1 - g * a with hd
    have hd0 : 0 < d := by linarith
    refine ⟨d / (N + d + 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
    rw [key]
    have e : 1 + 2 * (d / (N + d + 1)) * (g * a - 1) + (d / (N + d + 1)) ^ 2 * N =
        1 - d ^ 2 / (N + d + 1) ^ 2 * (N + 2 * d + 2) := by
      rw [show g * a - 1 = -d by rw [hd]; ring]; field_simp; ring
    rw [e]
    have : 0 < d ^ 2 / (N + d + 1) ^ 2 * (N + 2 * d + 2) := by positivity
    linarith

/-- The parametric form of the code gives the point of the geodetic latitude `phi`. -/
theorem x3_g_param {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (lam phi : ℝ) (hp : |phi| < π / 2) :
    let t := arctan ((1 - es) * tan phi)
    let r := √(1 - es) / √((√(1 - es) * cos t) ^ 2 + sin t ^ 2)
    (r * cos lam * cos t, r * sin lam * cos t, r * sin t) = spot es lam phi := by
  intro t r
  have hc := cos_pos' hp
  have hb : 0 < 1 - es := by linarith
  have hw := x3_g_w_pos h0 h1 phi
  have hc2 := sin_sq_add_cos_sq phi
  obtain ⟨m, hmd⟩ : ∃ m, m = √(cos phi ^ 2 + ((1 - es) * sin phi) ^ 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hmd]; positivity
  obtain ⟨w, hwd⟩ : ∃ w, w = √(1 - es * sin phi ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwd]; exact sqrt_pos.mpr hw
  have hw2 : w ^ 2 = 1 - es * sin phi ^ 2 := by rw [hwd]; exact sq_sqrt hw.le
  obtain ⟨b, hbd⟩ : ∃ b, b = √(1 - es) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbd]; exact sqrt_pos.mpr hb
  have hb2 : b ^ 2 = 1 - es := by rw [hbd]; exact sq_sqrt hb.le
  have es1 : √(1 + ((1 - es) * tan phi) ^ 2) = m / cos phi := by
    rw [show 1 + ((1 - es) * tan phi) ^ 2 = (cos phi ^ 2 + ((1 - es) * sin phi) ^ 2) / cos phi ^ 2 by
      rw [tan_eq_sin_div_cos]; field_simp, sqrt_div' _ (sq_nonneg _), sqrt_sq hc.le, ← hmd]
  have ct : cos t = cos phi / m := by
    simp only [t, cos_arctan, es1]; field_simp
  have st : sin t = (1 - es) * sin phi / m := by
    simp only [t]
    rw [sin_arctan, es1, tan_eq_sin_div_cos]; field_simp
  have hr : r = m / w := by
    have : (√(1 - es) * cos t) ^ 2 + sin t ^ 2 = (b * w / m) ^ 2 := by
      rw [ct, st, ← hbd]
      field_simp
      rw [hw2, hb2]
      linear_combination (1 - es) * hc2
    simp only [r]
    rw [this, sqrt_sq (by positivity), ← hbd]
    field_simp
  simp only [spot, ct, st, hr, ← hwd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp

theorem x3_g_raw (o : geos.Geos ℝ) (es : ℝ) (hb : GeosStored o es) (lam phi : ℝ) (hp : |phi| < π / 2) :
    let p := spot es lam phi
    let u := 1 + o.radius_g_1 - p.1
    o.forward lam phi = if (1 + o.radius_g_1) * p.1 < 1 then .error Gen.engine.TransformError.OutsideDomain
      else .ok (if o.flip_axis = true
        then (o.radius_g_1 * arctan (p.2.1 / √(p.2.2 ^ 2 + u ^ 2)), o.radius_g_1 * arctan (p.2.2 / u))
        else (o.radius_g_1 * arctan (p.2.1 / u), o.radius_g_1 * arctan (p.2.2 / √(p.2.1 ^ 2 + u ^ 2)))) := by
  obtain ⟨h0, h1, hs, e1, e2, e3, hh, e4⟩ := hb
  have hbp : 0 < 1 - es := by linarith
  have on := x3_g_on h0 h1 lam phi
  intro p u
  have test : ∀ a b c : ℝ, (a, b, c) = p →
      ((1 + o.radius_g_1 - a) * a - b * b - c * c * (1 / (1 - es)) < 0 ↔ (1 + o.radius_g_1) * p.1 < 1) := by
    intro a b c h
    have h' : a ^ 2 + b ^ 2 + c ^ 2 / (1 - es) = 1 := by
      have : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / (1 - es) = 1 := on
      rw [← h] at this; exact this
    have e : (1 + o.radius_g_1 - a) * a - b * b - c * c * (1 / (1 - es)) = (1 + o.radius_g_1) * a - 1 := by
      rw [show c * c * (1 / (1 - es)) = c ^ 2 / (1 - es) by ring]; linear_combination -h'
    rw [e, ← h, sub_neg]
  have both : ∀ a b c : ℝ, (a, b, c) = p →
      (if (1 + o.radius_g_1 - a) * a - b * b - c * c * (1 / (1 - es)) < 0 then
        (.error Gen.engine.TransformError.OutsideDomain : Except Gen.engine.TransformError (ℝ × ℝ))
      else .ok (if o.flip_axis = true
        then (o.radius_g_1 * arctan (b / √(c ^ 2 + (1 + o.radius_g_1 - a) ^ 2)),
          o.radius_g_1 * arctan (c / (1 + o.radius_g_1 - a)))
        else (o.radius_g_1 * arctan (b / (1 + o.radius_g_1 - a)),
          o.radius_g_1 * arctan (c / √(b ^ 2 + (1 + o.radius_g_1 - a) ^ 2))))) =
      if (1 + o.radius_g_1) * p.1 < 1 then .error Gen.engine.TransformError.OutsideDomain
      else .ok (if o.flip_axis = true
        then (o.radius_g_1 * arctan (p.2.1 / √(p.2.2 ^ 2 + u ^ 2)), o.radius_g_1 * arctan (p.2.2 / u))
        else (o.radius_g_1 * arctan (p.2.1 / u), o.radius_g_1 * arctan (p.2.2 / √(p.2.1 ^ 2 + u ^ 2)))) := by
    intro a b c h
    have t := test a b c h
    simp only [t]
    simp only [u, ← h]
  unfold geos.Geos.forward
  by_cases hel : o.ellips = true
  · simp only [hel, e1, e2, e3, e4]
    num_goal
    refine Eq.trans ?_ (both _ _ _ (x3_g_param h0 h1 lam phi hp))
    congr 1
  · rw [Bool.not_eq_true] at hel
    have hz := hs hel
    simp only [hel, e3, e4]
    num_goal
    refine Eq.trans ?_ (both (cos lam * cos phi) (sin lam * cos phi) (sin phi) ?_)
    · congr 1
    · simp only [p, spot, hz, zero_mul, sub_zero, sqrt_one, div_one, one_mul, mul_comm]

/-- `geos`, ellipsoid and sphere, both sweep axes, `|phi| < 90` degrees: a place is refused exactly when the Earth is
between it and the satellite. -/
theorem x3_geos_refused (o : geos.Geos ℝ) (es : ℝ) (hb : GeosStored o es) (lam phi : ℝ) (hp : |phi| < π / 2) :
    o.forward lam phi = .error Gen.engine.TransformError.OutsideDomain ↔ Hides es (eye o) (spot es lam phi) := by
  rw [eye, x3_g_hides_iff hb.es1 _ _ (x3_g_on hb.es0 hb.es1 lam phi), x3_g_raw o es hb lam phi hp]
  constructor
  · intro h
    by_contra hc
    rw [ite_eq_right hc] at h
    cases h
  · intro h; rw [ite_eq_left h]

theorem x3_g_turn {u s : ℝ} (hu : 0 < u) : √(s ^ 2 + u ^ 2) * cos (arctan (s / u)) = u ∧
    √(s ^ 2 + u ^ 2) * sin (arctan (s / u)) = s ∧ 0 < √(s ^ 2 + u ^ 2) := by
  have h : √(1 + (s / u) ^ 2) = √(s ^ 2 + u ^ 2) / u := by
    rw [show 1 + (s / u) ^ 2 = (s ^ 2 + u ^ 2) / u ^ 2 by field_simp; ring, sqrt_div' _ (sq_nonneg _), sqrt_sq hu.le]
  have hp : 0 < √(s ^ 2 + u ^ 2) := by positivity
  rw [cos_arctan, sin_arctan, h]
  refine ⟨?_, ?_, hp⟩ <;> field_simp

/-- `geos`, ellipsoid and sphere, `|phi| < 90` degrees: the drawn coordinates divided by the height of the satellite are
the two angles that turn the axis from the satellite to the centre of the Earth into the line of sight of the place:
with the sweep axis y, `x` in the plane of the equator then `y` towards the north; with the sweep axis x, `y` first. -/
theorem x3_geos_sight (o : geos.Geos ℝ) (es : ℝ) (hb : GeosStored o es) (lam phi x y : ℝ) (hp : |phi| < π / 2)
    (ok : o.forward lam phi = .ok (x, y)) :
    ∃ d : ℝ, 0 < d ∧ |x / o.radius_g_1| < π / 2 ∧ |y / o.radius_g_1| < π / 2 ∧
      spot es lam phi - eye o = d • (if o.flip_axis = true
        then (-(cos (x / o.radius_g_1) * cos (y / o.radius_g_1)), sin (x / o.radius_g_1),
          cos (x / o.radius_g_1) * sin (y / o.radius_g_1))
        else (-(cos (y / o.radius_g_1) * cos (x / o.radius_g_1)), cos (y / o.radius_g_1) * sin (x / o.radius_g_1),
          sin (y / o.radius_g_1))) := by
  have hh := hb.h
  have on := x3_g_on hb.es0 hb.es1 lam phi
  have hbp : 0 < 1 - es := by linarith [hb.es1]
  rw [x3_g_raw o es hb lam phi hp] at ok
  simp only [eye]
  generalize spot es lam phi = p at *
  obtain ⟨a, b, c⟩ := p
  simp only at on ok ⊢
  have ha : a ≤ 1 := by
    have : 0 ≤ c ^ 2 / (1 - es) := by positivity
    nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have hu : 0 < 1 + o.radius_g_1 - a := by linarith
  split at ok
  · cases ok
  have lt : ∀ t : ℝ, |arctan t| < π / 2 := fun t => abs_lt.mpr ⟨neg_pi_div_two_lt_arctan t, arctan_lt_pi_div_two t⟩
  have eq : a - (1 + o.radius_g_1) = -(1 + o.radius_g_1 - a) := by ring
  by_cases hf : o.flip_axis = true
  · simp only [hf, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    have hx : x / o.radius_g_1 = arctan (b / √(c ^ 2 + (1 + o.radius_g_1 - a) ^ 2)) := by rw [← ok.1]; field_simp
    have hy : y / o.radius_g_1 = arctan (c / (1 + o.radius_g_1 - a)) := by rw [← ok.2]; field_simp
    obtain ⟨c1, s1, p1⟩ := x3_g_turn (s := c) hu
    obtain ⟨c2, s2, p2⟩ := x3_g_turn (s := b) p1
    refine ⟨_, p2, by rw [hx]; exact lt _, by rw [hy]; exact lt _, ?_⟩
    rw [hx, hy]
    simp only [Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, sub_zero, Prod.mk.injEq]
    refine ⟨?_, s2.symm, ?_⟩
    · rw [mul_neg, ← mul_assoc, c2, c1, eq]
    · rw [← mul_assoc, c2, s1]
  · simp only [hf, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    have hx : x / o.radius_g_1 = arctan (b / (1 + o.radius_g_1 - a)) := by rw [← ok.1]; field_simp
    have hy : y / o.radius_g_1 = arctan (c / √(b ^ 2 + (1 + o.radius_g_1 - a) ^ 2)) := by rw [← ok.2]; field_simp
    obtain ⟨c1, s1, p1⟩ := x3_g_turn (s := b) hu
    obtain ⟨c2, s2, p2⟩ := x3_g_turn (s := c) p1
    refine ⟨_, p2, by rw [hx]; exact lt _, by rw [hy]; exact lt _, ?_⟩
    rw [hx, hy]
    simp only [Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, sub_zero, Prod.mk.injEq]
    refine ⟨?_, ?_, s2.symm⟩
    · rw [mul_neg, ← mul_assoc, c2, c1, eq]
    · rw [← mul_assoc, c2, s1]

/-- `+proj=geos`, ellipsoid or sphere, any sweep: every step built holds constants for which the theorems above are true. -/
theorem x3_geos_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (h0 : 0 ≤ frame.earth.es) (h1 : frame.earth.es < 1) (hb : geos.build "geos" params frame = .ok (some step)) :
    ∃ o : geos.Geos ℝ, step = Gen.engine.classic_step frame o.toKernel ∧ GeosStored o frame.earth.es := by
  unfold geos.build at hb
  simp only [ne_eq, not_true_eq_false, ite_false, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.one_es] at hb
  num_at hb
  split at hb
  all_goals first
    | (cases hb; done)
    | skip
  all_goals
    split at hb
    · cases hb
    split at hb
    · cases hb
    rename_i hh
    have hh' := not_le.mp (not_or.mp hh).1
    simp only [Except.ok.injEq, Option.some.injEq] at hb
    refine ⟨_, hb.symm, ⟨h0, h1, fun h => by simpa using h, ?_, ?_, ?_, hh', rfl⟩⟩
    all_goals
      by_cases hz : frame.earth.es = 0 <;> simp [hz]

end

end ProjModel.X3Geos
