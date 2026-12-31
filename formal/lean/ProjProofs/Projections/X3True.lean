import ProjProofs.LemmasB
import ProjModel.Gen.projections.aeqd.s02
import ProjModel.Gen.projections.cass.s01
import ProjModel.Gen.projections.sphere2.s02

/-! # `aeqd`, `cass`, `loxim` on the sphere: what these maps are for, true distances and true directions -/

namespace ProjModel.X3True

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-! ## Places of the unit sphere -/

abbrev V := ℝ × ℝ × ℝ

def dot (u v : V) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def place (lam phi : ℝ) : V := (cos phi * cos lam, cos phi * sin lam, sin phi)

def east : V := (0, 1, 0)

def north (phi0 : ℝ) : V := (-sin phi0, 0, cos phi0)

/-- The point reached from the place `(0, phi0)` along the great circle of azimuth `A`, clockwise from the north, after
the arc `s`. -/
def along (phi0 A s : ℝ) : V := cos s • place 0 phi0 + sin s • (sin A • east + cos A • north phi0)

theorem x3_t_read (phi0 A s lam phi : ℝ) (h : place lam phi = along phi0 A s) :
    sin phi0 * sin phi + cos phi0 * cos phi * cos lam = cos s ∧ cos phi * sin lam = sin s * sin A ∧
      cos phi0 * sin phi - sin phi0 * cos phi * cos lam = sin s * cos A := by
  simp only [place, along, east, north, cos_zero, sin_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h0 := sin_sq_add_cos_sq phi0
  refine ⟨?_, by linarith, ?_⟩
  · linear_combination cos phi0 * h1 + sin phi0 * h3 + cos s * h0
  · linear_combination -sin phi0 * h1 + cos phi0 * h3 + sin s * cos A * h0

theorem x3_t_exists (phi0 lam phi : ℝ) : ∃ A s : ℝ, 0 ≤ s ∧ s ≤ π ∧ place lam phi = along phi0 A s := by
  set D := sin phi0 * sin phi + cos phi0 * cos phi * cos lam with hD
  set u := cos phi * sin lam with hu
  set v := cos phi0 * sin phi - sin phi0 * cos phi * cos lam with hv
  have hsum : u ^ 2 + v ^ 2 + D ^ 2 = 1 := sphere_sum phi0 phi lam
  have h1 : -1 ≤ D := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (D + 1)]
  have h2 : D ≤ 1 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (D - 1)]
  have hn : ‖(⟨v, u⟩ : ℂ)‖ = sin (arccos D) := by
    rw [sin_arccos, Complex.norm_def, Complex.normSq_mk]
    congr 1; linarith
  have e1 := Complex.norm_mul_cos_arg (⟨v, u⟩ : ℂ)
  have e2 := Complex.norm_mul_sin_arg (⟨v, u⟩ : ℂ)
  rw [hn] at e1 e2
  simp only at e1 e2
  refine ⟨Complex.arg ⟨v, u⟩, arccos D, arccos_nonneg _, arccos_le_pi _, ?_⟩
  simp only [place, along, east, north, cos_zero, sin_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq,
    cos_arccos h1 h2]
  have h0 := sin_sq_add_cos_sq phi0
  refine ⟨?_, by linarith, ?_⟩
  · linear_combination sin phi0 * e1 - cos phi0 * hD + sin phi0 * hv - cos phi * cos lam * h0
  · linear_combination -cos phi0 * e1 - sin phi0 * hD - cos phi0 * hv - sin phi * h0

/-! ## `aeqd` -/

def aeqdCentre (o : aeqd.Aeqd ℝ) : ℝ :=
  match o.mode with
  | .North => π / 2
  | .South => -(π / 2)
  | .Equator => 0
  | .Oblique => o.phi0

/-- What `build` stores on the sphere without `+guam`. -/
structure AeqdSphere (o : aeqd.Aeqd ℝ) : Prop where
  geodesic : o.geodesic = none
  meridian : o.meridian = none
  guam : o.guam = false
  oblique : o.mode = .Oblique → o.sinph0 = sin o.phi0 ∧ o.cosph0 = cos o.phi0
  equator : o.mode = .Equator → o.sinph0 = 0 ∧ o.cosph0 = 1

theorem x3_t_near_antipode {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π - 1.0e-6) : 1.0e-14 - 1 ≤ cos s := by
  have hpi := pi_pos
  have hpi4 := pi_le_four
  have h2 : 2 / π * ((π - s) / 2) ≤ sin ((π - s) / 2) := mul_le_sin (by norm_num at h1; linarith) (by linarith)
  have h3 : 2 / π * ((π - s) / 2) = (π - s) / π := by ring
  have h4 : (1.0e-6 : ℝ) / 4 ≤ (π - s) / π := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; norm_num at h1 ⊢; nlinarith
  have h5 : cos s = 2 * sin ((π - s) / 2) ^ 2 - 1 := by
    have e := cos_sq' ((π - s) / 2)
    have e2 := cos_two_mul ((π - s) / 2)
    rw [show 2 * ((π - s) / 2) = π - s by ring, cos_pi_sub] at e2
    linarith
  have h6 : (1.0e-6 : ℝ) / 4 ≤ sin ((π - s) / 2) := by linarith
  rw [h5]
  have : ((1.0e-6 : ℝ) / 4) ^ 2 ≤ sin ((π - s) / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h6 2
  norm_num at this ⊢
  linarith

/-- `aeqd` on the sphere, four aspects: the place at the arc `s` from the origin of the map on the great circle of
azimuth `A` is drawn at the distance `s` in the direction `A`; up to `1e-6` radian (6 m on the Earth) from the
antipode. -/
theorem x3_aeqd_polar (o : aeqd.Aeqd ℝ) (hb : AeqdSphere o) (A s lam phi : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ π - 1.0e-6)
    (hp : |phi| ≤ π / 2) (at_ : place lam phi = along (aeqdCentre o) A s) :
    o.forward lam phi = .ok (s * sin A, s * cos A) := by
  obtain ⟨hg, hme, hgu, hob, heq⟩ := hb
  obtain ⟨r1, r2, r3⟩ := x3_t_read _ _ _ _ _ at_
  have hpi := pi_pos
  have hp' := abs_le.mp hp
  have hs2 : s < π := by norm_num at hs1; linarith
  have hsin : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs hs2.le
  have hcp : 0 ≤ cos phi := cos_nonneg_of_mem_Icc hp'
  have tol := x3_t_near_antipode hs hs1
  have main : ∀ D u v : ℝ, D = cos s → u = sin s * sin A → v = sin s * cos A →
      (if D < 1.0e-14 - 1 then (.error Gen.engine.TransformError.OutsideDomain :
        Except Gen.engine.TransformError (ℝ × ℝ))
      else .ok ((if √(u ^ 2 + v ^ 2) = 0 then 1 else Complex.arg ⟨D, √(u ^ 2 + v ^ 2)⟩ / √(u ^ 2 + v ^ 2)) * u,
        (if √(u ^ 2 + v ^ 2) = 0 then 1 else Complex.arg ⟨D, √(u ^ 2 + v ^ 2)⟩ / √(u ^ 2 + v ^ 2)) * v)) =
      .ok (s * sin A, s * cos A) := by
    rintro _ _ _ rfl rfl rfl
    rw [ite_eq_right (not_lt.mpr tol), sqrt_polar hsin]
    by_cases h0 : sin s = 0
    · have : s = 0 := by
        rcases hs.lt_or_eq with h | h
        · exact absurd h0 (sin_pos_of_pos_of_lt_pi h hs2).ne'
        · exact h.symm
      subst this; simp
    · rw [ite_eq_right h0, arg_of (r := 1) one_pos (by ring) (by ring) (by linarith) hs2.le]
      congr 2 <;> field_simp
  unfold aeqd.Aeqd.forward aeqd.Aeqd.forward_sphere
  simp only [hg, hme, hgu]
  unfold aeqdCentre at r1 r3
  cases hm : o.mode <;> simp only [hm, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero] at r1 r2 r3
  · have es : π / 2 + -phi = s := by
      apply injOn_cos ⟨by linarith, by linarith⟩ ⟨hs, hs2.le⟩
      rw [← sub_eq_add_neg, cos_pi_div_two_sub]; linarith
    have ec : cos phi = sin s := by rw [← es, ← sub_eq_add_neg, sin_pi_div_two_sub]
    simp only [aeqd.EPS10]
    num_goal
    simp only [Option.isNone_none, ite_true]
    rw [ite_eq_right (by
      rw [not_lt, abs_sub_comm, abs_of_nonneg (by linarith)]
      norm_num at hs1 ⊢; linarith), es]
    by_cases h0 : sin s = 0
    · have : s = 0 := by
        rcases hs.lt_or_eq with h | h
        · exact absurd h0 (sin_pos_of_pos_of_lt_pi h hs2).ne'
        · exact h.symm
      subst this; simp
    · rw [ec] at r2 r3
      have a1 := mul_left_cancel₀ h0 r2
      have a2 : -cos lam = cos A := mul_left_cancel₀ h0 (by linarith)
      rw [a1, a2]
  · have es : π / 2 + phi = s := by
      apply injOn_cos ⟨by linarith, by linarith⟩ ⟨hs, hs2.le⟩
      rw [add_comm, cos_add_pi_div_two]; linarith
    have ec : cos phi = sin s := by rw [← es, add_comm, sin_add_pi_div_two]
    simp only [aeqd.EPS10]
    num_goal
    simp only [Option.isNone_none, ite_true]
    rw [ite_eq_right (by
      rw [not_lt, abs_sub_comm, abs_of_nonneg (by linarith)]
      norm_num at hs1 ⊢; linarith), es]
    by_cases h0 : sin s = 0
    · have : s = 0 := by
        rcases hs.lt_or_eq with h | h
        · exact absurd h0 (sin_pos_of_pos_of_lt_pi h hs2).ne'
        · exact h.symm
      subst this; simp
    · rw [ec] at r2 r3
      have a1 := mul_left_cancel₀ h0 r2
      have a2 : cos lam = cos A := mul_left_cancel₀ h0 (by linarith)
      rw [a1, a2]
  · obtain ⟨b1, b2⟩ := heq hm
    simp only [aeqd.TOL, b1, b2]
    num_goal
    simp only [Option.isNone_none, ite_true]
    refine Eq.trans ?_ (main (0 * sin phi + 1 * (cos phi * cos lam)) (cos phi * sin lam)
      (1 * sin phi - 0 * (cos phi * cos lam)) (by linarith) r2 (by linarith))
    congr 3; ring
  · obtain ⟨b1, b2⟩ := hob hm
    simp only [aeqd.TOL, b1, b2]
    num_goal
    simp only [Option.isNone_none, ite_true]
    refine Eq.trans ?_ (main (sin o.phi0 * sin phi + cos o.phi0 * (cos phi * cos lam)) (cos phi * sin lam)
      (cos o.phi0 * sin phi - sin o.phi0 * (cos phi * cos lam)) (by linarith) r2 (by linarith))
    congr 3; ring

/-- `aeqd` on the sphere, four aspects: every place has an azimuth `A` and an arc `s` from the origin of the map, and is
drawn at the distance `s` in the direction `A` unless it is within `1e-6` radian of the antipode. -/
theorem x3_aeqd_everywhere (o : aeqd.Aeqd ℝ) (hb : AeqdSphere o) (lam phi : ℝ) (hp : |phi| ≤ π / 2) :
    ∃ A s : ℝ, 0 ≤ s ∧ s ≤ π ∧ place lam phi = along (aeqdCentre o) A s ∧
      (s ≤ π - 1.0e-6 → o.forward lam phi = .ok (s * sin A, s * cos A)) := by
  obtain ⟨A, s, h0, h1, h⟩ := x3_t_exists (aeqdCentre o) lam phi
  exact ⟨A, s, h0, h1, h, fun h2 => x3_aeqd_polar o hb A s lam phi h0 h2 hp h⟩

/-! ## `cass` -/

/-- `cass` on the sphere, `|phi| < 90` degrees: from the place of latitude `phi0 + y` of the central meridian, the arc
`x` at right angles to that meridian leads to the place. -/
theorem x3_cass_offsets (o : cass.Cass ℝ) (hs : o.meridian = none) (lam phi x y : ℝ) (hp : |phi| < π / 2)
    (ok : o.forward lam phi = .ok (x, y)) :
    |x| ≤ π / 2 ∧ place lam phi = cos x • place 0 (o.phi0 + y) + sin x • east := by
  have hc := cos_pos' hp
  unfold cass.Cass.forward at ok
  simp only [hs, Option.isNone_none] at ok
  num_at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hy' : o.phi0 + y = Complex.arg ⟨cos lam, tan phi⟩ := by rw [← hy]; ring
  have h2 := sin_sq_add_cos_sq phi
  have hl := sin_sq_add_cos_sq lam
  have b : (cos phi * sin lam) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos phi * cos lam), sq_nonneg (sin phi)]
  have b' := abs_le.mp ((sq_le_one_iff_abs_le_one (cos phi * sin lam)).mp b)
  have sx : sin x = cos phi * sin lam := by rw [← hx, sin_arcsin b'.1 b'.2]
  have hn : cos phi * ‖(⟨cos lam, tan phi⟩ : ℂ)‖ = cos x := by
    rw [← hx, cos_arcsin, Complex.norm_def, Complex.normSq_mk]
    rw [show 1 - (cos phi * sin lam) ^ 2 = cos phi ^ 2 * (cos lam * cos lam + tan phi * tan phi) by
      rw [tan_eq_sin_div_cos]; field_simp; linear_combination -h2 - cos phi ^ 2 * hl, sqrt_mul (sq_nonneg (cos phi)),
      sqrt_sq hc.le]
  have e1 := Complex.norm_mul_cos_arg (⟨cos lam, tan phi⟩ : ℂ)
  have e2 := Complex.norm_mul_sin_arg (⟨cos lam, tan phi⟩ : ℂ)
  simp only at e1 e2
  refine ⟨by rw [← hx]; exact abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩, ?_⟩
  simp only [place, east, sin_zero, cos_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, hy']
  refine ⟨?_, ?_, ?_⟩
  · rw [← hn]; linear_combination -cos phi * e1
  · rw [sx]; ring
  · rw [← hn]
    have : sin phi = cos phi * tan phi := by rw [tan_eq_sin_div_cos]; field_simp
    linear_combination this - cos phi * e2

/-- `cass` on the sphere: `|x|` is the shortest arc between the place and the great circle of the central meridian
(its cosine is the greatest one), and the place of latitude `phi0 + y` of that circle is where it is reached. -/
theorem x3_cass_distance (o : cass.Cass ℝ) (hs : o.meridian = none) (lam phi x y : ℝ) (hp : |phi| < π / 2)
    (ok : o.forward lam phi = .ok (x, y)) :
    dot (place lam phi) (place 0 (o.phi0 + y)) = cos |x| ∧
      ∀ psi : ℝ, dot (place lam phi) (place 0 psi) ≤ cos |x| := by
  obtain ⟨h1, h2⟩ := x3_cass_offsets o hs lam phi x y hp ok
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc (abs_le.mp h1)
  have e : ∀ psi : ℝ, dot (place lam phi) (place 0 psi) = cos x * cos (o.phi0 + y - psi) := by
    intro psi
    rw [h2, cos_sub]
    simp only [dot, place, east, sin_zero, cos_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    ring
  rw [cos_abs]
  refine ⟨by rw [e, sub_self, cos_zero, mul_one], fun psi => ?_⟩
  rw [e]
  exact mul_le_of_le_one_right hc (cos_le_one _)

/-! ## `loxim` -/

theorem x3_t_mercator {phi : ℝ} (h1 : -(π / 2) < phi) (h2 : phi < π / 2) :
    HasDerivAt (fun p => log (tan (π / 4 + 1 / 2 * p))) (1 / cos phi) phi := by
  have a1 : 0 < π / 4 + 1 / 2 * phi := by linarith
  have a2 : π / 4 + 1 / 2 * phi < π / 2 := by linarith
  have hc : 0 < cos (π / 4 + 1 / 2 * phi) := cos_pos_of_mem_Ioo ⟨by linarith, a2⟩
  have hs : 0 < sin (π / 4 + 1 / 2 * phi) := sin_pos_of_pos_of_lt_pi a1 (by linarith)
  have ht := tan_pos_of_pos_of_lt_pi_div_two a1 a2
  have h : HasDerivAt (fun p : ℝ => π / 4 + 1 / 2 * p) (1 / 2) phi := by
    simpa using ((hasDerivAt_id phi).const_mul (1 / 2 : ℝ)).const_add (π / 4)
  have h0 : HasDerivAt (fun p => tan (π / 4 + 1 / 2 * p))
      (1 / cos (π / 4 + 1 / 2 * phi) ^ 2 * (1 / 2)) phi :=
    HasDerivAt.comp phi (hasDerivAt_tan hc.ne') h
  have h' := h0.log ht.ne'
  refine h'.congr_deriv ?_
  have e : cos phi = 2 * sin (π / 4 + 1 / 2 * phi) * cos (π / 4 + 1 / 2 * phi) := by
    rw [← sin_two_mul, show 2 * (π / 4 + 1 / 2 * phi) = phi + π / 2 by ring, sin_add_pi_div_two]
  have ep : cos phi ≠ 0 := by rw [e]; positivity
  rw [tan_eq_sin_div_cos, e]
  field_simp

/-- What `build` stores for `loxim`. -/
structure LoximStored (o : sphere2.Loxim ℝ) : Prop where
  lat : |o.phi1| < π / 2
  cosphi1 : o.cosphi1 = cos o.phi1
  tanphi1 : o.tanphi1 = tan (π / 4 + 1 / 2 * o.phi1)

/-- `loxim`: a ship that leaves the place `(0, lat_1)` and keeps the course `A`, clockwise from the north, is drawn after
the way `L` at the distance `L` in the direction `A`: these rhumb lines are straight, true in length and in azimuth.
`lam` is the longitude of the ship: it grows by `sin A / cos(latitude)` for each unit of way. Left out: a way that ends
within `1e-8` radian of the latitude it left without following the parallel, or within `2e-8` of a pole. -/
theorem x3_loxim_rhumb (o : sphere2.Loxim ℝ) (hb : LoximStored o) (A L : ℝ) (hL : 0 ≤ L) (lam : ℝ → ℝ) (l0 : lam 0 = 0)
    (sail : ∀ s ∈ Set.Icc 0 L, HasDerivAt lam (sin A / cos (o.phi1 + s * cos A)) s)
    (stop : |o.phi1 + L * cos A| < π / 2 - 2.0e-8) (away : cos A = 0 ∨ 1.0e-8 ≤ |L * cos A|) :
    o.forward (lam L) (o.phi1 + L * cos A) = .ok (L * sin A, L * cos A) := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hp1 := abs_lt.mp h1
  have hp := abs_lt.mp stop
  norm_num at hp
  have zero : ∀ g : ℝ → ℝ, (∀ s ∈ Set.Icc 0 L, HasDerivAt g 0 s) → g L = g 0 := by
    intro g hg
    have := (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs => (hg s hs).hasDerivWithinAt) (fun s _ => by simp) (Set.left_mem_Icc.mpr hL) (Set.right_mem_Icc.mpr hL)
    rw [zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  unfold sphere2.Loxim.forward sphere2.LOXIM_EPS
  num_goal
  rw [show o.phi1 + L * cos A - o.phi1 = L * cos A by ring]
  rcases away with h0 | h0
  · have hc := cos_pos' h1
    have e : lam L * cos o.phi1 = L * sin A := by
      have := zero (fun s => lam s * cos o.phi1 - s * sin A) (fun s hs => by
        refine (((sail s hs).mul_const _).sub ((hasDerivAt_id s).mul_const _)).congr_deriv ?_
        rw [h0, mul_zero, add_zero]; field_simp; ring)
      simp only [l0, zero_mul, sub_zero] at this
      linarith
    rw [h0, mul_zero, abs_zero, ite_eq_left (by norm_num), h2, e]
  · rw [ite_eq_right (not_lt.mpr h0)]
    have hin : ∀ s ∈ Set.Icc 0 L, -(π / 2) < o.phi1 + s * cos A ∧ o.phi1 + s * cos A < π / 2 := by
      intro s hs
      rcases le_total 0 (cos A) with c | c
      · constructor <;> nlinarith [mul_nonneg hs.1 c, mul_nonneg (sub_nonneg.mpr hs.2) c]
      · constructor <;> nlinarith [mul_nonneg hs.1 (neg_nonneg.mpr c), mul_nonneg (sub_nonneg.mpr hs.2) (neg_nonneg.mpr c)]
    set m : ℝ → ℝ := fun p => log (tan (π / 4 + 1 / 2 * p)) with hm
    have e : lam L * cos A = sin A * (m (o.phi1 + L * cos A) - m o.phi1) := by
      have := zero (fun s => lam s * cos A - sin A * m (o.phi1 + s * cos A)) (fun s hs => by
        obtain ⟨i1, i2⟩ := hin s hs
        have hc : 0 < cos (o.phi1 + s * cos A) := cos_pos_of_mem_Ioo ⟨i1, i2⟩
        have d1 : HasDerivAt (fun s => o.phi1 + s * cos A) (cos A) s := by
          simpa using ((hasDerivAt_id s).mul_const (cos A)).const_add o.phi1
        refine (((sail s hs).mul_const _).sub (((x3_t_mercator i1 i2).comp s d1).const_mul (sin A))).congr_deriv ?_
        field_simp; ring)
      simp only [l0, zero_mul, add_zero, zero_sub] at this
      linarith
    have t1 : 0 < tan (π / 4 + 1 / 2 * o.phi1) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have t2 : 0 < tan (π / 4 + 1 / 2 * (o.phi1 + L * cos A)) :=
      tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have g : ¬ (|π / 4 + 1 / 2 * (o.phi1 + L * cos A)| < 1.0e-8 ∨
        |(|π / 4 + 1 / 2 * (o.phi1 + L * cos A)| - π / 2)| < 1.0e-8) := by
      rw [abs_of_pos (by linarith : 0 < π / 4 + 1 / 2 * (o.phi1 + L * cos A)),
        abs_of_neg (by linarith : π / 4 + 1 / 2 * (o.phi1 + L * cos A) - π / 2 < 0)]
      norm_num
      constructor <;> linarith
    have hy : L * cos A ≠ 0 := by intro h; rw [h] at h0; norm_num at h0
    have hcA : cos A ≠ 0 := fun h => hy (by rw [h, mul_zero])
    have hM : log (tan (π / 4 + 1 / 2 * (o.phi1 + L * cos A)) / tan (π / 4 + 1 / 2 * o.phi1)) =
        m (o.phi1 + L * cos A) - m o.phi1 := by rw [log_div t2.ne' t1.ne']
    have hne : m (o.phi1 + L * cos A) - m o.phi1 ≠ 0 := by
      rw [← hM]
      apply log_ne_zero_of_pos_of_ne_one (by positivity)
      intro he
      rw [div_eq_one_iff_eq t1.ne'] at he
      have := injOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ he
      apply hy; linarith
    rw [ite_eq_right g, h3, hM]
    congr 2
    rw [div_eq_iff hne]
    linear_combination L * e

/-! ## What `build` gives -/

/-- `+proj=aeqd` on a sphere, without `+guam`: the step built holds constants for which the theorems above are true,
around a centre that is `lat_0` to `1e-10` radian. -/
theorem x3_aeqd_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (hg : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false) (hes : frame.earth.es = 0)
    (hp : |frame.phi0| ≤ π / 2) : ∃ o : aeqd.Aeqd ℝ,
      aeqd.build "aeqd" params frame = .ok (some (Gen.engine.classic_step frame o.toKernel)) ∧ AeqdSphere o ∧
        |aeqdCentre o - frame.phi0| ≤ 1.0e-10 := by
  have z : Gen.ellipsoid.Ellipsoid.es' frame.earth = (0 : ℝ) := hes
  have hb := abs_le.mp hp
  unfold aeqd.build aeqd.EPS10
  simp only [ne_eq, not_true_eq_false, ite_false, hg, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [z, not_true_eq_false, false_and, ite_false, ite_true]
  by_cases c1 : |(|frame.phi0|) - π / 2| < 1.0e-10
  · have c1' := c1.le
    by_cases c2 : frame.phi0 < 0
    · simp only [c1, c2, ite_true]
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, (fun h => nomatch h), (fun h => nomatch h)⟩, ?_⟩
      show |-(π / 2) - frame.phi0| ≤ _
      rw [abs_of_neg c2] at c1'
      rwa [show -(π / 2) - frame.phi0 = -frame.phi0 - π / 2 by ring]
    · simp only [c1, c2, ite_true, ite_false]
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, (fun h => nomatch h), (fun h => nomatch h)⟩, ?_⟩
      show |π / 2 - frame.phi0| ≤ _
      rw [abs_of_nonneg (not_lt.mp c2)] at c1'
      rwa [abs_sub_comm]
  · by_cases c2 : |frame.phi0| < 1.0e-10
    · simp only [c1, c2, ite_true, ite_false]
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, (fun h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
      show |0 - frame.phi0| ≤ _
      rw [zero_sub, abs_neg]; exact c2.le
    · simp only [c1, c2, ite_false]
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, (fun h => nomatch h)⟩, ?_⟩
      show |frame.phi0 - frame.phi0| ≤ _
      rw [sub_self, abs_zero]; norm_num

/-! ## `aeqd` between any two places -/

theorem x3_t_sinc {s t : ℝ} (h0 : 0 < s) (h1 : s ≤ t) (h2 : t ≤ π) : sin t / t ≤ sin s / s := by
  have t0 : 0 < t := h0.trans_le h1
  have c := strictConcaveOn_sin_Icc.concaveOn.2 (Set.left_mem_Icc.mpr pi_pos.le) (show t ∈ Set.Icc 0 π from ⟨t0.le, h2⟩)
    (show 0 ≤ 1 - s / t by rw [sub_nonneg, div_le_one t0]; exact h1) (show 0 ≤ s / t by positivity) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at c
  rw [div_mul_cancel₀ _ t0.ne'] at c
  rw [div_le_div_iff₀ t0 h0]
  calc sin t * s = s / t * sin t * t := by field_simp
    _ ≤ sin s * t := by gcongr

/-- `sin²` as a function of the square is under its tangent. -/
theorem x3_t_tangent {d x : ℝ} (d0 : 0 < d) (d1 : d ≤ π / 2) (x0 : 0 ≤ x) (x1 : x ≤ π) :
    sin x ^ 2 ≤ sin d ^ 2 + sin (2 * d) / (2 * d) * (x ^ 2 - d ^ 2) := by
  obtain ⟨k, hk⟩ : ∃ k, k = sin (2 * d) / (2 * d) := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (by linarith)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => k * x ^ 2 - sin x ^ 2 := ⟨_, rfl⟩
  have dF (x : ℝ) : HasDerivAt F (2 * x * k - sin (2 * x)) x := by
    rw [hF]
    refine (((hasDerivAt_id x).fun_pow 2).const_mul k |>.fun_sub ((hasDerivAt_sin x).fun_pow 2)).congr_deriv ?_
    rw [sin_two_mul]; simp; ring
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  have down : AntitoneOn F (Set.Icc 0 d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 d) cont.continuousOn (fun x _ => (dF x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have := x3_t_sinc (s := 2 * x) (t := 2 * d) (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)
    rw [← hk, le_div_iff₀ (by linarith [hx.1])] at this
    rw [(dF x).deriv]; linarith
  have rise : MonotoneOn F (Set.Icc d π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc d π) cont.continuousOn (fun x _ => (dF x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have x0 : 0 < x := d0.trans hx.1
    rw [(dF x).deriv]
    rcases le_or_gt (2 * x) π with h | h
    · have := x3_t_sinc (s := 2 * d) (t := 2 * x) (by linarith) (by linarith [hx.1]) h
      rw [← hk, div_le_iff₀ (by linarith)] at this
      linarith
    · have : sin (2 * x) ≤ 0 := by
        rw [show 2 * x = (2 * x - 2 * π) + 2 * π by ring, sin_add_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith)
      have : 0 ≤ 2 * x * k := by positivity
      linarith
  have least : F d ≤ F x := by
    rcases le_total x d with h | h
    · exact down ⟨x0, h⟩ ⟨d0.le, le_rfl⟩ h
    · exact rise ⟨le_rfl, h.trans x1⟩ ⟨h, x1⟩ h
  rw [hF] at least
  simp only at least
  rw [← hk]; linarith

/-- The two sides `a` and `b` of a triangle and the angle `C` between them: the third side is not longer on the sphere than
in the plane. -/
theorem x3_t_third_side {a b C : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ π) (b0 : 0 ≤ b) (b1 : b ≤ π) :
    arccos (cos a * cos b + sin a * sin b * cos C) ≤ √(a ^ 2 + b ^ 2 - 2 * a * b * cos C) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - cos C) / 2 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; linarith [cos_le_one C]
  have w1 : w ≤ 1 := by rw [hw]; linarith [neg_one_le_cos C]
  have cC : cos C = 1 - 2 * w := by rw [hw]; ring
  obtain ⟨m, hm⟩ : ∃ m, m = |a - b| / 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (a + b) / 2 := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ π := by
    have : |a - b| ≤ π := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hm]; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = √(a ^ 2 + b ^ 2 - 2 * a * b * cos C) := ⟨_, rfl⟩
  have m2 : m ^ 2 = (a - b) ^ 2 / 4 := by rw [hm, div_pow, sq_abs]; norm_num
  have sq4 : a ^ 2 + b ^ 2 - 2 * a * b * cos C = 4 * ((1 - w) * m ^ 2 + w * p ^ 2) := by rw [cC, m2, hp]; ring
  have D2 : D ^ 2 = 4 * ((1 - w) * m ^ 2 + w * p ^ 2) := by
    rw [hD, sq_sqrt (by rw [sq4]; have := sub_nonneg.mpr w1; positivity), sq4]
  have D0 : 0 ≤ D := by rw [hD]; exact sqrt_nonneg _
  rw [← hD]
  by_cases big : π < D
  · exact (arccos_le_pi _).trans big.le
  rw [not_lt] at big
  have half : cos a * cos b + sin a * sin b * cos C = 1 - 2 * ((1 - w) * sin m ^ 2 + w * sin p ^ 2) := by
    have e1 : 2 * sin m ^ 2 = 1 - cos (a - b) := by
      have := cos_two_mul' m
      have h := sin_sq_add_cos_sq m
      rw [show 2 * m = |a - b| by rw [hm]; ring, cos_abs] at this
      linarith
    have e2 : 2 * sin p ^ 2 = 1 - cos (a + b) := by
      have := cos_two_mul' p
      have h := sin_sq_add_cos_sq p
      rw [show 2 * p = a + b by rw [hp]; ring] at this
      linarith
    rw [cos_sub] at e1
    rw [cos_add] at e2
    rw [cC]
    linear_combination (1 - w) * e1 + w * e2
  have goal : cos D ≤ cos a * cos b + sin a * sin b * cos C := by
    rw [half]
    have cD : cos D = 1 - 2 * sin (D / 2) ^ 2 := by
      have := cos_two_mul' (D / 2)
      have h := sin_sq_add_cos_sq (D / 2)
      rw [show 2 * (D / 2) = D by ring] at this
      linarith
    rw [cD]
    rcases D0.lt_or_eq with h | h
    · have t1 := x3_t_tangent (d := D / 2) (by linarith) (by linarith) m0 m1
      have t2 := x3_t_tangent (d := D / 2) (x := p) (by linarith) (by linarith) (by rw [hp]; linarith) (by rw [hp]; linarith)
      have s1 := mul_le_mul_of_nonneg_left t1 (sub_nonneg.mpr w1)
      have s2 := mul_le_mul_of_nonneg_left t2 w0
      have e : (1 - w) * (m ^ 2 - (D / 2) ^ 2) + w * (p ^ 2 - (D / 2) ^ 2) = 0 := by rw [div_pow, D2]; ring
      have z : (1 - w) * (sin (D / 2) ^ 2 + sin (2 * (D / 2)) / (2 * (D / 2)) * (m ^ 2 - (D / 2) ^ 2)) +
          w * (sin (D / 2) ^ 2 + sin (2 * (D / 2)) / (2 * (D / 2)) * (p ^ 2 - (D / 2) ^ 2)) = sin (D / 2) ^ 2 := by
        linear_combination sin (2 * (D / 2)) / (2 * (D / 2)) * e
      linarith
    · rw [← h] at D2
      have q1 : 0 ≤ (1 - w) * m ^ 2 := mul_nonneg (sub_nonneg.mpr w1) (sq_nonneg _)
      have q2 : 0 ≤ w * p ^ 2 := mul_nonneg w0 (sq_nonneg _)
      have z1 : (1 - w) * m ^ 2 = 0 := by linarith
      have z2 : w * p ^ 2 = 0 := by linarith
      have y1 : (1 - w) * sin m ^ 2 = 0 := by
        rcases mul_eq_zero.mp z1 with h | h
        · rw [h, zero_mul]
        · rw [pow_eq_zero_iff two_ne_zero |>.mp h]; simp
      have y2 : w * sin p ^ 2 = 0 := by
        rcases mul_eq_zero.mp z2 with h | h
        · rw [h, zero_mul]
        · rw [pow_eq_zero_iff two_ne_zero |>.mp h]; simp
      rw [← h, y1, y2]; simp
  calc _ ≤ arccos (cos D) := arccos_le_arccos goal
    _ = D := arccos_cos D0 big

/-- The great-circle distance of two places of the unit sphere. -/
def arcBetween (p q : V) : ℝ := arccos (dot p q)

/-- `aeqd` on the sphere, four aspects: any two places, farther than `1e-6` radian from the antipode of the centre, are drawn, and
never closer to each other than they are on the sphere. -/
theorem x3_aeqd_never_closer (o : aeqd.Aeqd ℝ) (hb : AeqdSphere o) (lam phi lam' phi' : ℝ) (hp : |phi| ≤ π / 2) (hp' : |phi'| ≤ π / 2)
    (h : arcBetween (place lam phi) (place 0 (aeqdCentre o)) ≤ π - 1.0e-6)
    (h' : arcBetween (place lam' phi') (place 0 (aeqdCentre o)) ≤ π - 1.0e-6) :
    ∃ x y x' y', o.forward lam phi = .ok (x, y) ∧ o.forward lam' phi' = .ok (x', y') ∧
      arcBetween (place lam phi) (place lam' phi') ≤ √((x - x') ^ 2 + (y - y') ^ 2) := by
  have dots (A s A' s' : ℝ) : dot (along (aeqdCentre o) A s) (along (aeqdCentre o) A' s') =
      cos s * cos s' + sin s * sin s' * cos (A - A') := by
    simp only [dot, along, place, east, north, cos_zero, sin_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, cos_sub]
    linear_combination (cos s * cos s' + sin s * sin s' * cos A * cos A') * sin_sq_add_cos_sq (aeqdCentre o)
  have dist (A s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ π) : arcBetween (along (aeqdCentre o) A s) (place 0 (aeqdCentre o)) = s := by
    have : place 0 (aeqdCentre o) = along (aeqdCentre o) A 0 := by simp [along]
    unfold arcBetween
    rw [this, dots, cos_zero, sin_zero, mul_one, mul_zero, zero_mul, add_zero, arccos_cos s0 s1]
  obtain ⟨A, s, s0, s1, e, d⟩ := x3_aeqd_everywhere o hb lam phi hp
  obtain ⟨A', s', s0', s1', e', d'⟩ := x3_aeqd_everywhere o hb lam' phi' hp'
  rw [e, dist A s s0 s1] at h
  rw [e', dist A' s' s0' s1'] at h'
  refine ⟨_, _, _, _, d h, d' h', ?_⟩
  rw [e, e']
  unfold arcBetween
  rw [dots]
  refine (x3_t_third_side s0 s1 s0' s1').trans (le_of_eq ?_)
  congr 1
  rw [cos_sub]
  linear_combination -(s ^ 2) * sin_sq_add_cos_sq A - s' ^ 2 * sin_sq_add_cos_sq A'

end

end ProjModel.X3True
