import ProjProofs.LemmasB
import ProjModel.Gen.projections.airy.s02

/-! # `airy`: of all azimuthal maps, the one with the least total distortion -/

namespace ProjModel.X3Airy

noncomputable section

open Real LemmasB MeasureTheory ProjModel.Gen.projections

/-! ## The criterion of Airy -/

/-- The total distortion of an azimuthal map up to the angular distance `b` from its centre, `r z` being the distance on
the map of a place at the angle `z`: the squares of the errors of scale along the ray and across it, summed over the
surface of the cap (up to the factor `2 π`). -/
def distortion (r r' : ℝ → ℝ) (b : ℝ) : ℝ := ∫ z in (0 : ℝ)..b, ((r' z - 1) ^ 2 + (r z / sin z - 1) ^ 2) * sin z

/-- An azimuthal map of the cap: it starts at the centre, without a tear, and has a finite distortion. -/
structure Admissible (r r' : ℝ → ℝ) (b : ℝ) : Prop where
  centre : r 0 = 0
  whole : ContinuousOn r (Set.Icc 0 b)
  slope : ∀ z ∈ Set.Ioo 0 b, HasDerivAt r (r' z) z
  finite : IntervalIntegrable (fun z => ((r' z - 1) ^ 2 + (r z / sin z - 1) ^ 2) * sin z) volume 0 b

/-- What `build` stores as `cb` for the edge `b`, and the distance on the map. -/
def edgeConstant (b : ℝ) : ℝ := (1 / tan (b / 2)) * (1 / tan (b / 2)) * log (cos (b / 2))

def radius (cb z : ℝ) : ℝ := -2 * (log (cos (z / 2)) / tan (z / 2) + tan (z / 2) * cb)

def slope (cb z : ℝ) : ℝ := 1 + log (cos (z / 2)) / sin (z / 2) ^ 2 - cb / cos (z / 2) ^ 2

/-- `(slope - 1) sin z`: the momentum of the variational problem. -/
def moment (cb z : ℝ) : ℝ := 2 * (log (cos (z / 2)) * (cos (z / 2) / sin (z / 2)) - cb * tan (z / 2))

theorem x3_y_half {z b : ℝ} (hb : b < π) (h0 : 0 < z) (h1 : z ≤ b) : 0 < sin (z / 2) ∧ 0 < cos (z / 2) :=
  ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

theorem x3_y_sin (z : ℝ) : sin z = 2 * sin (z / 2) * cos (z / 2) := by
  rw [← sin_two_mul]; congr 1; ring

theorem x3_y_log {u : ℝ} (hc : 0 < cos u) : |log (cos u)| * cos u ≤ 1 - cos u := by
  have h1 : log (cos u) ≤ 0 := log_nonpos hc.le (cos_le_one u)
  have h2 : 1 - (cos u)⁻¹ ≤ log (cos u) := one_sub_inv_le_log_of_pos hc
  rw [abs_of_nonpos h1]
  have := mul_le_mul_of_nonneg_right h2 hc.le
  rw [sub_mul, inv_mul_cancel₀ hc.ne'] at this
  linarith

theorem x3_y_near {u : ℝ} (hc : 0 < cos u) (hs : 0 < sin u) : |log (cos u) * (cos u / sin u)| ≤ sin u := by
  rw [abs_mul, abs_of_pos (div_pos hc hs), ← mul_div_assoc, div_le_iff₀ hs]
  refine (x3_y_log hc).trans ?_
  nlinarith [sin_sq_add_cos_sq u, cos_le_one u]

theorem x3_y_ratio {u : ℝ} (hc : 0 < cos u) (hs : 0 < sin u) : |log (cos u) / sin u ^ 2| ≤ 1 / cos u := by
  rw [abs_div, abs_of_pos (by positivity : 0 < sin u ^ 2), div_le_div_iff₀ (by positivity) hc, one_mul]
  refine (x3_y_log hc).trans ?_
  nlinarith [sin_sq_add_cos_sq u, cos_le_one u]

theorem x3_y_radius_slope (cb : ℝ) {z b : ℝ} (hb : b < π) (h0 : 0 < z) (h1 : z ≤ b) :
    HasDerivAt (radius cb) (slope cb z) z := by
  obtain ⟨hs, hc⟩ := x3_y_half hb h0 h1
  have hz : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have hcos := (hasDerivAt_cos (z / 2)).comp z hz
  have hl : HasDerivAt (fun x => log (cos (x / 2))) _ z := hcos.log hc.ne'
  have ht : HasDerivAt (fun x => tan (x / 2)) _ z := HasDerivAt.comp z (hasDerivAt_tan hc.ne') hz
  have ht0 : tan (z / 2) ≠ 0 := by rw [tan_eq_sin_div_cos]; positivity
  refine (((hl.div ht ht0).add (ht.mul_const cb)).const_mul (-2)).congr_deriv ?_
  unfold slope
  simp only [Function.comp]
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem x3_y_moment_slope (cb : ℝ) {z b : ℝ} (hb : b < π) (h0 : 0 < z) (h1 : z ≤ b) :
    HasDerivAt (moment cb) (radius cb z / sin z - 1) z := by
  obtain ⟨hs, hc⟩ := x3_y_half hb h0 h1
  have hz : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have hcos : HasDerivAt (fun x => cos (x / 2)) (-sin (z / 2) * (1 / 2)) z := hz.cos
  have hsin : HasDerivAt (fun x => sin (x / 2)) (cos (z / 2) * (1 / 2)) z := hz.sin
  have hl : HasDerivAt (fun x => log (cos (x / 2))) _ z := hcos.log hc.ne'
  have ht : HasDerivAt (fun x => tan (x / 2)) _ z := HasDerivAt.comp z (hasDerivAt_tan hc.ne') hz
  refine (((hl.mul (hcos.div hsin hs.ne')).sub (ht.const_mul cb)).const_mul 2).congr_deriv ?_
  unfold radius
  simp only [Pi.div_apply]
  rw [x3_y_sin z, tan_eq_sin_div_cos]
  have := sin_sq_add_cos_sq (z / 2)
  generalize sin (z / 2) = s at *
  generalize cos (z / 2) = c at *
  field_simp
  linear_combination (-c ^ 2 * log c) * this

theorem x3_y_moment_eq (cb : ℝ) {z b : ℝ} (hb : b < π) (h0 : 0 < z) (h1 : z ≤ b) :
    moment cb z = (slope cb z - 1) * sin z := by
  obtain ⟨hs, hc⟩ := x3_y_half hb h0 h1
  unfold moment slope
  rw [x3_y_sin z, tan_eq_sin_div_cos]
  field_simp
  ring

theorem x3_y_edge {b : ℝ} (h0 : 0 < b) (hb : b < π) : moment (edgeConstant b) b = 0 := by
  obtain ⟨hs, hc⟩ := x3_y_half hb h0 le_rfl
  unfold moment edgeConstant
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem x3_y_start (cb : ℝ) : moment cb 0 = 0 ∧ radius cb 0 = 0 := by
  constructor <;> simp [moment, radius]

/-- Both start continuously from zero. -/
theorem x3_y_whole (cb : ℝ) {b : ℝ} (hb : b < π) :
    ContinuousOn (moment cb) (Set.Icc 0 b) ∧ ContinuousOn (radius cb) (Set.Icc 0 b) := by
  have small : ∀ z ∈ Set.Icc 0 b, |moment cb z| ≤ 2 * sin (z / 2) + 2 * |cb * tan (z / 2)| ∧
      |radius cb z| ≤ 2 * sin (z / 2) + 2 * |cb * tan (z / 2)| := by
    intro z hz
    rcases hz.1.lt_or_eq with h | h
    · obtain ⟨hs, hc⟩ := x3_y_half hb h hz.2
      have := x3_y_near hc hs
      have e : radius cb z = -2 * (log (cos (z / 2)) * (cos (z / 2) / sin (z / 2)) + cb * tan (z / 2)) := by
        unfold radius; rw [tan_eq_sin_div_cos]; field_simp
      constructor
      · unfold moment
        rw [abs_mul, abs_two]
        have := abs_sub (log (cos (z / 2)) * (cos (z / 2) / sin (z / 2))) (cb * tan (z / 2))
        linarith
      · rw [e, abs_mul, abs_neg, abs_two]
        have := abs_add_le (log (cos (z / 2)) * (cos (z / 2) / sin (z / 2))) (cb * tan (z / 2))
        linarith
    · subst h
      rw [(x3_y_start cb).1, (x3_y_start cb).2]; simp
  have lim : Filter.Tendsto (fun z : ℝ => 2 * sin (z / 2) + 2 * |cb * tan (z / 2)|) (nhdsWithin 0 (Set.Icc 0 b)) (nhds 0) := by
    have hc : ContinuousAt (fun z : ℝ => 2 * sin (z / 2) + 2 * |cb * tan (z / 2)|) 0 := by
      have ht : ContinuousAt (fun z : ℝ => tan (z / 2)) 0 := by
        refine ContinuousAt.comp (f := fun z : ℝ => z / 2) (g := tan) (continuousAt_tan.mpr (by simp)) ?_
        fun_prop
      exact (by fun_prop : ContinuousAt (fun z : ℝ => 2 * sin (z / 2)) 0).add
        ((ht.const_mul cb).abs.const_mul 2)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc 0 b))
    simpa using this
  constructor
  · intro z hz
    rcases hz.1.lt_or_eq with h | h
    · exact (x3_y_moment_slope cb hb h hz.2).continuousAt.continuousWithinAt
    · subst h
      rw [ContinuousWithinAt, (x3_y_start cb).1]
      exact squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => (small z hz).1) lim
  · intro z hz
    rcases hz.1.lt_or_eq with h | h
    · exact (x3_y_radius_slope cb hb h hz.2).continuousAt.continuousWithinAt
    · subst h
      rw [ContinuousWithinAt, (x3_y_start cb).2]
      exact squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => (small z hz).2) lim

theorem x3_y_finite (cb : ℝ) {b : ℝ} (h0 : 0 < b) (hb : b < π) :
    IntervalIntegrable (fun z => ((slope cb z - 1) ^ 2 + (radius cb z / sin z - 1) ^ 2) * sin z) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 / cos (b / 2) + |cb| / cos (b / 2) ^ 2 := ⟨_, rfl⟩
  have hcb : 0 < cos (b / 2) := (x3_y_half hb h0 le_rfl).2
  have cont : ContinuousOn (fun z => ((slope cb z - 1) ^ 2 + (radius cb z / sin z - 1) ^ 2) * sin z) (Set.Ioc 0 b) := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hs, hc⟩ := x3_y_half hb hz.1 hz.2
    have c1 := (x3_y_radius_slope cb hb hz.1 hz.2).continuousAt
    have c2 : ContinuousAt (slope cb) z := by
      unfold slope
      have a1 : ContinuousAt (fun z : ℝ => cos (z / 2)) z := by fun_prop
      have a2 : ContinuousAt (fun z : ℝ => sin (z / 2)) z := by fun_prop
      exact (continuousAt_const.add ((a1.log hc.ne').div (a2.pow 2) (pow_ne_zero 2 hs.ne'))).sub
        (continuousAt_const.div (a1.pow 2) (pow_ne_zero 2 hc.ne'))
    have hsz : sin z ≠ 0 := (sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2])).ne'
    exact (((c2.sub continuousAt_const).pow 2).add (((c1.div continuous_sin.continuousAt hsz).sub
      continuousAt_const).pow 2)).mul continuous_sin.continuousAt
  refine Integrable.of_bound (cont.aestronglyMeasurable measurableSet_Ioc) ((M ^ 2 + (1 + M) ^ 2) * 1) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun z hz => ?_)
    obtain ⟨hs, hc⟩ := x3_y_half hb hz.1 hz.2
    have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2])
    have mono : cos (b / 2) ≤ cos (z / 2) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [hz.1]) (by linarith) (by linarith [hz.2])
    have r1 := x3_y_ratio hc hs
    have r2 : 1 / cos (z / 2) ≤ 1 / cos (b / 2) := one_div_le_one_div_of_le hcb mono
    have r3 : |cb / cos (z / 2) ^ 2| ≤ |cb| / cos (b / 2) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < cos (z / 2) ^ 2)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hcb.le mono 2)
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    have b1 : |slope cb z - 1| ≤ M := by
      rw [show slope cb z - 1 = log (cos (z / 2)) / sin (z / 2) ^ 2 - cb / cos (z / 2) ^ 2 by unfold slope; ring]
      exact (abs_sub _ _).trans (by linarith)
    have b2 : |radius cb z / sin z - 1| ≤ 1 + M := by
      have e : radius cb z / sin z = -(log (cos (z / 2)) / sin (z / 2) ^ 2) + -(cb / cos (z / 2) ^ 2) := by
        unfold radius; rw [x3_y_sin z, tan_eq_sin_div_cos]; field_simp; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_one]
      have := abs_add_le (-(log (cos (z / 2)) / sin (z / 2) ^ 2)) (-(cb / cos (z / 2) ^ 2))
      rw [abs_neg, abs_neg] at this
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_pos hsz]
    refine mul_le_mul ?_ (sin_le_one z) hsz.le (by positivity)
    exact add_le_add (sq_le_sq' (abs_le.mp b1).1 (abs_le.mp b1).2) (sq_le_sq' (abs_le.mp b2).1 (abs_le.mp b2).2)

/-- With the constant that `build` computes for the edge `b` (`lat_b = 90° - b`, any `0 < b < 180°`), the distances of
`airy` make the least total distortion of all azimuthal maps of the cap. -/
theorem x3_airy_least_distortion {b : ℝ} (h0 : 0 < b) (hb : b < π) :
    IsLeast {E | ∃ r r' : ℝ → ℝ, Admissible r r' b ∧ E = distortion r r' b}
      (distortion (radius (edgeConstant b)) (slope (edgeConstant b)) b) := by
  set cb := edgeConstant b with hcb
  obtain ⟨w1, w2⟩ := x3_y_whole cb hb
  refine ⟨⟨_, _, ⟨(x3_y_start cb).2, w2, fun z hz => x3_y_radius_slope cb hb hz.1 hz.2.le, x3_y_finite cb h0 hb⟩, rfl⟩, ?_⟩
  rintro _ ⟨r, r', ⟨c, w, s, i⟩, rfl⟩
  have i0 := x3_y_finite cb h0 hb
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := 0) (b := b)
    (g := fun z => moment cb z * (r z - radius cb z))
    (g' := fun z => (radius cb z / sin z - 1) * (r z - radius cb z) + moment cb z * (r' z - slope cb z))
    (φ := fun z => 1 / 2 * (((r' z - 1) ^ 2 + (r z / sin z - 1) ^ 2) * sin z -
      ((slope cb z - 1) ^ 2 + (radius cb z / sin z - 1) ^ 2) * sin z)) h0.le
    (w1.mul (w.sub w2))
    (fun z hz => ((x3_y_moment_slope cb hb hz.1 hz.2.le).mul
      ((s z hz).sub (x3_y_radius_slope cb hb hz.1 hz.2.le))).hasDerivWithinAt)
    (by
      rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
      exact (i.sub i0).const_mul _)
    (fun z hz => by
      have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2])
      rw [x3_y_moment_eq cb hb hz.1 hz.2.le]
      have e : 1 / 2 * (((r' z - 1) ^ 2 + (r z / sin z - 1) ^ 2) * sin z -
          ((slope cb z - 1) ^ 2 + (radius cb z / sin z - 1) ^ 2) * sin z) =
          (radius cb z / sin z - 1) * (r z - radius cb z) + (slope cb z - 1) * sin z * (r' z - slope cb z) +
            1 / 2 * ((r' z - slope cb z) ^ 2 * sin z + (r z - radius cb z) ^ 2 / sin z) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ 1 / 2 * ((r' z - slope cb z) ^ 2 * sin z + (r z - radius cb z) ^ 2 / sin z) := by positivity
      linarith)
  rw [x3_y_edge h0 hb, (x3_y_start cb).1, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub i i0] at key
  unfold distortion
  linarith

/-! ## The map drawn -/

def centreOf (o : airy.Airy ℝ) (phi0 : ℝ) : ℝ :=
  match o.mode with
  | .North => π / 2
  | .South => -(π / 2)
  | .Equator => 0
  | .Oblique => phi0

/-- What `build` stores for the latitude of origin `phi0`. -/
structure AiryStored (o : airy.Airy ℝ) (phi0 : ℝ) : Prop where
  oblique : o.mode = .Oblique → o.sinph0 = sin phi0 ∧ o.cosph0 = cos phi0
  north : o.mode = .North → o.p_halfpi = π / 2
  south : o.mode = .South → o.p_halfpi = -(π / 2)

/-- `airy`, four aspects: the place at the angle `z` from the origin of the map, in the azimuth `A` (`hs`, `he`, `hn`
say so for the point of the unit sphere), is drawn at the distance `radius cb z` in the direction `A`. Left out: the
places nearer than `3e-5` radian (190 m) to the origin, where the code uses the limit of the formula, and without
`+no_cut` those beyond 90 degrees. -/
theorem x3_airy_drawn (o : airy.Airy ℝ) (phi0 : ℝ) (hb : AiryStored o phi0) (A z lam phi : ℝ) (h0 : 3.0e-5 ≤ z)
    (h1 : z < π) (cut : o.no_cut = true ∨ z ≤ π / 2) (hp : |phi| ≤ π / 2)
    (hs : sin (centreOf o phi0) * sin phi + cos (centreOf o phi0) * cos phi * cos lam = cos z)
    (he : cos phi * sin lam = sin z * sin A)
    (hn : cos (centreOf o phi0) * sin phi - sin (centreOf o phi0) * cos phi * cos lam = sin z * cos A) :
    o.forward lam phi = .ok (radius o.cb z * sin A, radius o.cb z * cos A) := by
  have hz : 0 < z := by norm_num at h0; linarith
  obtain ⟨c1, c2⟩ := x3_y_half (z := z) h1 hz le_rfl
  have hp' := abs_le.mp hp
  have hsz : 0 < sin z := sin_pos_of_pos_of_lt_pi hz h1
  have ec : cos z = 1 - 2 * sin (z / 2) ^ 2 := by
    have := cos_two_mul (z / 2)
    rw [show 2 * (z / 2) = z by ring] at this
    linarith [sin_sq_add_cos_sq (z / 2)]
  have ec2 : cos z = 2 * cos (z / 2) ^ 2 - 1 := by linarith [sin_sq_add_cos_sq (z / 2)]
  have far : (1.0e-10 : ℝ) < 1 - cos z := by
    have j := mul_le_sin (x := z / 2) (by linarith) (by linarith)
    have j2 : (9 / 1000000 : ℝ) ≤ 2 / π * (z / 2) := by
      rw [show 2 / π * (z / 2) = z / π by ring, le_div_iff₀ pi_pos]
      have := pi_lt_d2
      norm_num at h0 this; linarith
    have := pow_le_pow_left₀ (by norm_num) (j2.trans j) 2
    rw [ec]; norm_num at this ⊢; linarith
  have cutE : o.no_cut = false → 0 ≤ cos z := by
    intro h
    rcases cut with c | c
    · rw [h] at c; cases c
    · exact cos_nonneg_of_mem_Icc ⟨by linarith, c⟩
  have K : (-log (1 / 2 * (1 + cos z)) / (1 - cos z) - o.cb / (1 / 2 * (1 + cos z))) * sin z = radius o.cb z := by
    have h1 : 1 / 2 * (1 + cos z) = cos (z / 2) ^ 2 := by rw [ec2]; ring
    have h2 : 1 - cos z = 2 * sin (z / 2) ^ 2 := by rw [ec]; ring
    rw [h1, h2, log_pow, x3_y_sin z, radius, tan_eq_sin_div_cos]
    push_cast
    field_simp
    ring
  unfold centreOf at hs hn
  unfold airy.Airy.forward airy.EPS
  have polar : ∀ y : ℝ, y = z → (if (¬ o.no_cut = true) ∧ π / 2 < y - 1.0e-10 then
      (.error Gen.engine.TransformError.OutsideDomain : Except Gen.engine.TransformError (ℝ × ℝ))
      else if 1.0e-10 < y * (1 / 2) then .ok (-2 * (log (cos (y * (1 / 2))) / tan (y * (1 / 2)) +
        tan (y * (1 / 2)) * o.cb) * sin A, -2 * (log (cos (y * (1 / 2))) / tan (y * (1 / 2)) +
        tan (y * (1 / 2)) * o.cb) * cos A) else .ok (0, 0)) = .ok (radius o.cb z * sin A, radius o.cb z * cos A) := by
    rintro y rfl
    rw [ite_eq_right, ite_eq_left (by norm_num at h0 ⊢; linarith), show y * (1 / 2) = y / 2 by ring]
    · rfl
    · rintro ⟨a, b⟩
      rcases cut with c | c
      · exact a c
      · norm_num at b; linarith
  have oblique : ∀ D v : ℝ, D = cos z → v = sin z * cos A → (if (¬ o.no_cut = true) ∧ D < -1.0e-10 then
      (.error Gen.engine.TransformError.OutsideDomain : Except Gen.engine.TransformError (ℝ × ℝ))
      else if 1.0e-10 < |1 - D| then if 1 / 2 * (1 + D) = 0 then .error Gen.engine.TransformError.OutsideDomain
        else .ok ((-log (1 / 2 * (1 + D)) / (1 - D) - o.cb / (1 / 2 * (1 + D))) * cos phi * sin lam,
          (-log (1 / 2 * (1 + D)) / (1 - D) - o.cb / (1 / 2 * (1 + D))) * v)
      else .ok ((1 / 2 - o.cb) * cos phi * sin lam, (1 / 2 - o.cb) * v)) =
      .ok (radius o.cb z * sin A, radius o.cb z * cos A) := by
    rintro _ _ rfl rfl
    have far0 : 0 < 1 - cos z := lt_trans (by norm_num) far
    have tne : ¬ 1 / 2 * (1 + cos z) = 0 := by
      rw [show 1 / 2 * (1 + cos z) = cos (z / 2) ^ 2 by rw [ec2]; ring]; positivity
    rw [ite_eq_right, ite_eq_left (by rwa [abs_of_pos far0]), ite_eq_right tne, mul_assoc _ (cos phi),
      he, ← K]
    · congr 2 <;> ring
    · rintro ⟨a, b⟩
      have := cutE (by simpa using a)
      norm_num at b; linarith
  have back : cos phi = sin z → (∀ s : ℝ, s * cos phi = sin z * cos A → s = cos A) ∧ sin lam = sin A := by
    intro h
    rw [h] at he
    refine ⟨fun s hs => ?_, mul_left_cancel₀ hsz.ne' he⟩
    rw [h, mul_comm] at hs
    exact mul_left_cancel₀ hsz.ne' hs
  cases hm : o.mode <;> simp only [hm, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero] at hs hn ⊢
  all_goals num_goal
  · have hy : π / 2 - phi = z := by
      apply injOn_cos ⟨by linarith, by linarith⟩ ⟨hz.le, h1.le⟩
      rw [cos_pi_div_two_sub]; linarith
    obtain ⟨b1, b2⟩ := back (by rw [← hy, sin_pi_div_two_sub])
    have b3 := b1 (-cos lam) (by linarith)
    refine Eq.trans ?_ (polar (|o.p_halfpi - phi|) (by rw [hb.north hm, abs_of_nonneg (by linarith), hy]))
    rw [b2, ← b3]
    congr 3
    ring_nf
  · have hy : π / 2 + phi = z := by
      apply injOn_cos ⟨by linarith, by linarith⟩ ⟨hz.le, h1.le⟩
      rw [add_comm, cos_add_pi_div_two]; linarith
    obtain ⟨b1, b2⟩ := back (by rw [← hy, add_comm, sin_add_pi_div_two])
    have b3 := b1 (cos lam) (by linarith)
    refine Eq.trans ?_ (polar (|o.p_halfpi - phi|) (by
      rw [hb.south hm, abs_of_nonpos (by linarith)]; linarith))
    rw [b2, ← b3]
  · exact oblique (cos phi * cos lam) (sin phi) (by linarith) (by linarith)
  · obtain ⟨e1, e2⟩ := hb.oblique hm
    rw [e1, e2]
    refine Eq.trans ?_ (oblique (sin phi0 * sin phi + cos phi0 * cos phi * cos lam)
      (cos phi0 * sin phi - sin phi0 * cos phi * cos lam) hs hn)
    simp only [mul_assoc]

/-- `+proj=airy`, for what the readers of `no_cut` and `lat_b` give, the edge `b = 90° - lat_b` being between `2e-10`
radian and 180 degrees: the step built draws each place in its true azimuth, at the distances that give the least total
distortion of the cap of radius `b`, by the criterion of Airy. -/
theorem x3_airy_is_the_best (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (lat_b : Option ℝ) (hr : Gen.engine.Params.radians params "lat_b" = .ok lat_b)
    (h1 : 2.0e-10 ≤ π / 2 - lat_b.getD 0) (h2 : π / 2 - lat_b.getD 0 < π)
    (hb : airy.build "airy" params frame = .ok (some step)) :
    ∃ o : airy.Airy ℝ, step = Gen.engine.classic_step frame o.toKernel ∧ AiryStored o frame.phi0 ∧
      IsLeast {E | ∃ r r' : ℝ → ℝ, Admissible r r' (π / 2 - lat_b.getD 0) ∧ E = distortion r r' (π / 2 - lat_b.getD 0)}
        (distortion (radius o.cb) (slope o.cb) (π / 2 - lat_b.getD 0)) := by
  unfold airy.build airy.EPS at hb
  cases hc : Gen.engine.Params.switch (α := ℝ) params "no_cut" with
  | error e => simp only [hc, ne_eq, not_true_eq_false, ite_false] at hb; cases hb
  | ok cut =>
    simp only [hc, hr, ne_eq, not_true_eq_false, ite_false] at hb
    num_at hb
    simp only [Except.ok.injEq, Option.some.injEq] at hb
    generalize π / 2 - lat_b.getD 0 = b at *
    have h0 : 0 < b := by norm_num at h1; linarith
    have hcb : (if |1 / 2 * b| < 1.0e-10 then -(1 / 2) else 1 / tan (1 / 2 * b) * (1 / tan (1 / 2 * b)) *
        log (cos (1 / 2 * b))) = edgeConstant b := by
      rw [ite_eq_right (by rw [abs_of_pos (by linarith), not_lt]; norm_num at h1 ⊢; linarith),
        show 1 / 2 * b = b / 2 by ring, edgeConstant]
    rw [hcb] at hb
    refine ⟨_, hb.symm, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, x3_airy_least_distortion h0 h2⟩
    all_goals
      simp only at h ⊢
      split_ifs at h ⊢ <;> first | rfl | exact ⟨rfl, rfl⟩ | cases h

end

end ProjModel.X3Airy
