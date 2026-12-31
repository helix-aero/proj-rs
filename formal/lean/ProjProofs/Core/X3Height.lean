import ProjProofs.LemmasB
import ProjModel.Gen.engine.s00

/-! # `cart`: the height is the distance to the ellipsoid -/

namespace ProjModel.X3Height

noncomputable section

open Real LemmasB

abbrev V := ℝ × ℝ × ℝ

/-- `1` on the ellipsoid of half-axes `a` and `a √(1 - es)`, less inside, more outside. -/
def level (a es : ℝ) (p : V) : ℝ := (p.1 ^ 2 + p.2.1 ^ 2) / a ^ 2 + p.2.2 ^ 2 / (a ^ 2 * (1 - es))

def distance (p q : V) : ℝ := √((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

theorem x3_h_forward (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h : ℝ) :
    let n := e.a / √(1 - e.es * sin phi ^ 2)
    Gen.engine.geodetic_to_cartesian e lam phi h =
      ((n + h) * cos phi * cos lam, (n + h) * cos phi * sin lam, (n * (1 - e.es) + h) * sin phi) := by
  simp only [Gen.engine.geodetic_to_cartesian, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a']
  num_goal
  split_ifs with h0
  · simp [h0]
  · rw [show e.es * sin phi * sin phi = e.es * sin phi ^ 2 by ring]

/-- Between two points of the ellipsoid, the vertical of the first one: `F` the foot, `(u, v, s)` the unit normal. -/
theorem x3_h_support {a es w u v s : ℝ} (ha : 0 < a) (h0 : 0 ≤ es) (h1 : es < 1) (hw : 0 < w) (hw1 : w ≤ 1)
    (unit : u ^ 2 + v ^ 2 + s ^ 2 = 1) (w2 : w ^ 2 = 1 - es * s ^ 2) (Q : V) (on : level a es Q = 1) :
    let d := (Q.1 - a / w * u, Q.2.1 - a / w * v, Q.2.2 - a / w * (1 - es) * s)
    d.1 * u + d.2.1 * v + d.2.2 * s ≤ 0 ∧
      -(d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2) ≤ 2 * (a * (1 - es)) * (d.1 * u + d.2.1 * v + d.2.2 * s) := by
  obtain ⟨x, y, z⟩ := Q
  intro d
  have hb : 0 < 1 - es := by linarith
  have on' : (x ^ 2 + y ^ 2) * (1 - es) + z ^ 2 = a ^ 2 * (1 - es) := by
    unfold level at on; simp only at on; field_simp at on; linarith
  have key : 2 * (a * (1 - es)) * (d.1 * u + d.2.1 * v + d.2.2 * s) =
      -(w * ((1 - es) * (d.1 ^ 2 + d.2.1 ^ 2) + d.2.2 ^ 2)) := by
    simp only [d]
    field_simp
    linear_combination w ^ 2 * on' - a ^ 2 * (1 - es) * unit + a ^ 2 * (1 - es) * w2
  have q0 : 0 ≤ (1 - es) * (d.1 ^ 2 + d.2.1 ^ 2) + d.2.2 ^ 2 := by positivity
  constructor
  · by_contra hc
    have h2 : 0 < 2 * (a * (1 - es)) * (d.1 * u + d.2.1 * v + d.2.2 * s) := mul_pos (by positivity) (not_le.mp hc)
    rw [key] at h2
    have := mul_nonneg hw.le q0
    linarith
  · rw [key]
    have a1 : w * ((1 - es) * (d.1 ^ 2 + d.2.1 ^ 2) + d.2.2 ^ 2) ≤ 1 * ((1 - es) * (d.1 ^ 2 + d.2.1 ^ 2) + d.2.2 ^ 2) :=
      mul_le_mul_of_nonneg_right hw1 q0
    have a2 : 0 ≤ es * (d.1 ^ 2 + d.2.1 ^ 2) := by positivity
    linarith

/-- `geodetic_to_cartesian`, ellipsoid or sphere, every longitude and latitude, for a height from `-a (1 - es)` (6335 km
under the Earth) upwards: `|h|` is the shortest distance from the point to the ellipsoid, the point of height zero is
where it is reached, and the point is outside the ellipsoid exactly when `h > 0`. -/
theorem x3_height_is_the_distance (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1)
    (lam phi h : ℝ) (deep : -(e.a * (1 - e.es)) ≤ h) :
    let p := Gen.engine.geodetic_to_cartesian e lam phi h
    let foot := Gen.engine.geodetic_to_cartesian e lam phi 0
    level e.a e.es foot = 1 ∧ distance p foot = |h| ∧
      (∀ Q : V, level e.a e.es Q = 1 → |h| ≤ distance p Q) ∧ (1 < level e.a e.es p ↔ 0 < h) := by
  intro p foot
  have hb : 0 < 1 - e.es := by linarith
  have hsc := sin_sq_add_cos_sq phi
  have hl := sin_sq_add_cos_sq lam
  have hwpos : 0 < 1 - e.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr hwpos
  have w2 : w ^ 2 = 1 - e.es * sin phi ^ 2 := by rw [hw]; exact sq_sqrt hwpos.le
  have w1 : w ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [w2]; nlinarith [mul_nonneg h0 (sq_nonneg (sin phi))]
  have hp : p = _ := x3_h_forward e lam phi h
  have hf : foot = _ := x3_h_forward e lam phi 0
  rw [← hw] at hp hf
  have unit : (cos phi * cos lam) ^ 2 + (cos phi * sin lam) ^ 2 + sin phi ^ 2 = 1 := by
    linear_combination cos phi ^ 2 * hl + hsc
  have onf : level e.a e.es foot = 1 := by
    rw [hf]; unfold level; simp only [add_zero]
    field_simp
    rw [w2]
    linear_combination cos phi ^ 2 * hl + hsc
  refine ⟨onf, ?_, fun Q hQ => ?_, ?_⟩
  · rw [hp, hf, distance]
    rw [show ((e.a / w + h) * cos phi * cos lam - (e.a / w + 0) * cos phi * cos lam) ^ 2 +
      ((e.a / w + h) * cos phi * sin lam - (e.a / w + 0) * cos phi * sin lam) ^ 2 +
      ((e.a / w * (1 - e.es) + h) * sin phi - (e.a / w * (1 - e.es) + 0) * sin phi) ^ 2 = h ^ 2 by
        linear_combination h ^ 2 * unit, sqrt_sq_eq_abs]
  · obtain ⟨s1, s2⟩ := x3_h_support ha h0 h1 w0 w1 unit w2 Q hQ
    simp only at s1 s2
    rw [distance]
    apply le_sqrt_of_sq_le
    rw [sq_abs, hp]
    simp only
    set d1 := Q.1 - e.a / w * (cos phi * cos lam) with hd1
    set d2 := Q.2.1 - e.a / w * (cos phi * sin lam) with hd2
    set d3 := Q.2.2 - e.a / w * (1 - e.es) * sin phi with hd3
    set g := d1 * (cos phi * cos lam) + d2 * (cos phi * sin lam) + d3 * sin phi with hg
    have ex : ((e.a / w + h) * cos phi * cos lam - Q.1) ^ 2 + ((e.a / w + h) * cos phi * sin lam - Q.2.1) ^ 2 +
        ((e.a / w * (1 - e.es) + h) * sin phi - Q.2.2) ^ 2 = d1 ^ 2 + d2 ^ 2 + d3 ^ 2 - 2 * h * g + h ^ 2 := by
      rw [hg, hd1, hd2, hd3]; linear_combination h ^ 2 * unit
    rw [ex]
    rcases le_total 0 h with hh | hh
    · have := mul_nonneg hh (neg_nonneg.mpr s1)
      linarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3]
    · have := mul_nonneg (by linarith : 0 ≤ h + e.a * (1 - e.es)) (neg_nonneg.mpr s1)
      linarith
  · have ex : level e.a e.es p = 1 + h * (2 / (e.a * w) + h * ((cos phi ^ 2 * (1 - e.es) + sin phi ^ 2) /
        (e.a ^ 2 * (1 - e.es)))) := by
      rw [hp]; unfold level; simp only
      field_simp
      linear_combination ((1 - e.es) * (e.a + h * w) ^ 2 * cos phi ^ 2) * hl +
        (e.a ^ 2 * (1 - e.es) + 2 * e.a * h * w * (1 - e.es)) * hsc - e.a ^ 2 * (1 - e.es) * w2
    have c1 : (cos phi ^ 2 * (1 - e.es) + sin phi ^ 2) / (e.a ^ 2 * (1 - e.es)) ≤ 1 / (e.a ^ 2 * (1 - e.es)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg h0 (sq_nonneg (cos phi))]
    have c0 : 0 ≤ (cos phi ^ 2 * (1 - e.es) + sin phi ^ 2) / (e.a ^ 2 * (1 - e.es)) := by positivity
    have pos : 0 < 2 / (e.a * w) + h * ((cos phi ^ 2 * (1 - e.es) + sin phi ^ 2) / (e.a ^ 2 * (1 - e.es))) := by
      have b1 : 2 / e.a ≤ 2 / (e.a * w) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have b2 : -(1 / e.a) ≤ h * ((cos phi ^ 2 * (1 - e.es) + sin phi ^ 2) / (e.a ^ 2 * (1 - e.es))) := by
        rcases le_total 0 h with hh | hh
        · exact le_trans (by rw [neg_nonpos]; positivity) (mul_nonneg hh c0)
        · have h2 : -(e.a * (1 - e.es)) * (1 / (e.a ^ 2 * (1 - e.es))) = -(1 / e.a) := by field_simp
          rw [← h2]
          calc -(e.a * (1 - e.es)) * (1 / (e.a ^ 2 * (1 - e.es))) ≤ h * (1 / (e.a ^ 2 * (1 - e.es))) :=
                mul_le_mul_of_nonneg_right deep (by positivity)
            _ ≤ _ := mul_le_mul_of_nonpos_left c1 hh
      have b3 : 0 < 1 / e.a := by positivity
      have b4 : 2 / e.a = 2 * (1 / e.a) := by ring
      linarith
    rw [ex]
    constructor
    · intro hh
      by_contra hc
      have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) pos.le
      linarith
    · intro hh
      have := mul_pos hh pos
      linarith

/-! ## Every point of space has one place and one height -/

theorem x3_h_level {a es w c s cl sl h : ℝ} (ha : 0 < a) (h1 : es < 1) (w0 : 0 < w) (w2 : w ^ 2 = 1 - es * s ^ 2)
    (hsc : s ^ 2 + c ^ 2 = 1) (hl : sl ^ 2 + cl ^ 2 = 1) :
    level a es ((a / w + h) * c * cl, (a / w + h) * c * sl, (a / w * (1 - es) + h) * s) =
      1 + h * (2 * (a * (1 - es)) / w + h * (c ^ 2 * (1 - es) + s ^ 2)) / (a ^ 2 * (1 - es)) := by
  have hb : 0 < 1 - es := by linarith
  unfold level; simp only
  field_simp
  linear_combination ((1 - es) * (a + h * w) ^ 2 * c ^ 2) * hl +
    (a ^ 2 * (1 - es) + 2 * a * h * w * (1 - es)) * hsc - a ^ 2 * (1 - es) * w2

/-- The latitude whose normal passes through the point at the distance `r` from the axis and the height `z` over the
equator, on the side of `z`. -/
theorem x3_h_normal {a es r z : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (hr : 0 ≤ r) :
    ∃ phi, |phi| ≤ π / 2 ∧ 0 ≤ sin phi * z ∧
      r * sin phi - z * cos phi = a / √(1 - es * sin phi ^ 2) * es * sin phi * cos phi := by
  have hw : ∀ p : ℝ, √(1 - es * sin p ^ 2) ≠ 0 := fun p =>
    (sqrt_pos.mpr (by nlinarith [sin_sq_le_one p, sq_nonneg (sin p)])).ne'
  have cont : Continuous fun p => r * sin p - z * cos p - a / √(1 - es * sin p ^ 2) * es * sin p * cos p := by
    have : Continuous fun p => a / √(1 - es * sin p ^ 2) := by
      refine Continuous.div continuous_const (by fun_prop) hw
    fun_prop
  have pp := pi_pos
  rcases le_total 0 z with hz | hz
  · obtain ⟨p, ⟨p0, p1⟩, e⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ π / 2) cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ by simp [hr, hz])
    exact ⟨p, abs_le.mpr ⟨by linarith, p1⟩, mul_nonneg (sin_nonneg_of_nonneg_of_le_pi p0 (by linarith)) hz, by
      simp only at e; linarith⟩
  · obtain ⟨p, ⟨p0, p1⟩, e⟩ := intermediate_value_Icc (by linarith : -(π / 2) ≤ (0 : ℝ)) cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ by simp [hr, hz])
    exact ⟨p, abs_le.mpr ⟨p0, by linarith⟩,
      mul_nonneg_of_nonpos_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le p1 (by linarith)) hz, by
      simp only at e; linarith⟩

theorem x3_h_upper {n b s c h : ℝ} (hn : 0 < n) (hb : 0 < b) (b1 : b ≤ 1) (one : s ^ 2 + c ^ 2 = 1) (hc : 0 ≤ c)
    (g1 : 0 ≤ (n + h) * c) (g2 : 0 ≤ s * ((n * b + h) * s)) (neg : h < 0) :
    0 < 2 * (n * b) + h * (c ^ 2 * b + s ^ 2) := by
  have nb : 0 < n * b := mul_pos hn hb
  by_cases s0 : s = 0
  · have c1 : c = 1 := by
      rw [s0] at one
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : c ^ 2 = 1 ^ 2) with h | h
      · exact h
      · linarith
    rw [c1, mul_one] at g1
    rw [c1, s0]
    have := mul_nonneg g1 hb.le
    linarith [show h * (1 ^ 2 * b + 0 ^ 2) = h * b by ring, show (n + h) * b = n * b + h * b by ring]
  · have g3 : 0 ≤ n * b + h := by
      rw [show s * ((n * b + h) * s) = (n * b + h) * s ^ 2 by ring] at g2
      exact nonneg_of_mul_nonneg_left g2 (by positivity)
    have k : c ^ 2 * b + s ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left b1 (sq_nonneg c)
      linarith
    have := mul_le_mul_of_nonpos_left k neg.le
    linarith

theorem x3_h_same {es s s' : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (hs : s ^ 2 ≤ 1) (hs' : s' ^ 2 ≤ 1)
    (e : s / √(1 - es * s ^ 2) = s' / √(1 - es * s' ^ 2)) : s = s' := by
  have p : 0 < 1 - es * s ^ 2 := by nlinarith [sq_nonneg s]
  have p' : 0 < 1 - es * s' ^ 2 := by nlinarith [sq_nonneg s']
  have q := sqrt_pos.mpr p
  have q' := sqrt_pos.mpr p'
  have e2 := congrArg (· ^ 2) e
  simp only [div_pow, sq_sqrt p.le, sq_sqrt p'.le] at e2
  rw [div_eq_div_iff p.ne' p'.ne'] at e2
  have e3 : s ^ 2 = s' ^ 2 := by linarith
  rw [e3] at e
  exact (div_left_inj' q'.ne').mp e

/-- For a height of zero or more, the foot is the only nearest point. -/
theorem x3_h_nearest (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h : ℝ)
    (hh : 0 ≤ h) (Q : V) (on : level e.a e.es Q = 1)
    (near : distance (Gen.engine.geodetic_to_cartesian e lam phi h) Q = h) :
    Q = Gen.engine.geodetic_to_cartesian e lam phi 0 := by
  have hwpos : 0 < 1 - e.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  rw [show Gen.engine.geodetic_to_cartesian e lam phi h = _ from x3_h_forward e lam phi h] at near
  rw [show Gen.engine.geodetic_to_cartesian e lam phi 0 = _ from x3_h_forward e lam phi 0]
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr hwpos
  have w2 : w ^ 2 = 1 - e.es * sin phi ^ 2 := by rw [hw]; exact sq_sqrt hwpos.le
  have w1 : w ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [w2]; linarith [mul_nonneg h0 (sq_nonneg (sin phi))]
  rw [← hw] at near ⊢
  have unit : (cos phi * cos lam) ^ 2 + (cos phi * sin lam) ^ 2 + sin phi ^ 2 = 1 := by
    linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi
  obtain ⟨s1, -⟩ := x3_h_support ha h0 h1 w0 w1 unit w2 Q on
  obtain ⟨x, y, z⟩ := Q
  unfold distance at near
  simp only at near s1
  have sq : _ ^ 2 = h ^ 2 := congrArg (· ^ 2) near
  rw [sq_sqrt (by positivity)] at sq
  obtain ⟨d1, h1'⟩ : ∃ d, d = x - e.a / w * (cos phi * cos lam) := ⟨_, rfl⟩
  obtain ⟨d2, h2'⟩ : ∃ d, d = y - e.a / w * (cos phi * sin lam) := ⟨_, rfl⟩
  obtain ⟨d3, h3'⟩ : ∃ d, d = z - e.a / w * (1 - e.es) * sin phi := ⟨_, rfl⟩
  rw [← h1', ← h2', ← h3'] at s1
  have key : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 = 2 * h * (d1 * (cos phi * cos lam) + d2 * (cos phi * sin lam) + d3 * sin phi) := by
    rw [h1', h2', h3']
    linear_combination sq - h ^ 2 * unit
  have le : 2 * h * (d1 * (cos phi * cos lam) + d2 * (cos phi * sin lam) + d3 * sin phi) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) s1
  have z1 : d1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith [sq_nonneg d2, sq_nonneg d3]) (sq_nonneg d1))
  have z2 : d2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith [sq_nonneg d1, sq_nonneg d3]) (sq_nonneg d2))
  have z3 : d3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by linarith [sq_nonneg d1, sq_nonneg d2]) (sq_nonneg d3))
  simp only [Prod.mk.injEq, add_zero]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Every point of space that is on the ellipsoid (or the sphere) or outside is the image by `geodetic_to_cartesian` of a
longitude, a latitude and a height of zero or more; there is only one such latitude and one such height, and, off the
axis, one longitude in `(-180°, 180°]`. -/
theorem x3_every_point_has_one_place (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1)
    (p : V) (out : 1 ≤ level e.a e.es p) :
    ∃ lam phi h : ℝ, (-π < lam ∧ lam ≤ π) ∧ |phi| ≤ π / 2 ∧ 0 ≤ h ∧
      Gen.engine.geodetic_to_cartesian e lam phi h = p ∧
      ∀ lam' phi' h' : ℝ, |phi'| ≤ π / 2 → 0 ≤ h' → Gen.engine.geodetic_to_cartesian e lam' phi' h' = p →
        phi' = phi ∧ h' = h ∧ (cos phi ≠ 0 → -π < lam' → lam' ≤ π → lam' = lam) := by
  have hb : 0 < 1 - e.es := by linarith
  obtain ⟨x, y, z⟩ := p
  obtain ⟨phi, hphi, side, root⟩ := x3_h_normal (a := e.a) (z := z) h0 h1 (sqrt_nonneg (x ^ 2 + y ^ 2))
  have c0 : 0 ≤ cos phi := cos_nonneg_of_mem_Icc (abs_le.mp hphi)
  have hsc := sin_sq_add_cos_sq phi
  have hwpos : 0 < 1 - e.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr hwpos
  have w2 : w ^ 2 = 1 - e.es * sin phi ^ 2 := by rw [hw]; exact sq_sqrt hwpos.le
  rw [← hw] at root
  obtain ⟨r, hr⟩ : ∃ r, r = √(x ^ 2 + y ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact sqrt_nonneg _
  have hx : r * cos (Complex.arg ⟨x, y⟩) = x := by
    have := Complex.norm_mul_cos_arg ⟨x, y⟩
    rwa [Complex.norm_eq_sqrt_sq_add_sq, ← hr] at this
  have hy : r * sin (Complex.arg ⟨x, y⟩) = y := by
    have := Complex.norm_mul_sin_arg ⟨x, y⟩
    rwa [Complex.norm_eq_sqrt_sq_add_sq, ← hr] at this
  rw [← hr] at root
  obtain ⟨lam, hlam⟩ : ∃ l, l = Complex.arg ⟨x, y⟩ := ⟨_, rfl⟩
  have lam1 : -π < lam ∧ lam ≤ π := by rw [hlam]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [← hlam] at hx hy
  have nw : e.a / w * w ^ 2 = e.a / w - e.a / w * e.es * sin phi ^ 2 := by rw [w2]; ring
  obtain ⟨h, hh⟩ : ∃ h, h = r * cos phi + z * sin phi - e.a / w * w ^ 2 := ⟨_, rfl⟩
  have e1 : (e.a / w + h) * cos phi = r := by
    rw [hh, nw]; linear_combination r * hsc - sin phi * root
  have e2 : (e.a / w * (1 - e.es) + h) * sin phi = z := by
    rw [hh, nw]; linear_combination z * hsc + cos phi * root + e.a / w * e.es * sin phi * hsc
  have fw : Gen.engine.geodetic_to_cartesian e lam phi h = (x, y, z) := by
    rw [show Gen.engine.geodetic_to_cartesian e lam phi h = _ from x3_h_forward e lam phi h, ← hw, e1, e2, hx, hy]
  have h00 : 0 ≤ h := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have lev := x3_h_level (h := h) ha h1 w0 w2 hsc (sin_sq_add_cos_sq lam)
    rw [e1, e2, hx, hy] at lev
    rw [lev] at out
    have t : 0 < 2 * (e.a * (1 - e.es)) / w + h * (cos phi ^ 2 * (1 - e.es) + sin phi ^ 2) := by
      rw [show 2 * (e.a * (1 - e.es)) / w = 2 * (e.a / w * (1 - e.es)) by ring]
      exact x3_h_upper (by positivity) hb (by linarith) hsc c0 (by rw [e1]; exact r0) (by rw [e2]; exact side) hneg
    have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg t) (by positivity : 0 < e.a ^ 2 * (1 - e.es))
    linarith
  refine ⟨lam, phi, h, lam1, hphi, h00, fw, fun lam' phi' h' hphi' h0' fw' => ?_⟩
  have A := x3_height_is_the_distance e ha h0 h1 lam phi h (by linarith [mul_pos ha hb])
  have B := x3_height_is_the_distance e ha h0 h1 lam' phi' h' (by linarith [mul_pos ha hb])
  simp only [fw, fw', abs_of_nonneg h00, abs_of_nonneg h0'] at A B
  obtain ⟨a1, a2, a3, -⟩ := A
  obtain ⟨b1, b2, b3, -⟩ := B
  have hhh : h' = h := le_antisymm (a2 ▸ b3 _ a1) (b2 ▸ a3 _ b1)
  have foot : Gen.engine.geodetic_to_cartesian e lam' phi' 0 = Gen.engine.geodetic_to_cartesian e lam phi 0 := by
    refine x3_h_nearest e ha h0 h1 lam phi h h00 _ b1 ?_
    rw [fw, b2, hhh]
  have hwpos' : 0 < 1 - e.es * sin phi' ^ 2 := by nlinarith [sin_sq_le_one phi', sq_nonneg (sin phi')]
  have w0' := sqrt_pos.mpr hwpos'
  rw [show Gen.engine.geodetic_to_cartesian e lam phi 0 = _ from x3_h_forward e lam phi 0,
    show Gen.engine.geodetic_to_cartesian e lam' phi' 0 = _ from x3_h_forward e lam' phi' 0] at foot
  simp only [Prod.mk.injEq, add_zero] at foot
  obtain ⟨f1, f2, f3⟩ := foot
  have hsin : sin phi' = sin phi := by
    apply x3_h_same h0 h1 (sin_sq_le_one _) (sin_sq_le_one _)
    have k : e.a * (1 - e.es) ≠ 0 := by positivity
    apply mul_left_cancel₀ k
    linear_combination f3
  have hp' : phi' = phi := injOn_sin (abs_le.mp hphi') (abs_le.mp hphi) hsin
  refine ⟨hp', hhh, fun hc l1 l2 => ?_⟩
  subst hp'
  have k : e.a / √(1 - e.es * sin phi' ^ 2) * cos phi' ≠ 0 := mul_ne_zero (div_pos ha w0').ne' hc
  have hcos := mul_left_cancel₀ k f1
  have hsn := mul_left_cancel₀ k f2
  rw [← arg_of (x := cos lam) (y := sin lam) one_pos (by rw [one_mul, hcos]) (by rw [one_mul, hsn]) l1 l2]
  exact arg_of one_pos (one_mul _).symm (one_mul _).symm lam1.1 lam1.2

end

end ProjModel.X3Height
