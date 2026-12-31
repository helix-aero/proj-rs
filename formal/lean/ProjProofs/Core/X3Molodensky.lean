import ProjProofs.LemmasB
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.datum_ops.s01

/-! # `molodensky`: the exact first order of the passage by geocentric coordinates -/

namespace ProjModel.X3Molodensky

noncomputable section

open Real LemmasB Gen.engine.datum_ops

theorem x3_n_forward (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h : ℝ) :
    let n := e.a / √(1 - e.es * sin phi ^ 2)
    Gen.engine.geodetic_to_cartesian e lam phi h =
      ((n + h) * cos phi * cos lam, (n + h) * cos phi * sin lam, (n * (1 - e.es) + h) * sin phi) := by
  simp only [Gen.engine.geodetic_to_cartesian, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a']
  num_goal
  split_ifs with h0
  · simp [h0]
  · rw [show e.es * sin phi * sin phi = e.es * sin phi ^ 2 by ring]

theorem x3_n_vertical (a es phi : ℝ) : prime_vertical a es phi = a / √(1 - es * sin phi ^ 2) := by
  unfold prime_vertical
  num_goal
  simp only [Id.run]
  split_ifs with h0
  · simp [h0]
  · rw [show es * sin phi * sin phi = es * sin phi ^ 2 by ring]

theorem x3_n_meridian (a es phi : ℝ) (h1 : es < 1) :
    meridian a es phi = a * (1 - es) / √(1 - es * sin phi ^ 2) ^ 3 := by
  have hb : 0 < 1 - es := by linarith
  unfold meridian
  num_goal
  simp only [Id.run]
  split_ifs with c0 c1 c2
  · simp [c0]
  · simp [c1]
  · have hs : sin phi ^ 2 = 1 := by
      rcases abs_choice phi with h | h <;> rw [h] at c2
      · rw [c2, sin_pi_div_two, one_pow]
      · rw [show phi = -(π / 2) by linarith, sin_neg, sin_pi_div_two]; norm_num
    rw [hs, mul_one]
    have hr : √(1 - es) ^ 2 = 1 - es := sq_sqrt hb.le
    have hp : 0 < √(1 - es) := sqrt_pos.mpr hb
    rw [div_eq_div_iff hp.ne' (by positivity)]
    have e : √(1 - es) ^ 3 = (1 - es) * √(1 - es) := by rw [pow_succ, hr]
    rw [e]; ring
  · have hw : 0 ≤ 1 - es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
    rw [show es * sin phi * sin phi = es * sin phi ^ 2 by ring]
    generalize 1 - es * sin phi ^ 2 = u at *
    congr 1
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hw]
    norm_num

/-- The numbers of `molodensky` in its standard form, solved: the three displacements in metres. -/
theorem x3_n_standard (o : Molodensky ℝ) (hf : o.form = .Standard) (h1 : o.frame.earth.es < 1)
    (lam phi h dlam dphi dh : ℝ) (ok : o.deltas lam phi h = .ok (dlam, dphi, dh)) :
    let a := o.frame.earth.a
    let g := 1 - o.frame.earth.f
    let es := o.frame.earth.es
    let w := √(1 - es * sin phi ^ 2)
    (a * (1 - es) / w ^ 3 + h) * dphi = -o.dx * sin phi * cos lam - o.dy * sin phi * sin lam + o.dz * cos phi
        + a / w * es * sin phi * cos phi * o.da / a
        + sin phi * cos phi * (a * (1 - es) / w ^ 3 / g + a / w * g) * o.df ∧
      (a / w + h) * cos phi * dlam = -o.dx * sin lam + o.dy * cos lam ∧
      dh = o.dx * cos phi * cos lam + o.dy * cos phi * sin lam + o.dz * sin phi - a / (a / w) * o.da
        + a / w * g * sin phi * sin phi * o.df := by
  intro a g es w
  unfold Molodensky.deltas at ok
  simp only [hf, Gen.ellipsoid.Ellipsoid.a', Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.flattening,
    x3_n_vertical, x3_n_meridian _ _ _ h1] at ok
  unfold Molodensky.longitude_shift at ok
  num_at ok
  split at ok
  · cases ok
  rename_i hd
  by_cases hr : √(o.dx ^ 2 + o.dy ^ 2) = 0
  · simp only [hr, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok
    have hz := (sqrt_eq_zero (by positivity)).mp hr
    have hx : o.dx = 0 := by nlinarith [sq_nonneg o.dx, sq_nonneg o.dy]
    have hy : o.dy = 0 := by nlinarith [sq_nonneg o.dx, sq_nonneg o.dy]
    obtain ⟨r1, r2, r3⟩ := ok
    refine ⟨?_, ?_, ?_⟩
    · rw [← r2, mul_div_cancel₀ _ hd]
    · rw [← r1, hx, hy]; ring
    · rw [← r3]
  · simp only [hr, ite_false] at ok
    split at ok
    · cases ok
    · rename_i hl
      split at hl
      · cases hl
      rename_i hfar
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok hl
      obtain ⟨r1, r2, r3⟩ := ok
      have hne : (a / w + h) * cos phi ≠ 0 := by
        intro hz
        apply hfar
        show |(a / w + h) * cos phi| ≤ _
        rw [hz, abs_zero]; positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [← r2, mul_div_cancel₀ _ hd]
      · rw [← r1, ← hl, mul_div_cancel₀ _ hne]
      · rw [← r3]

/-- The ellipsoid of a pair `(a, f)`, as far as the passage to geocentric coordinates reads it. -/
def shape (a f : ℝ) : Gen.ellipsoid.Ellipsoid ℝ := { a := a, f := f, es := f * (2 - f), e := 0, n := 0, ra := 0 }

theorem x3_n_shape (e : Gen.ellipsoid.Ellipsoid ℝ) (hes : e.es = e.f * (2 - e.f)) (lam phi h : ℝ) :
    Gen.engine.geodetic_to_cartesian (shape e.a e.f) lam phi h = Gen.engine.geodetic_to_cartesian e lam phi h := by
  have h1 := x3_n_forward (shape e.a e.f) lam phi h
  have h2 := x3_n_forward e lam phi h
  rw [h1, h2, hes]
  rfl

theorem x3_n_algebra {a f h s c p q w U dl dp dh dx dy dz da df : ℝ} (hU : U = (1 - f * (2 - f) * s ^ 2) * U ^ 3)
    (hw : w = (1 - f * (2 - f) * s ^ 2) * U) (sc : s ^ 2 + c ^ 2 = 1) (pq : p ^ 2 + q ^ 2 = 1)
    (e1 : (a * (1 - f) ^ 2 * U ^ 3 + h) * dp = -dx * s * q - dy * s * p + dz * c + f * (2 - f) * s * c * da * U
        + s * c * (a * (1 - f) * U ^ 3 + a * U * (1 - f)) * df)
    (e2 : (a * U + h) * c * dl = -dx * p + dy * q)
    (e3 : dh = dx * c * q + dy * c * p + dz * s - w * da + a * U * (1 - f) * s * s * df) :
    let dn := da * U + a * ((1 - f) * df * s ^ 2 + f * (2 - f) * s * c * dp) * U ^ 3
    ((dn + dh) * c - (a * U + h) * s * dp) * q - (a * U + h) * c * p * dl = dx ∧
      ((dn + dh) * c - (a * U + h) * s * dp) * p + (a * U + h) * c * q * dl = dy ∧
      (dn * (1 - f * (2 - f)) - a * U * (2 * (1 - f) * df) + dh) * s +
        (a * U * (1 - f * (2 - f)) + h) * c * dp = dz := by
  intro dn
  have A : (dn + dh) * c - (a * U + h) * s * dp = dx * q + dy * p := by
    simp only [dn]
    linear_combination (-s) * e1 + c * e3 + (dx * q + dy * p + a * s * dp * (f * (2 - f)) * U ^ 3) * sc
      - da * c * hw - a * s * dp * hU
  refine ⟨?_, ?_, ?_⟩
  · rw [A]; linear_combination -p * e2 + dx * pq
  · rw [A]; linear_combination q * e2 + dy * pq
  · simp only [dn]
    linear_combination c * e1 + s * e3 + (dz + s * da * U * (f * (2 - f)) + a * (1 - f) * s * df * (U ^ 3 + U)) * sc
      - s * da * hw + (a * (1 - f) ^ 2 * c * dp - a * (1 - f) * s * df) * hU

/-- Standard form of `molodensky`, on an ellipsoid with `0 ≤ es < 1`, `es = f (2 - f)`, wherever it answers: its three
answers are the exact first order of the change of datum. Move the ellipsoid by `t (da, df)` and the point by
`t (dlam, dphi, dh)`: the geocentric point leaves at the speed `(dx, dy, dz)`, the translation asked. -/
theorem x3_molodensky_first_order (o : Molodensky ℝ) (hf : o.form = .Standard)
    (h0 : 0 ≤ o.frame.earth.es) (h1 : o.frame.earth.es < 1) (ha : 0 < o.frame.earth.a)
    (hes : o.frame.earth.es = o.frame.earth.f * (2 - o.frame.earth.f)) (lam phi h dlam dphi dh : ℝ)
    (ok : o.deltas lam phi h = .ok (dlam, dphi, dh)) :
    let path := fun t : ℝ => Gen.engine.geodetic_to_cartesian
      (shape (o.frame.earth.a + t * o.da) (o.frame.earth.f + t * o.df)) (lam + t * dlam) (phi + t * dphi) (h + t * dh)
    path 0 = Gen.engine.geodetic_to_cartesian o.frame.earth lam phi h ∧
      HasDerivAt path (o.dx, o.dy, o.dz) 0 := by
  intro path
  refine ⟨by simp only [path, zero_mul, add_zero]; exact x3_n_shape _ hes lam phi h, ?_⟩
  simp only [path]
  clear path
  obtain ⟨e1, e2, e3⟩ := x3_n_standard o hf h1 lam phi h dlam dphi dh ok
  have hw2 : 0 < 1 - o.frame.earth.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  rw [hes] at e1 e2 e3 hw2 h1
  generalize o.frame.earth.a = a at *
  generalize o.frame.earth.f = f at *
  have hg : (1 - f) ≠ 0 := by
    intro hz
    have : f = 1 := by linarith
    rw [this] at h1; norm_num at h1
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - f * (2 - f) * sin phi ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr hw2
  have w2 : w ^ 2 = 1 - f * (2 - f) * sin phi ^ 2 := by rw [hw]; exact sq_sqrt hw2.le
  rw [← hw] at e1 e2 e3
  have alg := x3_n_algebra (a := a) (f := f) (h := h) (s := sin phi) (c := cos phi) (p := sin lam) (q := cos lam) (w := w)
    (U := 1 / w) (dl := dlam) (dp := dphi) (dh := dh) (dx := o.dx) (dy := o.dy) (dz := o.dz) (da := o.da) (df := o.df)
    (by rw [← w2]; field_simp) (by rw [← w2]; field_simp) (sin_sq_add_cos_sq phi) (sin_sq_add_cos_sq lam)
    (by
      have k : a * (1 - f * (2 - f)) / w ^ 3 = a * (1 - f) ^ 2 * (1 / w) ^ 3 := by field_simp; ring
      have k3 : a * (1 - f) ^ 2 * (1 / w) ^ 3 / (1 - f) = a * (1 - f) * (1 / w) ^ 3 := by field_simp
      rw [k, k3] at e1
      rw [e1]; field_simp)
    (by rw [show a * (1 / w) = a / w by ring]; exact e2)
    (by rw [e3, show a / (a / w) = w by field_simp]; ring)
  have dlin : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    intro x y; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have da' := dlin a o.da
  have df' := dlin f o.df
  have dh' := dlin h dh
  have dphi' := dlin phi dphi
  have dlam' := dlin lam dlam
  have ds := dphi'.sin
  have dc := dphi'.cos
  have dsl := dlam'.sin
  have dcl := dlam'.cos
  have dE := df'.mul (df'.const_sub 2)
  have dw := (((dE.mul (ds.pow 2)).const_sub 1)).sqrt (by simpa using hw2.ne')
  have dn := da'.div dw (by simpa using (sqrt_pos.mpr hw2).ne')
  have X := ((dn.add dh').mul dc).mul dcl
  have Y := ((dn.add dh').mul dc).mul dsl
  have Z := ((dn.mul (dE.const_sub 1)).add dh').mul ds
  have e : (fun t : ℝ => Gen.engine.geodetic_to_cartesian (shape (a + t * o.da) (f + t * o.df)) (lam + t * dlam)
      (phi + t * dphi) (h + t * dh)) = fun t => ((((a + t * o.da) / √(1 - (f + t * o.df) * (2 - (f + t * o.df)) * sin (phi + t * dphi) ^ 2) +
      (h + t * dh)) * cos (phi + t * dphi)) * cos (lam + t * dlam),
      (((a + t * o.da) / √(1 - (f + t * o.df) * (2 - (f + t * o.df)) * sin (phi + t * dphi) ^ 2) +
      (h + t * dh)) * cos (phi + t * dphi)) * sin (lam + t * dlam),
      ((a + t * o.da) / √(1 - (f + t * o.df) * (2 - (f + t * o.df)) * sin (phi + t * dphi) ^ 2) *
        (1 - (f + t * o.df) * (2 - (f + t * o.df))) + (h + t * dh)) * sin (phi + t * dphi)) := by
    funext t
    exact x3_n_forward (shape (a + t * o.da) (f + t * o.df)) (lam + t * dlam) (phi + t * dphi) (h + t * dh)
  rw [e]
  refine HasDerivAt.prodMk (X.congr_deriv ?_) (HasDerivAt.prodMk (Y.congr_deriv ?_) (Z.congr_deriv ?_))
  · refine Eq.trans ?_ alg.1
    simp only [zero_mul, add_zero, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, ← hw]
    field_simp
    ring
  · refine Eq.trans ?_ alg.2.1
    simp only [zero_mul, add_zero, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, ← hw]
    field_simp
    ring
  · refine Eq.trans ?_ alg.2.2
    simp only [zero_mul, add_zero, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, ← hw]
    field_simp
    ring

/-! ## The abridged form -/

theorem x3_n_abridged (o : Molodensky ℝ) (hf : o.form = .Abridged) (h1 : o.frame.earth.es < 1) (h0 : 0 ≤ o.frame.earth.es)
    (ha : 0 < o.frame.earth.a)
    (lam phi h dlam dphi dh : ℝ) (ok : o.deltas lam phi h = .ok (dlam, dphi, dh)) :
    let a := o.frame.earth.a
    let es := o.frame.earth.es
    let w := √(1 - es * sin phi ^ 2)
    let k := a * o.df + o.frame.earth.f * o.da
    a * (1 - es) / w ^ 3 * dphi = -o.dx * sin phi * cos lam - o.dy * sin phi * sin lam + o.dz * cos phi +
        k * (2 * sin phi * cos phi) ∧
      a / w * cos phi * dlam = -o.dx * sin lam + o.dy * cos lam ∧
      dh = o.dx * cos phi * cos lam + o.dy * cos phi * sin lam + o.dz * sin phi - o.da + k * sin phi ^ 2 := by
  intro a es w k
  have hw : 0 < w := sqrt_pos.mpr (by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)])
  have hr : a * (1 - es) / w ^ 3 ≠ 0 := by
    have : 0 < 1 - es := by linarith
    positivity
  unfold Molodensky.deltas at ok
  simp only [hf, Gen.ellipsoid.Ellipsoid.a', Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.flattening,
    x3_n_vertical, x3_n_meridian _ _ _ h1] at ok
  unfold Molodensky.longitude_shift at ok
  num_at ok
  by_cases hs : √(o.dx ^ 2 + o.dy ^ 2) = 0
  · simp only [hs, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok
    have z := (sqrt_eq_zero (by positivity)).mp hs
    have zx : o.dx = 0 := by nlinarith [sq_nonneg o.dx, sq_nonneg o.dy]
    have zy : o.dy = 0 := by nlinarith [sq_nonneg o.dx, sq_nonneg o.dy]
    obtain ⟨e1, e2, e3⟩ := ok
    refine ⟨?_, ?_, ?_⟩
    · rw [← e2, mul_div_cancel₀ _ hr, sin_two_mul]
    · rw [← e1, zx, zy]; ring
    · rw [← e3]; simp only [k]; ring
  · simp only [hs, ite_false] at ok
    split at ok
    · cases ok
    · rename_i hl
      split at hl
      · cases hl
      rename_i hax
      have hax' : a / w * cos phi ≠ 0 := by
        intro z
        apply hax
        show |a / w * cos phi| ≤ _
        rw [z, abs_zero]
        exact sqrt_nonneg _
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok hl
      obtain ⟨e1, e2, e3⟩ := ok
      refine ⟨?_, ?_, ?_⟩
      · rw [← e2, mul_div_cancel₀ _ hr, sin_two_mul]
      · rw [← e1, ← hl, mul_div_cancel₀ _ hax']
      · rw [← e3]; simp only [k]; ring

theorem x3_n_gaps {f w s c : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1 / 100) (hw : 0 < w) (w2 : w ^ 2 = 1 - f * (2 - f) * s ^ 2)
    (one : s ^ 2 + c ^ 2 = 1) :
    |s * c * (f * (2 - f) / w - 2 * f)| ≤ f ^ 2 ∧ |s * c * ((1 - f) / w ^ 3 + (1 - f) / w - 2)| ≤ 2 * f ∧
      |1 - w - f * s ^ 2| ≤ f ^ 2 ∧ |((1 - f) / w - 1) * s ^ 2| ≤ f := by
  have s1 : s ^ 2 ≤ 1 := by linarith [sq_nonneg c]
  have hf : 0 ≤ f * (2 - f) := mul_nonneg f0 (by linarith)
  have up : w ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    linarith [mul_nonneg hf (sq_nonneg s)]
  have low : 1 - f ≤ w := by
    apply le_of_sq_le_sq _ hw.le
    nlinarith [mul_le_mul_of_nonneg_left s1 hf]
  have g0 : 0 < 1 - f := by linarith
  have half : |s * c| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s - c), sq_nonneg (s + c)]
  have r1 : 1 ≤ 1 / w := by rw [le_div_iff₀ hw]; linarith
  have r2 : 1 / w ≤ 1 / (1 - f) := one_div_le_one_div_of_le g0 low
  have r3 : 1 / (1 - f) ≤ 1 + 51 / 50 * f := by rw [div_le_iff₀ g0]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / w := ⟨_, rfl⟩
  have d1 : f * (2 - f) / w = f * (2 - f) * r := by rw [hr]; ring
  have d2 : (1 - f) / w = (1 - f) * r := by rw [hr]; ring
  have d3 : (1 - f) / w ^ 3 = (1 - f) * r ^ 3 := by rw [hr]; field_simp
  rw [← hr] at r1 r2
  have gr : (1 - f) * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left r2 g0.le
    rwa [mul_one_div_cancel g0.ne'] at this
  have gr' : 1 - f ≤ (1 - f) * r := by nlinarith
  rw [d1, d2, d3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul]
    have : |f * (2 - f) * r - 2 * f| ≤ 2 * f ^ 2 := by
      rw [abs_le]
      constructor
      · nlinarith
      · have : f * (2 - f) * r ≤ f * (2 - f) * (1 / (1 - f)) := mul_le_mul_of_nonneg_left r2 hf
        have e : f * (2 - f) * (1 / (1 - f)) = 2 * f + f ^ 2 * (1 / (1 - f)) := by field_simp; ring
        have : f ^ 2 * (1 / (1 - f)) ≤ f ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg f)
        linarith
    calc _ ≤ 1 / 2 * (2 * f ^ 2) := mul_le_mul half this (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [abs_mul]
    have rr : r ^ 2 ≤ 1 + 4 * f := by nlinarith [r2.trans r3]
    have : |(1 - f) * r ^ 3 + (1 - f) * r - 2| ≤ 4 * f := by
      have e : (1 - f) * r ^ 3 + (1 - f) * r = (1 - f) * r * (r ^ 2 + 1) := by ring
      rw [e, abs_le]
      have r21 : 1 ≤ r ^ 2 := by nlinarith
      constructor
      · nlinarith [mul_le_mul gr' (by linarith : (2 : ℝ) ≤ r ^ 2 + 1) (by norm_num) (by linarith)]
      · nlinarith [mul_le_mul_of_nonneg_right gr (by linarith : 0 ≤ r ^ 2 + 1)]
    calc _ ≤ 1 / 2 * (4 * f) := mul_le_mul half this (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · have e : (w - (1 - f * s ^ 2)) * (w + (1 - f * s ^ 2)) = f ^ 2 * (s ^ 2 * c ^ 2) := by
      linear_combination w2 - f ^ 2 * s ^ 2 * one
    have p : 1 ≤ w + (1 - f * s ^ 2) := by nlinarith
    have q : 0 ≤ f ^ 2 * (s ^ 2 * c ^ 2) := by positivity
    have q' : f ^ 2 * (s ^ 2 * c ^ 2) ≤ f ^ 2 := by
      have : s ^ 2 * c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg c]
      nlinarith [sq_nonneg f]
    have n : 0 ≤ w - (1 - f * s ^ 2) := by
      by_contra hn
      linarith [mul_neg_of_neg_of_pos (not_le.mp hn) (by linarith : 0 < w + (1 - f * s ^ 2))]
    have m : w - (1 - f * s ^ 2) ≤ (w - (1 - f * s ^ 2)) * (w + (1 - f * s ^ 2)) := le_mul_of_one_le_right n p
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    have : |(1 - f) * r - 1| ≤ f := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ f * 1 := mul_le_mul this s1 (sq_nonneg s) f0
      _ = f := mul_one f

theorem x3_n_north {a w f : ℝ} (ha : a ≠ 0) (hw : w ≠ 0) (hg : 1 - f ≠ 0) (T s c da df : ℝ) :
    T + a / w * (f * (2 - f)) * s * c * da / a + s * c * (a * (1 - f * (2 - f)) / w ^ 3 / (1 - f) + a / w * (1 - f)) * df -
      (T + (a * df + f * da) * (2 * s * c)) =
      s * c * (f * (2 - f) / w - 2 * f) * da + s * c * ((1 - f) / w ^ 3 + (1 - f) / w - 2) * (a * df) := by
  have e : a * (1 - f * (2 - f)) / w ^ 3 / (1 - f) = a * (1 - f) / w ^ 3 := by
    rw [show 1 - f * (2 - f) = (1 - f) * (1 - f) by ring]; field_simp
  have e' : a / w * (f * (2 - f)) * s * c * da / a = f * (2 - f) / w * s * c * da := by field_simp
  rw [e, e']
  ring

theorem x3_n_up {a w f : ℝ} (ha : a ≠ 0) (T s da df : ℝ) :
    T - a / (a / w) * da + a / w * (1 - f) * s * s * df - (T - da + (a * df + f * da) * s ^ 2) =
      (1 - w - f * s ^ 2) * da + ((1 - f) / w - 1) * s ^ 2 * (a * df) := by
  rw [div_div_cancel₀ ha]
  ring

/-- `molodensky +abridged` against the standard form, for the same numbers, on any ellipsoid of flattening `f ≤ 1/100`, any
place and height where both answer: the displacement to the east is the same; the displacement to the north, in metres,
differs by at most `f² |da| + 2 f a |df|`, and the height by at most `f² |da| + f a |df|`. The abridged displacements are
counted on the ellipsoid, the standard ones at the height of the point. From WGS 84 to ED50 (`da = 251`,
`a df = 90`): `0.61` metre and `0.31` metre at most. -/
theorem x3_molodensky_cost_of_abridged (o o' : Molodensky ℝ) (hf : o.form = .Standard)
    (same : o' = { o with form := .Abridged }) (ha : 0 < o.frame.earth.a) (f0 : 0 ≤ o.frame.earth.f)
    (f1 : o.frame.earth.f ≤ 1 / 100) (he : o.frame.earth.es = o.frame.earth.f * (2 - o.frame.earth.f))
    (lam phi h dlam dphi dh dlam' dphi' dh' : ℝ) (ok : o.deltas lam phi h = .ok (dlam, dphi, dh))
    (ok' : o'.deltas lam phi h = .ok (dlam', dphi', dh')) :
    let a := o.frame.earth.a
    let f := o.frame.earth.f
    let w := √(1 - o.frame.earth.es * sin phi ^ 2)
    let nu := a / w
    let rho := a * (1 - o.frame.earth.es) / w ^ 3
    (nu + h) * cos phi * dlam = nu * cos phi * dlam' ∧
      |(rho + h) * dphi - rho * dphi'| ≤ f ^ 2 * |o.da| + 2 * f * (a * |o.df|) ∧
      |dh - dh'| ≤ f ^ 2 * |o.da| + f * (a * |o.df|) := by
  intro a f w nu rho
  subst same
  have es1 : o.frame.earth.es < 1 := by rw [he]; nlinarith
  have es0 : 0 ≤ o.frame.earth.es := by rw [he]; exact mul_nonneg f0 (by linarith)
  have hw0 : 0 < 1 - o.frame.earth.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  have hw : 0 < w := sqrt_pos.mpr hw0
  have w2 : w ^ 2 = 1 - f * (2 - f) * sin phi ^ 2 := by rw [← he]; exact sq_sqrt hw0.le
  obtain ⟨n1, e1, u1⟩ := x3_n_standard o hf es1 lam phi h dlam dphi dh ok
  obtain ⟨n2, e2, u2⟩ := x3_n_abridged { o with form := .Abridged } rfl es1 es0 ha lam phi h dlam' dphi' dh' ok'
  obtain ⟨g1, g2, g3, g4⟩ := x3_n_gaps f0 f1 hw w2 (sin_sq_add_cos_sq phi)
  have gne : 1 - f ≠ 0 := by have : f ≤ 1 / 100 := f1; linarith
  have two : ∀ {x y p q u v : ℝ}, |p| ≤ u → |q| ≤ v → |p * x + q * y| ≤ u * |x| + v * |y| := by
    intro x y p q u v hp hq
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
  have aa : |a * o.df| = a * |o.df| := by rw [abs_mul, abs_of_pos ha]
  refine ⟨e1.trans e2.symm, ?_, ?_⟩
  · have d : (rho + h) * dphi - rho * dphi' = sin phi * cos phi * (f * (2 - f) / w - 2 * f) * o.da +
        sin phi * cos phi * ((1 - f) / w ^ 3 + (1 - f) / w - 2) * (a * o.df) := by
      refine (congrArg₂ (· - ·) n1 n2).trans ?_
      rw [← x3_n_north ha.ne' hw.ne' gne, ← he]
    rw [d, ← aa]
    exact two g1 g2
  · have d : dh - dh' = (1 - w - f * sin phi ^ 2) * o.da + ((1 - f) / w - 1) * sin phi ^ 2 * (a * o.df) := by
      exact (congrArg₂ (· - ·) u1 u2).trans (x3_n_up ha.ne' _ _ _ _)
    rw [d, ← aa]
    exact two g3 g4

end

end ProjModel.X3Molodensky
