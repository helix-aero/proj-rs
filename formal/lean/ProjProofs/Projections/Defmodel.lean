import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.deformation.s00

/-! # `defmodel` and `deformation`: time functions, local frames, envelopes -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.defmodel

open LotC

/-! ## East, north, up -/

/-- East, north and up are turned to the geocentric axes with no change of length: for every latitude and longitude the
displacement has the norm of the grid values. -/
theorem _root_.ProjModel.Gen.projections.models.deformation.enu_to_geocentric_norm (lam phi e n u : ℝ) :
    let d := deformation.enu_to_geocentric lam phi e n u
    d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = e ^ 2 + n ^ 2 + u ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq lam
  have h2 := Real.sin_sq_add_cos_sq phi
  simp only [deformation.enu_to_geocentric, num_sin, num_cos, num_add, num_sub, num_mul, num_neg]
  grind

/-- The displacement up is along the normal, and the two others in the tangent plane. -/
theorem _root_.ProjModel.Gen.projections.models.deformation.enu_to_geocentric_up (lam phi e n u : ℝ) :
    let d := deformation.enu_to_geocentric lam phi e n u
    d.1 * (Real.cos phi * Real.cos lam) + d.2.1 * (Real.cos phi * Real.sin lam) + d.2.2 * Real.sin phi = u := by
  have h1 := Real.sin_sq_add_cos_sq lam
  have h2 := Real.sin_sq_add_cos_sq phi
  simp only [deformation.enu_to_geocentric, num_sin, num_cos, num_add, num_sub, num_mul, num_neg]
  grind

/-- `defmodel` and `deformation` turn a horizontal displacement in the same way. -/
theorem enu_eq_deformation (lam phi e n : ℝ) :
    enu (Real.sin lam) (Real.cos lam) (Real.sin phi) (Real.cos phi) e n = deformation.enu_to_geocentric lam phi e n 0 := by
  simp only [enu, deformation.enu_to_geocentric, num_sin, num_cos, num_add, num_sub, num_mul, num_neg, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- A displacement in metres to the east and to the north, over the radii of curvature: the prime vertical `a/w` on the parallel,
and the meridian `a(1 - e²)/w³`, with `w² = 1 - e² sin² φ`. -/
theorem east_north_to_lonlat_eq (phi de dn a b es : ℝ) (ha : 0 < a) (h0 : 0 ≤ es) (h1 : es < 1) (hb : b ^ 2 = a ^ 2 * (1 - es)) (hc : Real.cos phi ≠ 0) :
    let w := √(1 - es * Real.sin phi ^ 2)
    east_north_to_lonlat (Real.cos phi) de dn a b es = (de / (a / w * Real.cos phi), dn / (a * (1 - es) / w ^ 3)) := by
  intro w
  have s := Real.sin_sq_add_cos_sq phi
  have e1 : (1 : ℝ) - es * (1 - Real.cos phi * Real.cos phi) = 1 - es * Real.sin phi ^ 2 := by linear_combination es * s
  have p : 0 < 1 - es * Real.sin phi ^ 2 := by nlinarith [Real.sin_sq_le_one phi, sq_nonneg (Real.sin phi)]
  have w0 : 0 < w := Real.sqrt_pos.mpr p
  have w2 : w ^ 2 = 1 - es * Real.sin phi ^ 2 := Real.sq_sqrt p.le
  have e2 : (1 : ℝ) - es ≠ 0 := by linarith
  simp only [east_north_to_lonlat, num_sub, num_mul, num_div, num_sqrt, one_lit, e1, Prod.mk.injEq]
  rw [show b * b = a ^ 2 * (1 - es) by rw [← hb]; ring, ← w2, Real.sqrt_sq w0.le]
  constructor <;> field_simp

/-! ## Time functions -/

/-- `Piecewise` is the straight line between two epochs, in every interval of the table. -/
theorem piecewise_between (before after : Bound) (model : Array (EpochScaleFactor ℝ)) (i : ℤ) (t : ℝ) (h0 : 0 ≤ i) (h1 : i + 1 < model.size)
    (up : ∀ j k : ℤ, 0 ≤ j → j ≤ k → k < model.size → (Rs.idx model j).epoch.decimal_year ≤ (Rs.idx model k).epoch.decimal_year)
    (t0 : (Rs.idx model i).epoch.decimal_year ≤ t) (t1 : t < (Rs.idx model (i + 1)).epoch.decimal_year) :
    piecewise before after model t = ((Rs.idx model i).scale_factor * ((Rs.idx model (i + 1)).epoch.decimal_year - t) +
      (Rs.idx model (i + 1)).scale_factor * (t - (Rs.idx model i).epoch.decimal_year)) /
        ((Rs.idx model (i + 1)).epoch.decimal_year - (Rs.idx model i).epoch.decimal_year) := by
  have ne : ¬ model.isEmpty = true := by simp; rintro rfl; simp at h1; omega
  have first : ¬ t < (Rs.idx model 0).epoch.decimal_year := by linarith [up 0 i (le_refl _) h0 (by omega)]
  unfold piecewise
  simp only [ne, first, if_false, id_bind, num_lt, num_mul, num_sub, num_div, num_add, num_eq, zero_lit, Bool.false_eq_true]
  obtain ⟨v, hv⟩ : ∃ v, v = ((Rs.idx model i).scale_factor * ((Rs.idx model (i + 1)).epoch.decimal_year - t) +
      (Rs.idx model (i + 1)).scale_factor * (t - (Rs.idx model i).epoch.decimal_year)) /
        ((Rs.idx model (i + 1)).epoch.decimal_year - (Rs.idx model i).epoch.decimal_year) := ⟨_, rfl⟩
  rw [← hv]
  generalize hs : Id.run (forIn (Rs.rangeI 1 (Int.ofNat model.size)) _ _) = s
  have key : s = (some v, ()) := by
    rw [← hs]
    refine range_inv 1 _ (by simp only [Int.ofNat_eq_natCast]; omega) _ _ (fun k s => s = (none, ()) ∧ k ≤ i + 1) (fun s => s = (some v, ()))
      ⟨rfl, by omega⟩ ?_ ?_
    · rintro s ⟨-, h⟩; simp only [Int.ofNat_eq_natCast] at h; omega
    · rintro k s k0 k1 ⟨rfl, h⟩
      simp only [Int.ofNat_eq_natCast] at k1
      by_cases c : k = i + 1
      · subst c
        left
        refine ⟨_, by rw [if_pos t1]; rfl, ?_⟩
        rw [hv, add_sub_cancel_right]
      · right
        refine ⟨_, by rw [if_neg (by linarith [up k i (by omega) (by omega) (by omega)])]; rfl, rfl, by omega⟩
  rw [key]; rfl

/-- After the last epoch, and at the last epoch itself, `after_last` decides: with `zero` the last scale factor is never given. -/
theorem piecewise_after (before after : Bound) (model : Array (EpochScaleFactor ℝ)) (t : ℝ) (hn : 0 < model.size)
    (up : ∀ j : ℤ, 0 ≤ j → j < model.size → (Rs.idx model j).epoch.decimal_year ≤ t) :
    piecewise before .Zero model t = 0 ∧ piecewise before .Constant model t = (Rs.idx model ((model.size : ℤ) - 1)).scale_factor := by
  have ne : ¬ model.isEmpty = true := by simp; rintro rfl; simp at hn
  have first : ¬ t < (Rs.idx model 0).epoch.decimal_year := not_lt.mpr (up 0 (le_refl _) (by omega))
  constructor <;>
  · unfold piecewise
    simp only [ne, first, if_false, id_bind, num_lt, num_mul, num_sub, num_div, num_add, num_eq, zero_lit, Bool.false_eq_true]
    generalize hs : Id.run (forIn (Rs.rangeI 1 (Int.ofNat model.size)) _ _) = s
    have key : s = (none, ()) := by
      rw [← hs]
      refine range_inv 1 _ (by simp only [Int.ofNat_eq_natCast]; omega) _ _ (fun k s => s = (none, ())) (fun s => s = (none, ())) rfl (fun _ h => h) ?_
      rintro k s k0 k1 rfl
      simp only [Int.ofNat_eq_natCast] at k1
      exact Or.inr ⟨_, by rw [if_neg (not_lt.mpr (up k (by omega) k1))]; rfl, rfl⟩
    rw [key]; rfl

/-- `Exponential` goes from its initial value, at the reference epoch, to its final value, without going past it. -/
theorem exponential_between (r e : Epoch ℝ) (k b i f t : ℝ) (hk : 0 < k) (ht : r.decimal_year ≤ t) (he : r.decimal_year ≤ e.decimal_year)
    (hf : i ≤ f) (o : Option (Epoch ℝ)) (ho : o = none ∨ o = some e) :
    TimeFunction.evaluate_at (.Exponential r o k b i f) r.decimal_year = i ∧
      i ≤ TimeFunction.evaluate_at (.Exponential r o k b i f) t ∧ TimeFunction.evaluate_at (.Exponential r o k b i f) t < f + (if i = f then 1 else 0) := by
  have gen (s : ℝ) (hs : r.decimal_year ≤ s) : 0 ≤ 1 - Real.exp (-(s - r.decimal_year) / k) ∧ 1 - Real.exp (-(s - r.decimal_year) / k) < 1 := by
    have := Real.exp_pos (-(s - r.decimal_year) / k)
    have : Real.exp (-(s - r.decimal_year) / k) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le)
    constructor <;> linarith
  have bound (s : ℝ) (hs : r.decimal_year ≤ s) : i ≤ i + (f - i) * (1 - Real.exp (-(s - r.decimal_year) / k)) ∧
      i + (f - i) * (1 - Real.exp (-(s - r.decimal_year) / k)) < f + (if i = f then 1 else 0) := by
    obtain ⟨g0, g1⟩ := gen s hs
    refine ⟨by have := mul_nonneg (by linarith : 0 ≤ f - i) g0; linarith, ?_⟩
    split_ifs with c
    · rw [c]; simp
    · have : 0 < f - i := by have := lt_of_le_of_ne hf c; linarith
      nlinarith
  rcases ho with rfl | rfl
  · simp only [TimeFunction.evaluate_at, id_run, id_pure, num_lt, num_add, num_sub, num_mul, num_neg, num_div, num_exp, num_min, one_lit, lt_irrefl, if_false,
      not_lt.mpr ht]
    exact ⟨by simp, bound t ht⟩
  · simp only [TimeFunction.evaluate_at, id_run, id_pure, num_lt, num_add, num_sub, num_mul, num_neg, num_div, num_exp, num_min, one_lit, lt_irrefl, if_false,
      not_lt.mpr ht]
    exact ⟨by simp [min_eq_left he], bound _ (le_min ht he)⟩

/-! ## The envelope -/

/-- What `bbox_check` lets in is in the envelope, up to `eps`, and moved by less than `margin`; the forward pass moves nothing. -/
theorem bbox_check_spec (x y eps margin : ℝ) (pass : Pass) (b : Bounds ℝ) (h0 : 0 ≤ eps) (hm : 0 < margin)
    (hx : b.minx ≤ b.maxx) (hy : b.miny ≤ b.maxy) (h : (bbox_check x y pass b eps margin).1 = true) :
    let q := (bbox_check x y pass b eps margin).2
    b.minx - eps ≤ q.1 ∧ q.1 ≤ b.maxx + eps ∧ b.miny - eps ≤ q.2 ∧ q.2 ≤ b.maxy + eps ∧ |q.1 - x| < margin ∧ |q.2 - y| < margin ∧
      (pass = .Forward → q = (x, y)) := by
  intro q
  have hq : q = (bbox_check x y pass b eps margin).2 := rfl
  clear_value q
  revert h hq
  unfold bbox_check
  simp only [id_run, id_pure, num_ge, num_le, num_gt, num_lt, num_sub, num_add]
  split_ifs <;> simp only [Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, IsEmpty.forall_iff, forall_true_left] <;>
    (rintro rfl; simp only [sub_self, abs_zero, abs_lt]; simp_all) <;> (try constructor) <;> (try constructor) <;> (try constructor) <;>
    (try constructor) <;> (try constructor) <;> (try constructor) <;> linarith

end ProjModel.Gen.projections.models.defmodel
