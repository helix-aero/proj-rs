import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.simple.s01
import ProjModel.Gen.projections.misc.s01

/-! # Pseudocylindrical maps whose forward iterates: their inverse draws the globe without changing an area

`Back g D c`: there is a region `R` of the plane, the map, that the inverse `g` takes one to one onto `D` (longitude,
latitude), and the part of the globe under any piece of `R` has `c` times the area of the piece. -/

namespace ProjModel.X1Back

open Real MeasureTheory Set ProjModel.LotA

/-- The area on the unit sphere of a region given in longitude and latitude. -/
noncomputable def sphereArea (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (cos p.2)

/-- The inverse `g` takes a region `R` of the plane one to one onto `D`, and every piece of it to `c` times its area. -/
def Back {ε : Type} (g : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∃ (R : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ × ℝ), (∀ q ∈ R, g q.1 q.2 = .ok (G q)) ∧ BijOn G R D ∧
    ∀ T ⊆ R, MeasurableSet T → sphereArea (G '' T) = ENNReal.ofReal c * volume T

/-- The part of the globe, without its poles and its date line, between the latitudes of sine `lo` and `hi`. -/
def strip (lo hi : ℝ) : Set (ℝ × ℝ) := {p | |p.1| < π ∧ |p.2| < π / 2 ∧ lo < sin p.2 ∧ sin p.2 < hi}

/-- The globe without its poles and its date line, up to the latitudes whose sine is `s`. -/
def globe (s : ℝ) : Set (ℝ × ℝ) := strip (-s) s

theorem x1_det (a b c d : ℝ) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = a * d - b * c := by
  rw [← Matrix.toLin_finTwoProd_toContinuousLinearMap, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

theorem x1_fderiv {g h : ℝ → ℝ} {g' h' : ℝ} {p : ℝ × ℝ} (hg : HasDerivAt g g' p.2) (hh : HasDerivAt h h' p.2) :
    HasFDerivAt (fun p : ℝ × ℝ => (p.1 * g p.2, h p.2))
      ((g p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + (p.1 * g') • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + h' • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have a := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have b := hh.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  refine (a.prodMk b).congr_fderiv ?_
  ext <;> simp

/-- The width `w` of a parallel (map unit per radian) and the sine `s` of its latitude, functions of the ordinate `y`:
areas are kept when `s' = c w`. -/
theorem x1_back_strip {ε : Type} {g : ℝ → ℝ → Except ε (ℝ × ℝ)} (w s w' s' : ℝ → ℝ) (a b lo hi c : ℝ) (hb : a < b)
    (hc : 0 < c) (h0 : -1 ≤ lo) (h1 : hi ≤ 1)
    (ok : ∀ x y, a < y → y < b → lo < s y → s y < hi → |x / w y| < π → g x y = .ok (x / w y, arcsin (s y)))
    (hw : ∀ y, a < y → y < b → HasDerivAt w (w' y) y) (hs : ∀ y, a < y → y < b → HasDerivAt s (s' y) y)
    (w0 : ∀ y, a < y → y < b → 0 < w y) (e : ∀ y, a < y → y < b → s' y = c * w y)
    (cs : ContinuousOn s (Icc a b)) (top : hi ≤ s b) (bot : s a ≤ lo) : Back g (strip lo hi) c := by
  have mono : StrictMonoOn s (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cs fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hs y hy.1 hy.2).deriv, e y hy.1 hy.2]
    exact mul_pos hc (w0 y hy.1 hy.2)
  have inv : ∀ y, a < y → y < b → HasDerivAt (fun y => (w y)⁻¹) (-(w' y) / w y ^ 2) y := fun y h h' =>
    (hw y h h').inv (w0 y h h').ne'
  set R : Set (ℝ × ℝ) := {p | (a < p.2 ∧ p.2 < b) ∧ (lo < s p.2 ∧ s p.2 < hi) ∧ |p.1 / w p.2| < π} with hR
  have sine : ∀ p ∈ R, -1 < s p.2 ∧ s p.2 < 1 := fun p hp => ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
  have inj : InjOn (fun p : ℝ × ℝ => (p.1 * (w p.2)⁻¹, arcsin (s p.2))) R := by
    rintro ⟨x, y⟩ h ⟨u, v⟩ k h'
    simp only [Prod.mk.injEq] at h'
    have h4 := sine _ h
    have k4 := sine _ k
    have hy : y = v := mono.injOn ⟨h.1.1.le, h.1.2.le⟩ ⟨k.1.1.le, k.1.2.le⟩
      (injOn_arcsin ⟨h4.1.le, h4.2.le⟩ ⟨k4.1.le, k4.2.le⟩ h'.2)
    subst hy
    exact Prod.ext (mul_right_cancel₀ (inv_ne_zero (w0 _ h.1.1 h.1.2).ne') h'.1) rfl
  refine ⟨R, fun p => (p.1 * (w p.2)⁻¹, arcsin (s p.2)), ?_, ⟨?_, inj, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    rw [ok x y h1.1 h1.2 h2.1 h2.2 h3, div_eq_mul_inv]
  · rintro ⟨x, y⟩ h
    have h4 := sine _ h
    refine ⟨by have := h.2.2; rwa [div_eq_mul_inv] at this, ?_, ?_⟩
    · exact abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr h4.1, arcsin_lt_pi_div_two.mpr h4.2⟩
    · beta_reduce; rw [sin_arcsin h4.1.le h4.2.le]; exact h.2.1
  · rintro ⟨l, p⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    obtain ⟨y, hy, hys⟩ := intermediate_value_Icc hb.le cs
      (show sin p ∈ Icc (s a) (s b) from ⟨by linarith, by linarith⟩)
    have ya : a < y := lt_of_le_of_ne hy.1 fun h => by rw [← h] at hys; linarith
    have yb : y < b := lt_of_le_of_ne hy.2 fun h => by rw [h] at hys; linarith
    have := w0 y ya yb
    refine ⟨(l * w y, y), ⟨⟨ya, yb⟩, by simpa only [hys] using ⟨h3, h4⟩, ?_⟩, Prod.ext ?_ ?_⟩
    · simpa only [mul_div_cancel_right₀ _ this.ne'] using h1
    · simp only [mul_inv_cancel_right₀ this.ne']
    · simp only [hys]; exact arcsin_sin (by linarith [(abs_lt.mp h2).1]) (by linarith [(abs_lt.mp h2).2])
  · intro T hT mT
    have hsin : ∀ p ∈ T, 0 < 1 - s p.2 ^ 2 := fun p hp => by
      have h4 := sine p (hT hp)
      nlinarith
    have hd : ∀ p ∈ T, HasDerivAt (fun y => arcsin (s y)) (1 / √(1 - s p.2 ^ 2) * s' p.2) p.2 := fun p hp => by
      have h4 := sine p (hT hp)
      exact HasDerivAt.comp (h₂ := arcsin) p.2 (hasDerivAt_arcsin h4.1.ne' h4.2.ne) (hs _ (hT hp).1.1 (hT hp).1.2)
    rw [sphereArea, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mT
      (fun p hp => (x1_fderiv (inv _ (hT hp).1.1 (hT hp).1.2) (hd p hp)).hasFDerivWithinAt) (inj.mono hT), ← setLIntegral_const]
    refine setLIntegral_congr_fun mT fun p hp => ?_
    have h1 := w0 _ (hT hp).1.1 (hT hp).1.2
    have h2 := sqrt_pos.mpr (hsin p hp)
    simp only [x1_det, cos_arcsin, e _ (hT hp).1.1 (hT hp).1.2, mul_zero, sub_zero]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
    congr 1
    field_simp

theorem x1_back {ε : Type} {g : ℝ → ℝ → Except ε (ℝ × ℝ)} (w s w' s' : ℝ → ℝ) (b σ c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hσ : σ ≤ 1)
    (ok : ∀ x y, |y| < b → |s y| < σ → |x / w y| < π → g x y = .ok (x / w y, arcsin (s y)))
    (hw : ∀ y, |y| < b → HasDerivAt w (w' y) y) (hs : ∀ y, |y| < b → HasDerivAt s (s' y) y)
    (w0 : ∀ y, |y| < b → 0 < w y) (e : ∀ y, |y| < b → s' y = c * w y)
    (cs : ContinuousOn s (Icc (-b) b)) (top : σ ≤ s b) (bot : s (-b) ≤ -σ) : Back g (globe σ) c :=
  x1_back_strip w s w' s' (-b) b (-σ) σ c (by linarith) hc (by linarith) hσ
    (fun x y h1 h2 h3 h4 h5 => ok x y (abs_lt.mpr ⟨h1, h2⟩) (abs_lt.mpr ⟨h3, h4⟩) h5)
    (fun y h1 h2 => hw y (abs_lt.mpr ⟨h1, h2⟩)) (fun y h1 h2 => hs y (abs_lt.mpr ⟨h1, h2⟩))
    (fun y h1 h2 => w0 y (abs_lt.mpr ⟨h1, h2⟩)) (fun y h1 h2 => e y (abs_lt.mpr ⟨h1, h2⟩)) cs top bot

theorem x1_cos {p : ℝ} (hp : |p| < π / 2) : 0 < cos p := cos_pos_of_mem_Ioo (abs_lt.mp hp)

theorem x1_asin_cos {v : ℝ} (h : |v| < 1) : 0 < cos (arcsin v) := by
  have h := abs_lt.mp h
  exact cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arcsin.mpr h.1, arcsin_lt_pi_div_two.mpr h.2⟩

theorem x1_dasin {k y : ℝ} (h : |y * k| < 1) :
    HasDerivAt (fun y => arcsin (y * k)) (k / cos (arcsin (y * k))) y := by
  have ha := abs_lt.mp h
  have d := HasDerivAt.comp (h₂ := arcsin) y (hasDerivAt_arcsin ha.1.ne' ha.2.ne) ((hasDerivAt_id y).mul_const k)
  refine HasDerivAt.congr_deriv (f := fun y => arcsin (y * k)) d ?_
  rw [cos_arcsin]; simp only [id]; ring

theorem x1_half {l : ℝ} (h : |l| < π) : Gen.projmath.half_turn l = .ok l := by
  unfold Gen.projmath.half_turn
  simp only [num_abs, num_pi]
  rw [ite_eq_left (show |l| ≤ π + 1.0e-9 by norm_num; linarith), clampF_eq h.le]

end ProjModel.X1Back

namespace ProjModel.Gen.projections.sphere2

open Real Set ProjModel.LotA ProjModel.X1Back

theorem x1b_asin_or {v : ℝ} (h : |v| ≤ 1) : asin_or v = .ok (arcsin v) := by
  unfold asin_or; rw [aasin_of_le_one h]; rfl

theorem x1_add_sin {t : ℝ} (h : t ≤ π) : t + sin t ≤ π := by
  have := sin_le (sub_nonneg.mpr h)
  rw [sin_pi_sub] at this; linarith

/-- **Mollweide's equation.** For every `0 < c_p ≤ π` and positive `c_x`, `c_y` the inverse takes a region of the plane one to
one onto the globe without its poles and its date line, with the area scale `4 / (c_x c_y c_p)`. -/
theorem x1_moll (o : Moll ℝ) (hx : 0 < o.c_x) (hy : 0 < o.c_y) (hp : 0 < o.c_p) (hp' : o.c_p ≤ π) :
    Back (Moll.inverse o) (globe 1) (4 / (o.c_x * o.c_y * o.c_p)) := by
  have small : ∀ y, |y| < o.c_y → |y * (1 / o.c_y)| < 1 := fun y h => by
    rwa [mul_one_div, abs_div, abs_of_pos hy, div_lt_one hy]
  have d := fun y h => x1_dasin (small y h)
  refine x1_back (fun y => o.c_x * cos (arcsin (y * (1 / o.c_y))))
    (fun y => (arcsin (y * (1 / o.c_y)) + arcsin (y * (1 / o.c_y)) + sin (arcsin (y * (1 / o.c_y)) + arcsin (y * (1 / o.c_y)))) / o.c_p)
    _ _ o.c_y 1 _ hy (by positivity) le_rfl (fun x y h1 h2 h3 => ?_) (fun y h => (d y h).cos.const_mul _)
    (fun y h => (((d y h).add (d y h)).add ((d y h).add (d y h)).sin).div_const _)
    (fun y h => mul_pos hx (x1_asin_cos (small y h))) (fun y h => ?_) ?_ ?_ ?_
  · unfold Moll.inverse
    simp only [num_cos, num_sin, div_eq_mul_one_div y]
    rw [x1b_asin_or (small y h1).le]
    simp only [ok_bind]
    rw [x1_half h3]
    simp only [mapError_ok, ok_bind]
    rw [x1b_asin_or h2.le]; rfl
  · have := x1_asin_cos (small y h)
    simp only [Pi.add_apply]
    rw [cos_add, ← sq, ← sq, sin_sq]
    generalize cos (arcsin (y * (1 / o.c_y))) = c at *
    field_simp; ring
  · fun_prop
  · rw [mul_one_div_cancel hy.ne', arcsin_one, add_halves, sin_pi, add_zero, le_div_iff₀ hp]; linarith
  · rw [neg_mul, mul_one_div_cancel hy.ne', arcsin_neg, arcsin_one, show -(π / 2) + -(π / 2) = -π by ring, sin_neg, sin_pi,
      neg_zero, add_zero, neg_div, neg_le_neg_iff, le_div_iff₀ hp]; linarith

/-- **`moll`, `wag4`, `wag5` by name**: as built, the map is a region of the plane that the inverse takes one to one onto the
whole globe (poles and date line apart). A piece of `moll` or `wag4` has exactly the area of what it shows. The ratio is the
same everywhere on `wag5` too, but it is `0.8855`, the factor that Wagner puts on the latitude and that is not in the code. -/
theorem x1_moll_built (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (hn : name ∈ ["moll", "wag4", "wag5"]) :
    ∃ K : Gen.engine.Kernel ℝ, build name params frame = .ok (some (step frame K)) ∧
      ∃ c, (name ≠ "wag5" → c = 1) ∧ (name = "wag5" → |c - 0.8855| < 1e-4) ∧ Back K.inverse (globe 1) c := by
  have gen : ∀ p : ℝ, 0 < p → p ≤ π / 2 → ∃ K : Gen.engine.Kernel ℝ, moll_from_p frame p = step frame K ∧
      Back K.inverse (globe 1) 1 := by
    intro p h0 h1
    have hp := pi_pos
    have sp : 0 < sin p := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have s2 : 0 ≤ sin (p + p) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have cp : 0 < p + p + sin (p + p) := by linarith
    refine ⟨_, rfl, ?_⟩
    show Back (Moll.inverse (⟨2.0 * √(2.0 * π * sin p / (p + p + sin (p + p))) / π,
      √(2.0 * π * sin p / (p + p + sin (p + p))) / sin p, p + p + sin (p + p)⟩ : Moll ℝ)) (globe 1) 1
    simp only [lit2]
    set r := √(2 * π * sin p / (p + p + sin (p + p))) with hr
    have rp : 0 < r := by rw [hr]; apply sqrt_pos.mpr; positivity
    have rr : r ^ 2 = 2 * π * sin p / (p + p + sin (p + p)) := by rw [hr]; exact sq_sqrt (by positivity)
    have := x1_moll (⟨2 * r / π, r / sin p, p + p + sin (p + p)⟩ : Moll ℝ) (by positivity) (by positivity) cp
      (x1_add_sin (by linarith))
    have e : 4 / (2 * r / π * (r / sin p) * (p + p + sin (p + p))) = 1 := by
      have : 2 * r / π * (r / sin p) * (p + p + sin (p + p)) = 2 * r ^ 2 * (p + p + sin (p + p)) / (π * sin p) := by
        field_simp
      rw [this, rr]
      generalize p + p + sin (p + p) = D at cp ⊢
      field_simp
      norm_num
    simp only [e] at this
    exact this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · obtain ⟨K, h1, h2⟩ := gen (π / 2) (by positivity) le_rfl
    refine ⟨K, ?_, 1, fun _ => rfl, by simp, h2⟩
    rw [← h1, ← fracPi2_real]; rfl
  · obtain ⟨K, h1, h2⟩ := gen (π / 3) (by positivity) (by linarith [pi_pos])
    refine ⟨K, ?_, 1, fun _ => rfl, by simp, h2⟩
    rw [← h1, ← lit3]; rfl
  · refine ⟨_, rfl, 4 / (0.90977 * 1.65014 * 3.00896), fun h => absurd rfl h, fun _ => by norm_num [abs_lt], ?_⟩
    exact x1_moll (⟨0.90977, 1.65014, 3.00896⟩ : Moll ℝ) (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_d2])

/-- The sinusoidal family `m θ + sin θ = n sin φ` with `m > 0`: exact area scale 1. -/
theorem x1_gn_sinu (m n σ : ℝ) (hm : 0 < m) (hn : 0 < n) (hσ : σ ≤ 1) (hs : σ * n ≤ m * (π / 2) + 1) :
    Back (GnSinu.inverse (⟨gn_sphere m n⟩ : GnSinu ℝ)) (globe σ) 1 := by
  have hcy : 0 < √((m + 1) / n) := sqrt_pos.mpr (by positivity)
  have hcy2 : √((m + 1) / n) * √((m + 1) / n) = (m + 1) / n := mul_self_sqrt (by positivity)
  set cy := √((m + 1) / n) with hd
  have hdy : ∀ y : ℝ, HasDerivAt (fun v : ℝ => v / cy) (1 / cy) y := fun y => (hasDerivAt_id y).div_const _
  have small : ∀ y, |y| < cy * (π / 2) → |y / cy| < π / 2 := fun y h => by
    rwa [abs_div, abs_of_pos hcy, div_lt_iff₀ hcy, mul_comm]
  refine x1_back (fun y => cy / (m + 1) * (m + cos (y / cy))) (fun y => (m * (y / cy) + sin (y / cy)) / n) _ _
    (cy * (π / 2)) σ 1 (by positivity) one_pos hσ (fun x y h1 h2 h3 => ?_) (fun y _ => ((hdy y).cos.const_add m).const_mul _)
    (fun y _ => (((hdy y).const_mul m).add (hdy y).sin).div_const n)
    (fun y h => by have := x1_cos (small y h); positivity) (fun y _ => ?_) (by fun_prop) ?_ ?_
  · unfold GnSinu.inverse gn_sphere
    simp only [num_eq, num_sqrt, num_sin, num_cos, lit0, lit1, hm.ne', not_false_eq_true, ite_true, ← hd]
    rw [x1b_asin_or (h2.le.trans hσ)]
    simp only [ok_bind, pure_ok]
  · field_simp
    rw [sq, hcy2]; field_simp
  · rw [mul_div_cancel_left₀ _ hcy.ne', sin_pi_div_two, le_div_iff₀ hn]; exact hs
  · rw [neg_div, mul_div_cancel_left₀ _ hcy.ne', sin_neg, sin_pi_div_two, div_le_iff₀ hn]; linarith

/-- **`eck6` and `mbtfps` by name**: as built, the inverse takes a region of the plane one to one onto the globe
(up to the latitudes whose sine is `1 - 1e-20`) and every piece of the map has exactly the area of what it shows. -/
theorem x1_gn_sinu_built (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (hn : name ∈ ["eck6", "mbtfps"]) :
    ∃ K : Gen.engine.Kernel ℝ, build name params frame = .ok (some (step frame K)) ∧
      Back K.inverse (globe (1 - 1e-20)) 1 := by
  have hp := pi_gt_d20
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · refine ⟨_, rfl, x1_gn_sinu 1.0 2.570796326794896619231321691 _ (by norm_num) (by norm_num) (by norm_num) ?_⟩
    norm_num at hp ⊢; linarith
  · refine ⟨_, rfl, x1_gn_sinu 0.5 1.785398163397448309615660845 _ (by norm_num) (by norm_num) (by norm_num) ?_⟩
    norm_num at hp ⊢; linarith

/-- **`goode` by name**, the map of Goode with its two seams at 40 degrees 44 minutes: between the seams, and in each polar cap,
the inverse takes a region of the plane one to one onto the zone of the globe, and every piece of the map has exactly the
area of what it shows. The caps start where `sin φ` is `q`, the value that Mollweide's equation gives at the seam. -/
theorem x1_goode (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) :
    ∃ K : Gen.engine.Kernel ℝ, build "goode" params frame = .ok (some (step frame K)) ∧
      Back K.inverse (globe (sin 0.71093078197902358062)) 1 ∧
      ∃ q, Back K.inverse (strip q 1) 1 ∧ Back K.inverse (strip (-1) (-q)) 1 ∧
        q = (2 * arcsin (0.76373078197902358062 / √2) + sin (2 * arcsin (0.76373078197902358062 / √2))) / π := by
  have hπ := pi_pos
  have hπ3 := pi_gt_three
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rr : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have r1 : 1.4 < √(2 : ℝ) := by rw [lt_sqrt (by norm_num)]; norm_num
  set K : Goode ℝ := ⟨⟨gn_sphere 0.0 1.0⟩, ⟨2.0 * √(2.0 * π * 1.0 / (π + sin π)) / π, √(2.0 * π * 1.0 / (π + sin π)) / 1.0, π + sin π⟩⟩ with hK
  have eK : K = ⟨⟨gn_sphere 0 1⟩, ⟨2 * √2 / π, √2, π⟩⟩ := by
    rw [hK, sin_pi, add_zero, lit0, lit1, lit2, mul_one, div_one, mul_div_cancel_right₀ _ hπ.ne']
  have low : ∀ x y, |y| ≤ 0.71093078197902358062 → Goode.inverse K x y = .ok (x / cos y, y) := by
    intro x y h
    unfold Goode.inverse GOODE_LIM
    simp only [num_abs]
    rw [ite_eq_left h, eK]
    unfold GnSinu.inverse gn_sphere
    simp only [num_eq, num_sqrt, num_cos, lit0, lit1, not_true_eq_false, ite_false, zero_add, div_one, sqrt_one, one_mul, pure_ok]
  have dsh : ∀ d y : ℝ, |(y + d) * (1 / √2)| < 1 → HasDerivAt (fun y => arcsin ((y + d) * (1 / √2)))
      (1 / √2 / cos (arcsin ((y + d) * (1 / √2)))) y := fun d y h => by
    refine HasDerivAt.congr_deriv (f := fun y => arcsin ((y + d) * (1 / √2)))
      (HasDerivAt.comp (h₂ := fun y => arcsin (y * (1 / √2))) y (x1_dasin h) ((hasDerivAt_id y).add_const d)) (mul_one _)
  have cap : ∀ d a b lo hi : ℝ, a < b → -1 ≤ lo → hi ≤ 1 → (∀ y, a < y → y < b → |y + d| < √2) →
      (∀ x y, a < y → y < b → Goode.inverse K x y = Moll.inverse (⟨2 * √2 / π, √2, π⟩ : Moll ℝ) x (y + d)) →
      hi ≤ (2 * arcsin ((b + d) * (1 / √2)) + sin (2 * arcsin ((b + d) * (1 / √2)))) / π →
      (2 * arcsin ((a + d) * (1 / √2)) + sin (2 * arcsin ((a + d) * (1 / √2)))) / π ≤ lo →
      Back (Goode.inverse K) (strip lo hi) 1 := by
    intro d a b lo hi hab hlo hhi hr hG top bot
    have small : ∀ y, a < y → y < b → |(y + d) * (1 / √2)| < 1 := fun y h h' => by
      rw [mul_one_div, abs_div, abs_of_pos r2, div_lt_one r2]; exact hr y h h'
    refine x1_back_strip (fun y => 2 * √2 / π * cos (arcsin ((y + d) * (1 / √2))))
      (fun y => (2 * arcsin ((y + d) * (1 / √2)) + sin (2 * arcsin ((y + d) * (1 / √2)))) / π)
      _ _ a b lo hi 1 hab one_pos hlo hhi (fun x y h1 h2 h3 h4 h5 => ?_)
      (fun y h h' => (dsh d y (small y h h')).cos.const_mul _)
      (fun y h h' => (((dsh d y (small y h h')).const_mul 2).add ((dsh d y (small y h h')).const_mul 2).sin).div_const _)
      (fun y h h' => mul_pos (by positivity) (x1_asin_cos (small y h h'))) (fun y h h' => ?_) (by fun_prop) top bot
    · rw [hG x y h1 h2]
      unfold Moll.inverse
      simp only [num_cos, num_sin, div_eq_mul_one_div (y + d)]
      rw [x1b_asin_or (small y h1 h2).le]
      simp only [ok_bind]
      rw [x1_half h5]
      simp only [mapError_ok, ok_bind, ← two_mul]
      rw [x1b_asin_or (abs_le.mpr ⟨by linarith, by linarith⟩)]; rfl
    · have := x1_asin_cos (small y h h')
      rw [cos_two_mul]
      generalize cos (arcsin ((y + d) * (1 / √2))) = c at *
      field_simp; linear_combination (-c ^ 2) * rr
  refine ⟨K.toKernel, rfl, ?_, _, ?_, ?_, rfl⟩
  · show Back (Goode.inverse K) _ _
    have small : ∀ y : ℝ, |y| < 0.71093078197902358062 → |y| < π / 2 := fun y h => by norm_num at h ⊢; linarith
    refine x1_back cos sin (fun y => -sin y) cos 0.71093078197902358062 _ 1 (by norm_num) one_pos (sin_le_one _)
      (fun x y h1 h2 h3 => ?_) (fun y _ => hasDerivAt_cos y) (fun y _ => hasDerivAt_sin y) (fun y h => x1_cos (small y h))
      (fun y _ => (one_mul _).symm) continuous_sin.continuousOn le_rfl (sin_neg _).le
    rw [low x y h1.le, arcsin_sin_abs (small y h1).le]
  · show Back (Goode.inverse K) _ _
    refine cap 0.05280 0.71093078197902358062 (√2 - 0.05280) _ 1 (by norm_num at r1 ⊢; linarith) ?_ le_rfl
      (fun y h h' => ?_) (fun x y h _ => ?_) ?_ ?_
    · have h1 : 0 ≤ arcsin (0.76373078197902358062 / √2) := arcsin_nonneg.mpr (by positivity)
      have h2 := arcsin_le_pi_div_two (0.76373078197902358062 / √2)
      have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * arcsin (0.76373078197902358062 / √2)) (by linarith) (by linarith)
      have : 0 ≤ (2 * arcsin (0.76373078197902358062 / √2) + sin (2 * arcsin (0.76373078197902358062 / √2))) / π := by positivity
      linarith
    · norm_num at h
      rw [abs_lt]; constructor <;> norm_num at r1 ⊢ <;> linarith
    · unfold Goode.inverse GOODE_LIM GOODE_Y
      have h0 : (0 : ℝ) ≤ y := by norm_num at h; linarith
      simp only [num_abs, lit0, ge_iff_le, h0, ite_true]
      rw [ite_eq_right (by rw [abs_of_nonneg h0]; exact not_le.mpr h), eK]
    · rw [sub_add_cancel, mul_one_div_cancel r2.ne', arcsin_one, mul_div_cancel₀ _ (two_ne_zero), sin_pi, add_zero, div_self hπ.ne']
    · rw [mul_one_div]; norm_num
  · show Back (Goode.inverse K) _ _
    refine cap (-0.05280) (-√2 + 0.05280) (-0.71093078197902358062) (-1) _ (by norm_num at r1 ⊢; linarith) le_rfl ?_
      (fun y h h' => ?_) (fun x y _ h => ?_) ?_ ?_
    · have h1 : 0 ≤ arcsin (0.76373078197902358062 / √2) := arcsin_nonneg.mpr (by positivity)
      have h2 := arcsin_le_pi_div_two (0.76373078197902358062 / √2)
      have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * arcsin (0.76373078197902358062 / √2)) (by linarith) (by linarith)
      have : 0 ≤ (2 * arcsin (0.76373078197902358062 / √2) + sin (2 * arcsin (0.76373078197902358062 / √2))) / π := by positivity
      linarith
    · norm_num at h h'
      rw [abs_lt]; constructor <;> norm_num at r1 ⊢ <;> linarith
    · unfold Goode.inverse GOODE_LIM GOODE_Y
      have h0 : y < 0 := by norm_num at h; linarith
      simp only [num_abs, lit0, ge_iff_le, not_le.mpr h0, ite_false]
      rw [ite_eq_right (by rw [abs_of_neg h0]; norm_num at h ⊢; linarith), eK]
    · rw [show (-0.71093078197902358062 + -0.05280 : ℝ) = -0.76373078197902358062 by norm_num, neg_mul, mul_one_div, arcsin_neg,
        mul_neg, sin_neg, ← neg_add, neg_div]
    · rw [show -√2 + 0.05280 + -0.05280 = -√2 by ring, neg_mul, mul_one_div_cancel r2.ne', arcsin_neg, arcsin_one, mul_neg,
        mul_div_cancel₀ _ (two_ne_zero), sin_neg, sin_pi, neg_zero, add_zero, neg_div, div_self hπ.ne']

end ProjModel.Gen.projections.sphere2

namespace ProjModel.Gen.projections.sphere2

open Real Set ProjModel.LotA ProjModel.X1Back

/-- **Hatano**: the two hemispheres have their own constants; the inverse takes a region of the plane one to one onto each of
them, and every piece of the map has the area of what it shows, to `4e-6`. -/
theorem x1_hatano (o : Hatano) :
    (∃ c, |c - 1| < 4e-6 ∧ Back (Hatano.inverse o (α := ℝ)) (strip 0 1) c) ∧
      ∃ c, |c - 1| < 4e-6 ∧ Back (Hatano.inverse o (α := ℝ)) (strip (-1) 0) c := by
  have hπ := pi_pos
  have hπ3 := pi_gt_three
  have key : ∀ k r a b lo hi : ℝ, 0 < k → 0 < r → a < b → -1 ≤ lo → hi ≤ 1 → (∀ y, a < y → y < b → |y * k| < 1) →
      (∀ y, a < y → y < b → (if y < (0 : ℝ) then (0.51799515156538134803 : ℝ) else 0.56863737426006061674) = k ∧
        (if y < (0 : ℝ) then (0.41023453108141924738 : ℝ) else 0.37369906014686373063) = r) →
      hi ≤ (2 * arcsin (b * k) + sin (2 * arcsin (b * k))) * r → (2 * arcsin (a * k) + sin (2 * arcsin (a * k))) * r ≤ lo →
      Back (Hatano.inverse o (α := ℝ)) (strip lo hi) (1.17647058823529411764 * r * 4 * k) := by
    intro k r a b lo hi hk hr hab hlo hhi small sel top bot
    have d := fun y h h' => x1_dasin (small y h h')
    refine x1_back_strip (fun y => cos (arcsin (y * k)) / 1.17647058823529411764)
      (fun y => (2 * arcsin (y * k) + sin (2 * arcsin (y * k))) * r) _ _ a b lo hi _ hab (by positivity) hlo hhi
      (fun x y h1 h2 h3 h4 _ => ?_) (fun y h h' => (d y h h').cos.div_const _)
      (fun y h h' => (((d y h h').const_mul 2).add ((d y h h').const_mul 2).sin).mul_const _)
      (fun y h h' => div_pos (x1_asin_cos (small y h h')) (by norm_num)) (fun y h h' => ?_) (by fun_prop) top bot
    · have h5 : |(2 * arcsin (y * k) + sin (2 * arcsin (y * k))) * r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      unfold Hatano.inverse
      simp only [num_abs, num_sin, num_cos, num_asin, lit0, lit1, pure_ok, (sel y h1 h2).1, (sel y h1 h2).2,
        not_lt.mpr (small y h1 h2).le, ite_false, ← two_mul, not_lt.mpr h5]
      congr 2; field_simp
    · have := x1_asin_cos (small y h h')
      rw [cos_two_mul]
      generalize cos (arcsin (y * k)) = c at *
      field_simp; ring
  constructor
  · refine ⟨_, ?_, key 0.56863737426006061674 0.37369906014686373063 0 (1 / 0.56863737426006061674) 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl (fun y h h' => ?_) (fun y h h' => ?_) ?_ ?_⟩
    · norm_num [abs_lt]
    · rw [abs_of_pos (by positivity)]; rwa [lt_div_iff₀ (by norm_num)] at h'
    · simp only [not_lt.mpr h.le, ite_false, and_self]
    · rw [one_div_mul_cancel (by norm_num), arcsin_one, mul_div_cancel₀ _ two_ne_zero, sin_pi]; norm_num; linarith
    · simp
  · refine ⟨_, ?_, key 0.51799515156538134803 0.41023453108141924738 (-(1 / 0.51799515156538134803)) 0 (-1) 0 (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by norm_num) (fun y h h' => ?_) (fun y h h' => ?_) ?_ ?_⟩
    · norm_num [abs_lt]
    · rw [abs_mul, abs_of_neg h', abs_of_pos (by norm_num)]
      rwa [neg_lt, lt_div_iff₀ (by norm_num)] at h
    · simp only [h', ite_true, and_self]
    · simp
    · rw [neg_mul, one_div_mul_cancel (by norm_num), arcsin_neg, arcsin_one, mul_neg, mul_div_cancel₀ _ two_ne_zero, sin_neg, sin_pi]
      norm_num; linarith

/-- **McBryde-Thomas flat-polar quartic**: one to one onto the globe up to the latitudes whose sine is `1 - 1e-18`, areas true
to `1e-18`. -/
theorem x1_mbtfpq (o : Mbtfpq) :
    ∃ c, |c - 1| < 2e-18 ∧ Back (Mbtfpq.inverse o (α := ℝ)) (globe (1 - 1e-18)) c := by
  refine ⟨3.20041258076506210122 * 0.58578643762690495119 * 0.53340209679417701685, by norm_num [abs_lt], ?_⟩
  have r2 : 0 < √(2 : ℝ) := sqrt_pos.mpr (by norm_num)
  have rr : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have r1 : 1.414213562373095048801 < √(2 : ℝ) := by rw [lt_sqrt (by norm_num)]; norm_num
  have r3 : √(2 : ℝ) < 1.5 := by rw [sqrt_lt' (by norm_num)]; norm_num
  set b : ℝ := √2 / 2 / 0.53340209679417701685 with hb
  have hbk : b * 0.53340209679417701685 = √2 / 2 := by rw [hb]; field_simp
  have asb : arcsin (√2 / 2) = π / 4 := by
    rw [← sin_pi_div_four]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have b0 : 0 < b := by positivity
  have small' : ∀ y, |y| < b → |y * 0.53340209679417701685| < √2 / 2 := fun y h => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.53340209679417701685), ← hbk]
    exact mul_lt_mul_of_pos_right h (by norm_num)
  have small : ∀ y, |y| < b → |y * 0.53340209679417701685| < 1 := fun y h => (small' y h).trans (by linarith)
  have d := fun y h => x1_dasin (small y h)
  have wide : ∀ y, |y| < b → 0 < 1 + 2 * cos (2 * arcsin (y * 0.53340209679417701685)) / cos (arcsin (y * 0.53340209679417701685)) := by
    intro y h
    have h1 := x1_asin_cos (small y h)
    have h2 := abs_lt.mp (small y h)
    have h3 : 0 < cos (2 * arcsin (y * 0.53340209679417701685)) := by
      rw [cos_two_mul, cos_sq', sin_arcsin h2.1.le h2.2.le, ← sq_abs]
      nlinarith [small' y h, abs_nonneg (y * 0.53340209679417701685)]
    positivity
  refine x1_back (fun y => (1 + 2 * cos (2 * arcsin (y * 0.53340209679417701685)) / cos (arcsin (y * 0.53340209679417701685))) / 3.20041258076506210122)
    (fun y => 0.58578643762690495119 * (y * 0.53340209679417701685 + sin (2 * arcsin (y * 0.53340209679417701685)))) _ _ b _ _ b0
    (by norm_num) (by norm_num) (fun x y h1 h2 _ => ?_)
    (fun y h => ((((d y h).const_mul 2).cos.const_mul 2).div (d y h).cos (x1_asin_cos (small y h)).ne' |>.const_add 1).div_const _)
    (fun y h => (((hasDerivAt_id y).mul_const _).add ((d y h).const_mul 2).sin).const_mul _)
    (fun y h => div_pos (wide y h) (by norm_num)) (fun y h => ?_) (by fun_prop) ?_ ?_
  · have h3 := h2.trans (by norm_num : (1 - 1e-18 : ℝ) < 1)
    unfold Mbtfpq.inverse
    simp only [num_abs, num_sin, num_cos, num_asin, lit1, lit2, litHalf, pure_ok, mul_comm (0.53340209679417701685 : ℝ) y]
    rw [ite_eq_right (not_lt.mpr (small y h1).le), show 1 / 2 * (2 * arcsin (y * 0.53340209679417701685)) = arcsin (y * 0.53340209679417701685) by ring,
      ite_eq_right (not_lt.mpr h3.le)]
    congr 2; field_simp
  · have := x1_asin_cos (small y h)
    generalize cos (arcsin (y * 0.53340209679417701685)) = c at *
    generalize cos (2 * arcsin (y * 0.53340209679417701685)) = c2 at *
    field_simp
  · rw [hbk, asb, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
    norm_num at r1 ⊢; linarith
  · rw [neg_mul, hbk, arcsin_neg, asb, show 2 * -(π / 4) = -(π / 2) by ring, sin_neg, sin_pi_div_two]
    norm_num at r1 ⊢; linarith

end ProjModel.Gen.projections.sphere2

namespace ProjModel.Gen.projections.misc

open Real Set ProjModel.LotA ProjModel.X1Back

/-- **Nell**: the inverse takes a region of the plane one to one onto the whole globe, and every piece of the map has exactly
the area of what it shows. -/
theorem x1_nell (o : Nell) : Back (Nell.inverse o (α := ℝ)) (globe 1) 1 := by
  have hπ := pi_gt_three
  refine x1_back (fun y => (1 + cos y) / 2) (fun y => 1 / 2 * (y + sin y)) (fun y => -sin y / 2) (fun y => 1 / 2 * (1 + cos y))
    (π / 2) 1 1 (by positivity) one_pos le_rfl
    (fun x y h1 h2 _ => ?_) (fun y _ => ((hasDerivAt_cos y).const_add 1).div_const 2)
    (fun y _ => ((hasDerivAt_id y).add (hasDerivAt_sin y)).const_mul _)
    (fun y h => by linarith [x1_cos h]) (fun y _ => by ring) (by fun_prop) ?_ ?_
  · unfold Nell.inverse asin_or
    simp only [num_sin, num_cos, lit1, lit2, litHalf]
    rw [aasin_of_le_one h2.le]
    simp only [mapError_ok, ok_bind, pure_ok]
    congr 2; field_simp
  · rw [sin_pi_div_two]; linarith
  · rw [sin_neg, sin_pi_div_two]; linarith

end ProjModel.Gen.projections.misc
