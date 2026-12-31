import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.lagrng.s01
import ProjModel.Gen.projections.misc.s01

/-! # `lagrng` and `august` on the sphere: conformality and point scale -/

namespace ProjModel.X2LagrangeAugust

open Real LemmasB Filter Topology Gen.projmath

/-- Near `(lam, phi)` the kernel answers; there the images of the meridian and of the parallel are perpendicular, the
orientation is kept, and one same scale `k` holds on both. `P` and `M` are the lengths on the ground of one radian of
longitude and of one radian of latitude (`cos phi` and `1` on the sphere). -/
def ConformalAt {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (P M lam phi k : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (k * P) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (k * M) ^ 2

theorem x2_of_cr {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {X Y : ℝ → ℝ → ℝ} {P M lam phi k A B q : ℝ}
    (h : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2))
    (ux : HasDerivAt (fun l => X l phi) A lam) (uy : HasDerivAt (fun l => Y l phi) B lam)
    (vx : HasDerivAt (fun p => X lam p) (-(B * q)) phi) (vy : HasDerivAt (fun p => Y lam p) (A * q) phi)
    (hP : 0 < P) (hM : 0 < M) (hq : q = M / P) (hk : 0 < k) (hn : A ^ 2 + B ^ 2 = (k * P) ^ 2) :
    ConformalAt f P M lam phi k := by
  refine ⟨X, Y, h, _, _, _, _, ux, uy, vx, vy, by ring, ?_, hn, ?_⟩
  · have : A * (A * q) - B * -(B * q) = (A ^ 2 + B ^ 2) * q := by ring
    rw [this, hn, hq]
    positivity
  · have : (-(B * q)) ^ 2 + (A * q) ^ 2 = (A ^ 2 + B ^ 2) * q ^ 2 := by ring
    rw [this, hn, hq]
    field_simp

/-- The isometric latitude of the sphere. -/
theorem x2_gd {phi : ℝ} (h : |phi| < π / 2) : HasDerivAt (fun p => artanh (sin p)) (1 / cos phi) phi := by
  have hc := cos_pos' h
  refine ((hasDerivAt_artanh (abs_sin_lt_one h)).comp phi (hasDerivAt_sin phi)).congr_deriv ?_
  rw [show 1 - sin phi ^ 2 = cos phi ^ 2 by linarith [sin_sq_add_cos_sq phi]]
  field_simp

/-- The map `2 tan(w / 2)` of `w = a + i b`, in real terms. -/
theorem x2_tan_map {b : ℝ → ℝ} {r lam phi q : ℝ} (hb : HasDerivAt b (r * q) phi)
    (hC : 0 < cosh (b phi) + cos (lam * r)) :
    HasDerivAt (fun l => 2 * sin (l * r) / (cosh (b phi) + cos (l * r)))
      (2 * r * (1 + cosh (b phi) * cos (lam * r)) / (cosh (b phi) + cos (lam * r)) ^ 2) lam ∧
    HasDerivAt (fun l => 2 * sinh (b phi) / (cosh (b phi) + cos (l * r)))
      (2 * r * (sinh (b phi) * sin (lam * r)) / (cosh (b phi) + cos (lam * r)) ^ 2) lam ∧
    HasDerivAt (fun p => 2 * sin (lam * r) / (cosh (b p) + cos (lam * r)))
      (-(2 * r * (sinh (b phi) * sin (lam * r)) / (cosh (b phi) + cos (lam * r)) ^ 2 * q)) phi ∧
    HasDerivAt (fun p => 2 * sinh (b p) / (cosh (b p) + cos (lam * r)))
      (2 * r * (1 + cosh (b phi) * cos (lam * r)) / (cosh (b phi) + cos (lam * r)) ^ 2 * q) phi ∧
    (2 * r * (1 + cosh (b phi) * cos (lam * r)) / (cosh (b phi) + cos (lam * r)) ^ 2) ^ 2 +
      (2 * r * (sinh (b phi) * sin (lam * r)) / (cosh (b phi) + cos (lam * r)) ^ 2) ^ 2 =
      (2 * r / (cosh (b phi) + cos (lam * r))) ^ 2 := by
  have hl : HasDerivAt (fun l : ℝ => l * r) r lam := by simpa using (hasDerivAt_id lam).mul_const r
  have hs := sin_sq_add_cos_sq (lam * r)
  have hh := cosh_sq (b phi)
  have dl := hl.cos.const_add (cosh (b phi))
  have dp := hb.cosh.add_const (cos (lam * r))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ((hl.sin.const_mul 2).div dl hC.ne').congr_deriv ?_
    congr 1
    linear_combination (2 * r) * hs
  · refine ((hasDerivAt_const lam (2 * sinh (b phi))).div dl hC.ne').congr_deriv ?_
    congr 1
    ring
  · refine ((hasDerivAt_const phi (2 * sin (lam * r))).div dp hC.ne').congr_deriv ?_
    ring
  · refine ((hb.sinh.const_mul 2).div dp hC.ne').congr_deriv ?_
    rw [div_mul_eq_mul_div]
    congr 1
    linear_combination (2 * r * q) * hh
  · have key : (1 + cosh (b phi) * cos (lam * r)) ^ 2 + (sinh (b phi) * sin (lam * r)) ^ 2 =
        (cosh (b phi) + cos (lam * r)) ^ 2 := by
      linear_combination (-(sin (lam * r) ^ 2)) * hh + (cosh (b phi) ^ 2 - 1) * hs
    have : ∀ a c d : ℝ, 0 < d → a ^ 2 + c ^ 2 = d ^ 2 →
        (2 * r * a / d ^ 2) ^ 2 + (2 * r * c / d ^ 2) ^ 2 = (2 * r / d) ^ 2 := by
      intro a c d hd h
      have : (2 * r * a / d ^ 2) ^ 2 + (2 * r * c / d ^ 2) ^ 2 = 4 * r ^ 2 * (a ^ 2 + c ^ 2) / d ^ 4 := by ring
      rw [this, h]
      field_simp
      ring
    exact this _ _ _ hC key

open Gen.projections.lagrng in
/-- **The Lagrange projection is conformal**, whatever `W` and `lat_1`, everywhere it draws a point off the two poles. -/
theorem x2_lagrange_conformal (o : Lagrange ℝ) (hw : 0 < o.rw) (hh : o.hrw = 1 / 2 * o.rw) (ha : 0 < o.a1)
    (lam phi : ℝ) (hp : |phi| < π / 2) (h1 : TOL < 1 - |sin phi|)
    (hC : TOL < cosh (o.rw * artanh (sin phi) + log o.a1) + cos (lam * o.rw)) :
    ConformalAt (Lagrange.forward o) (cos phi) 1 lam phi
      (2 * o.rw / ((cosh (o.rw * artanh (sin phi) + log o.a1) + cos (lam * o.rw)) * cos phi)) := by
  have hc := cos_pos' hp
  have hT : (0 : ℝ) < TOL := by unfold TOL; exact (by norm_num : (0 : ℝ) < 1.0e-10)
  have hD := lt_trans hT hC
  have hb : HasDerivAt (fun p => o.rw * artanh (sin p) + log o.a1) (o.rw * (1 / cos phi)) phi :=
    ((x2_gd hp).const_mul o.rw).add_const _
  obtain ⟨ux, uy, vx, vy, hn⟩ := x2_tan_map (lam := lam) hb hD
  refine x2_of_cr (X := fun l p => 2 * sin (l * o.rw) / (cosh (o.rw * artanh (sin p) + log o.a1) + cos (l * o.rw)))
    (Y := fun l p => 2 * sinh (o.rw * artanh (sin p) + log o.a1) /
      (cosh (o.rw * artanh (sin p) + log o.a1) + cos (l * o.rw))) ?_ ux uy vx vy hc one_pos rfl (by positivity) ?_
  · have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 :=
      (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds hp)
    have e2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), TOL < 1 - |sin z.2| :=
      ((continuous_const.sub (continuous_sin.comp continuous_snd).abs).tendsto (lam, phi)).eventually
        (lt_mem_nhds h1)
    have e3 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi),
        TOL < cosh (o.rw * artanh (sin z.2) + log o.a1) + cos (z.1 * o.rw) := by
      have c1 : ContinuousAt (fun z : ℝ × ℝ => o.rw * artanh (sin z.2) + log o.a1) (lam, phi) :=
        ContinuousAt.comp (x := (lam, phi)) (g := fun p => o.rw * artanh (sin p) + log o.a1) hb.continuousAt
          continuousAt_snd
      have c2 : ContinuousAt (fun z : ℝ × ℝ => cos (z.1 * o.rw)) (lam, phi) :=
        (continuous_cos.comp (continuous_fst.mul continuous_const)).continuousAt
      exact ((continuous_cosh.continuousAt.comp c1).add c2).tendsto.eventually (lt_mem_nhds hC)
    filter_upwards [e1, e2, e3] with ⟨l, p⟩ g1 g2 g3
    simp only at g1 g2 g3 ⊢
    have hs := abs_lt.mp (abs_sin_lt_one g1)
    have hv : o.a1 * ((1 + sin p) / (1 - sin p)) ^ o.hrw = exp (o.rw * artanh (sin p) + log o.a1) := by
      have h0 : 0 < (1 + sin p) / (1 - sin p) := div_pos (by linarith) (by linarith)
      have : ((1 + sin p) / (1 - sin p)) = exp (artanh (sin p)) ^ 2 := by
        rw [exp_artanh hs, sq_sqrt h0.le]
      rw [this, ← exp_nat_mul, ← exp_mul, exp_add, exp_log ha, hh, mul_comm]
      congr 2
      push_cast
      ring
    unfold Lagrange.forward
    num_goal
    rw [hv, one_div (rexp _), ← exp_neg]
    have g2' : ¬ |(|sin p| - 1)| < TOL := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    rw [ite_eq_right g2']
    generalize o.rw * artanh (sin p) + log o.a1 = b at g3 ⊢
    have c : 1 / 2 * (exp b + exp (-b)) = cosh b := by rw [cosh_eq]; ring
    have s : exp b - exp (-b) = 2 * sinh b := by rw [sinh_eq]; ring
    rw [c, s, ite_eq_right (not_lt.mpr g3.le)]
  · rw [hn]
    congr 1
    field_simp

/-- `z ↦ m (3 z + z³)` after a map that satisfies Cauchy-Riemann still does. -/
theorem x2_cubic {U V : ℝ → ℝ → ℝ} {lam phi A B q : ℝ} (m : ℝ)
    (ux : HasDerivAt (fun l => U l phi) A lam) (uy : HasDerivAt (fun l => V l phi) B lam)
    (vx : HasDerivAt (fun p => U lam p) (-(B * q)) phi) (vy : HasDerivAt (fun p => V lam p) (A * q) phi) :
    ∃ A' B' : ℝ,
      HasDerivAt (fun l => m * U l phi * (3 + U l phi * U l phi - 3 * (V l phi * V l phi))) A' lam ∧
      HasDerivAt (fun l => m * V l phi * (3 + 3 * (U l phi * U l phi) - V l phi * V l phi)) B' lam ∧
      HasDerivAt (fun p => m * U lam p * (3 + U lam p * U lam p - 3 * (V lam p * V lam p))) (-(B' * q)) phi ∧
      HasDerivAt (fun p => m * V lam p * (3 + 3 * (U lam p * U lam p) - V lam p * V lam p)) (A' * q) phi ∧
      A' ^ 2 + B' ^ 2 = 9 * m ^ 2 * ((1 + U lam phi ^ 2 - V lam phi ^ 2) ^ 2 + (2 * U lam phi * V lam phi) ^ 2) *
        (A ^ 2 + B ^ 2) := by
  have x : ∀ {u v : ℝ → ℝ} {t a c : ℝ}, HasDerivAt u a t → HasDerivAt v c t →
      HasDerivAt (fun s => m * u s * (3 + u s * u s - 3 * (v s * v s)))
        (3 * m * ((1 + u t ^ 2 - v t ^ 2) * a - 2 * u t * v t * c)) t := by
    intro u v t a c hu hv
    refine ((hu.const_mul m).mul (((hu.mul hu).const_add 3).sub ((hv.mul hv).const_mul 3))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  have y : ∀ {u v : ℝ → ℝ} {t a c : ℝ}, HasDerivAt u a t → HasDerivAt v c t →
      HasDerivAt (fun s => m * v s * (3 + 3 * (u s * u s) - v s * v s))
        (3 * m * ((1 + u t ^ 2 - v t ^ 2) * c + 2 * u t * v t * a)) t := by
    intro u v t a c hu hv
    refine ((hv.const_mul m).mul ((((hu.mul hu).const_mul 3).const_add 3).sub (hv.mul hv))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  exact ⟨_, _, x ux uy, y ux uy, (x vx vy).congr_deriv (by ring), (y vx vy).congr_deriv (by ring), by ring⟩

theorem x2_one_add_sq {a b C : ℝ} (hC : C = cosh b + cos a) (h : 0 < C) :
    (1 + (sin a / C) ^ 2 - (sinh b / C) ^ 2) ^ 2 + (2 * (sin a / C) * (sinh b / C)) ^ 2 = (2 / C) ^ 2 := by
  have h1 : 1 + (sin a / C) ^ 2 + (sinh b / C) ^ 2 = 2 * cosh b / C := by
    field_simp
    rw [hC]
    linear_combination sin_sq_add_cos_sq a - cosh_sq b
  have h2 : (2 * cosh b / C) ^ 2 - 4 * (sinh b / C) ^ 2 = (2 / C) ^ 2 := by
    field_simp
    linear_combination 4 * cosh_sq b
  linear_combination h2 + (1 + (sin a / C) ^ 2 + (sinh b / C) ^ 2 + 2 * cosh b / C) * h1

open Gen.projections.misc in
/-- **August's epicycloidal projection is conformal** on the whole sphere but its two poles: the point scale is
`4 / (cos(phi/2) (1 + √(1 - tan²(phi/2)) cos(lam/2)))²` (the `4` is three times the constant of the source). -/
theorem x2_august_conformal (o : August) (lam phi : ℝ) (hp : |phi| < π / 2) (hl : |lam| ≤ π) :
    ConformalAt (August.forward (α := ℝ) o) (cos phi) 1 lam phi
      (3 * 1.333333333333333 / (cos (phi / 2) * (1 + √(1 - tan (phi / 2) ^ 2) * cos (lam / 2))) ^ 2) := by
  have half : ∀ p : ℝ, |p| < π / 2 → 0 < cos (p / 2) ∧ |tan (p / 2)| < 1 ∧
      cos p = cos (p / 2) ^ 2 * (1 - tan (p / 2) ^ 2) := by
    intro p h
    have hp' := abs_lt.mp h
    have c1 : 0 < cos (p / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e : cos p = cos (p / 2) ^ 2 * (1 - tan (p / 2) ^ 2) := by
      have := cos_two_mul (p / 2)
      rw [show 2 * (p / 2) = p by ring] at this
      rw [this, tan_eq_sin_div_cos]
      field_simp
      linarith [sin_sq_add_cos_sq (p / 2)]
    refine ⟨c1, ?_, e⟩
    have := cos_pos' h
    rw [e] at this
    have := (pos_iff_pos_of_mul_pos this).mp (by positivity)
    exact abs_lt_of_sq_lt_sq (by linarith) one_pos.le
  have cl : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), -1 < cos (z.1 / 2) :=
    ((continuous_cos.comp (continuous_fst.div_const 2)).tendsto (lam, phi)).eventually (lt_mem_nhds (by
      have := abs_le.mp hl
      exact lt_of_lt_of_le (by norm_num) (cos_nonneg_of_mem_Icc ⟨by simp only; linarith, by simp only; linarith⟩)))
  obtain ⟨c1, t1, e1⟩ := half phi hp
  have hc := cos_pos' hp
  have ht0 : 0 < 1 - tan (phi / 2) ^ 2 := by nlinarith [abs_lt.mp t1]
  have hs := sqrt_pos.mpr ht0
  have hb : HasDerivAt (fun p : ℝ => artanh (tan (p / 2))) (1 / 2 * (1 / cos phi)) phi := by
    have d1 : HasDerivAt (fun p : ℝ => p / 2) (1 / 2) phi := (hasDerivAt_id phi).div_const 2
    have d2 := (hasDerivAt_tan c1.ne').comp phi d1
    refine ((hasDerivAt_artanh t1).comp phi d2).congr_deriv ?_
    rw [e1]
    field_simp
  have hD : 0 < cosh (artanh (tan (phi / 2))) + cos (lam * (1 / 2)) := by
    have := cl.self_of_nhds
    rw [show lam * (1 / 2) = lam / 2 by ring]
    linarith [one_le_cosh (artanh (tan (phi / 2)))]
  obtain ⟨ux, uy, vx, vy, hn⟩ := x2_tan_map (lam := lam) hb hD
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ → ℝ, U = fun l p =>
    1 / 2 * (2 * sin (l * (1 / 2)) / (cosh (artanh (tan (p / 2))) + cos (l * (1 / 2)))) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ → ℝ, V = fun l p =>
    1 / 2 * (2 * sinh (artanh (tan (p / 2))) / (cosh (artanh (tan (p / 2))) + cos (l * (1 / 2)))) := ⟨_, rfl⟩
  have dux := ux.const_mul (1 / 2)
  have duy := uy.const_mul (1 / 2)
  have dvx := (vx.const_mul (1 / 2)).congr_deriv (by rw [mul_neg, ← mul_assoc])
  have dvy := (vy.const_mul (1 / 2)).congr_deriv (by rw [← mul_assoc])
  obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := x2_cubic (m := 1.333333333333333) (U := U) (V := V) (lam := lam) (phi := phi)
    (by rw [hU]; exact dux) (by rw [hV]; exact duy) (by rw [hU]; exact dvx) (by rw [hV]; exact dvy)
  have hC : cosh (artanh (tan (phi / 2))) + cos (lam * (1 / 2)) =
      (1 + √(1 - tan (phi / 2) ^ 2) * cos (lam / 2)) / √(1 - tan (phi / 2) ^ 2) := by
    rw [cosh_artanh (abs_lt.mp t1), show lam * (1 / 2) = lam / 2 by ring]
    field_simp
  have hE : 0 < 1 + √(1 - tan (phi / 2) ^ 2) * cos (lam / 2) := by
    rw [hC] at hD
    exact (div_pos_iff_of_pos_right hs).mp hD
  refine x2_of_cr (X := fun l p => 1.333333333333333 * U l p * (3 + U l p * U l p - 3 * (V l p * V l p)))
    (Y := fun l p => 1.333333333333333 * V l p * (3 + 3 * (U l p * U l p) - V l p * V l p)) ?_ a1 a2 a3 a4 hc one_pos rfl (by positivity) ?_
  · have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 :=
      (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds hp)
    filter_upwards [e1, cl] with ⟨l, p⟩ g1 g2
    simp only at g1 g2 ⊢
    obtain ⟨-, t2, -⟩ := half p g1
    have ht0 : 0 < 1 - tan (p / 2) ^ 2 := by nlinarith [abs_lt.mp t2]
    have hs : 0 < √(1 - tan (p / 2) ^ 2) := sqrt_pos.mpr ht0
    have k1 : √(1 - tan (p / 2) ^ 2) ≤ 1 := sqrt_le_one.mpr (by nlinarith [sq_nonneg (tan (p / 2))])
    have hE : 0 < 1 + √(1 - tan (p / 2) ^ 2) * cos (l / 2) := by nlinarith
    have q1 : 1 / 2 * (2 * sin (l * (1 / 2)) / (cosh (artanh (tan (p / 2))) + cos (l * (1 / 2)))) =
        sin (l * (1 / 2)) * √(1 - tan (1 / 2 * p) * tan (1 / 2 * p)) /
          (1 + √(1 - tan (1 / 2 * p) * tan (1 / 2 * p)) * cos (l * (1 / 2))) := by
      rw [cosh_artanh (abs_lt.mp t2), show 1 / 2 * p = p / 2 by ring, ← sq, show l * (1 / 2) = l / 2 by ring]
      field_simp
    have q2 : 1 / 2 * (2 * sinh (artanh (tan (p / 2))) / (cosh (artanh (tan (p / 2))) + cos (l * (1 / 2)))) =
        tan (1 / 2 * p) / (1 + √(1 - tan (1 / 2 * p) * tan (1 / 2 * p)) * cos (l * (1 / 2))) := by
      rw [cosh_artanh (abs_lt.mp t2), sinh_artanh (abs_lt.mp t2), show 1 / 2 * p = p / 2 by ring, ← sq,
        show l * (1 / 2) = l / 2 by ring]
      field_simp
    rw [hU, hV]
    simp only [q1, q2]
    unfold August.forward
    num_goal
    norm_num
  · have n1 : ∀ a b : ℝ, (1 / 2 * a) ^ 2 + (1 / 2 * b) ^ 2 = 1 / 4 * (a ^ 2 + b ^ 2) := by intro a b; ring
    have u1 : U lam phi = sin (lam * (1 / 2)) / (cosh (artanh (tan (phi / 2))) + cos (lam * (1 / 2))) := by
      rw [hU]; ring
    have v1 : V lam phi = sinh (artanh (tan (phi / 2))) / (cosh (artanh (tan (phi / 2))) + cos (lam * (1 / 2))) := by
      rw [hV]; ring
    rw [a5, n1, hn, u1, v1, x2_one_add_sq rfl hD, hC, e1]
    have r2 : 1 - tan (phi / 2) ^ 2 = √(1 - tan (phi / 2) ^ 2) ^ 2 := (sq_sqrt ht0.le).symm
    generalize √(1 - tan (phi / 2) ^ 2) = r at hE hs r2 ⊢
    rw [r2]
    generalize cos (phi / 2) = c at c1 ⊢
    generalize cos (lam / 2) = d at hE ⊢
    generalize 1 + r * d = E at hE ⊢
    clear * - hE hs c1
    field_simp
    ring

end ProjModel.X2LagrangeAugust
