import ProjProofs.Projections.EllASterea
import ProjProofs.Projections.Sterea

/-! # `sterea`: the oblique stereographic of the double projection (RD New, Stereo 70) is conformal -/

namespace ProjModel.Gen.projections.sterea

open Real LemmasB Filter Topology

namespace FlatJ5

/-- `u`, `v` are the images of the parallel and of the meridian directions of a conformal map of point scale `k`. -/
private def Conformal (f g : ℝ → ℝ → ℝ) (lam phi k : ℝ) : Prop :=
  ∃ ux uy vx vy : ℝ,
    HasDerivAt (fun l => f l phi) ux lam ∧ HasDerivAt (fun l => g l phi) uy lam ∧
    HasDerivAt (fun p => f lam p) vx phi ∧ HasDerivAt (fun p => g lam p) vy phi ∧
    ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
    ux ^ 2 + uy ^ 2 = (k * cos phi) ^ 2 ∧ vx ^ 2 + vy ^ 2 = k ^ 2

/-- The oblique formula, with `s`, `c` the sine and cosine of the latitude of the origin. -/
private theorem oblique_formula (A s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hA : 0 < A) (lam phi : ℝ) (hp : |phi| < π / 2)
    (hD : 0 < 1 + s * sin phi + c * cos phi * cos lam) :
    Conformal (fun l p => A / (1 + s * sin p + c * cos p * cos l) * cos p * sin l)
      (fun l p => A / (1 + s * sin p + c * cos p * cos l) * (c * sin p - s * cos p * cos l)) lam phi
      (A / (1 + s * sin phi + c * cos phi * cos lam)) := by
  have hc := cos_pos' hp
  have hD' := hD.ne'
  have hsp := sin_sq_add_cos_sq phi
  have hsl := sin_sq_add_cos_sq lam
  have dDl : HasDerivAt (fun l => 1 + s * sin phi + c * cos phi * cos l) (c * cos phi * -sin lam) lam :=
    ((hasDerivAt_cos lam).const_mul (c * cos phi)).const_add _
  have dDp : HasDerivAt (fun p => 1 + s * sin p + c * cos p * cos lam)
      (s * cos phi + c * -sin phi * cos lam) phi :=
    (((hasDerivAt_sin phi).const_mul s).const_add 1).add (((hasDerivAt_cos phi).const_mul c).mul_const (cos lam))
  have ql := (hasDerivAt_const lam A).div dDl hD'
  have qp := (hasDerivAt_const phi A).div dDp hD'
  have a := (ql.mul_const (cos phi)).mul (hasDerivAt_sin lam)
  have b := ql.mul ((((hasDerivAt_cos lam).const_mul (s * cos phi)).const_sub (c * sin phi)))
  have cc := (qp.mul (hasDerivAt_cos phi)).mul_const (sin lam)
  have d := qp.mul (((hasDerivAt_sin phi).const_mul c).sub
    (((hasDerivAt_cos phi).const_mul s).mul_const (cos lam)))
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply] at a b cc d
  set D := 1 + s * sin phi + c * cos phi * cos lam with hDdef
  have ux : HasDerivAt (fun l => A / (1 + s * sin phi + c * cos phi * cos l) * cos phi * sin l)
      (A * cos phi * (cos lam * (1 + s * sin phi) + c * cos phi) / D ^ 2) lam := by
    refine a.congr_deriv ?_
    linear_combination (norm := (simp only [hDdef] at *; field_simp; ring)) (A * c * cos phi ^ 2 / D ^ 2) * hsl
  have uy : HasDerivAt (fun l => A / (1 + s * sin phi + c * cos phi * cos l) * (c * sin phi - s * cos phi * cos l))
      (A * cos phi * (sin lam * (s + sin phi)) / D ^ 2) lam := by
    refine b.congr_deriv ?_
    linear_combination (norm := (simp only [hDdef] at *; field_simp; ring))
      (A * cos phi * sin lam * sin phi / D ^ 2) * hsc
  have vx : HasDerivAt (fun p => A / (1 + s * sin p + c * cos p * cos lam) * cos p * sin lam)
      (-(A * (sin lam * (s + sin phi))) / D ^ 2) phi := by
    refine cc.congr_deriv ?_
    linear_combination (norm := (simp only [hDdef] at *; field_simp; ring)) (-(A * sin lam * s) / D ^ 2) * hsp
  have vy : HasDerivAt (fun p => A / (1 + s * sin p + c * cos p * cos lam) * (c * sin p - s * cos p * cos lam))
      (A * (cos lam * (1 + s * sin phi) + c * cos phi) / D ^ 2) phi := by
    refine d.congr_deriv ?_
    linear_combination (norm := (simp only [hDdef] at *; field_simp; ring))
      (A * cos lam / D ^ 2) * hsc + (A * cos lam * (s ^ 2 + c ^ 2) / D ^ 2) * hsp
  have key : (cos lam * (1 + s * sin phi) + c * cos phi) ^ 2 + (sin lam * (s + sin phi)) ^ 2 = D ^ 2 := by
    rw [hDdef]
    linear_combination (sin lam ^ 2 * cos phi ^ 2) * hsc + (sin lam ^ 2 * (1 - s ^ 2)) * hsp +
      ((1 + s * sin phi) ^ 2 - (c * cos phi) ^ 2) * hsl
  generalize cos lam * (1 + s * sin phi) + c * cos phi = P at ux vy key
  generalize sin lam * (s + sin phi) = Q at uy vx key
  clear_value D
  refine ⟨_, _, _, _, ux, uy, vx, vy, by ring, ?_, ?_, ?_⟩
  · have : A * cos phi * P / D ^ 2 * (A * P / D ^ 2) - A * cos phi * Q / D ^ 2 * (-(A * Q) / D ^ 2) =
        A ^ 2 * cos phi * (P ^ 2 + Q ^ 2) / D ^ 4 := by ring
    rw [this, key]
    positivity
  · have : (A * cos phi * P / D ^ 2) ^ 2 + (A * cos phi * Q / D ^ 2) ^ 2 =
        (A * cos phi) ^ 2 * (P ^ 2 + Q ^ 2) / D ^ 4 := by ring
    rw [this, key]
    field_simp
  · have : (-(A * Q) / D ^ 2) ^ 2 + (A * P / D ^ 2) ^ 2 = A ^ 2 * (P ^ 2 + Q ^ 2) / D ^ 4 := by ring
    rw [this, key]
    field_simp

/-- The latitude on the sphere of Gauss, as the generated map computes it. -/
private noncomputable def gchi (g : Gauss ℝ) (p : ℝ) : ℝ := (Gauss.forward g 0 p).2

private theorem hasDerivAt_gchi (g : Gauss ℝ) (hk : 0 < g.k) (hr : g.ratexp = 1 / 2 * g.c * g.e) (h0 : 0 ≤ g.e)
    (h1 : g.e < 1) (phi : ℝ) (hp : |phi| < π / 2) :
    |gchi g phi| < π / 2 ∧ HasDerivAt (gchi g)
      (cos (gchi g phi) * (g.c * (1 - g.e ^ 2) / (cos phi * (1 - (g.e * sin phi) ^ 2)))) phi := by
  set W : ℝ → ℝ := fun p => g.k * tan (p / 2 + π / 4) ^ g.c * ((1 - g.e * sin p) / (1 + g.e * sin p)) ^ g.ratexp
    with hW
  have formula : gchi g = fun p => 2 * arctan (W p) - π / 2 := by
    funext p
    unfold gchi Gauss.forward srat
    rw [hW]
    num_goal
    rw [show 1 / 2 * p + π / 4 = p / 2 + π / 4 by ring]
  have hpb := abs_lt.mp hp
  have hes := abs_lt.mp (Gen.projmath.e_sin_lt h0 h1 phi)
  have a1 : (0 : ℝ) < 1 - g.e * sin phi := by linarith
  have a2 : (0 : ℝ) < 1 + g.e * sin phi := by linarith
  have hq := div_pos a1 a2
  have hcos : 0 < cos (phi / 2 + π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < sin (phi / 2 + π / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht : 0 < tan (phi / 2 + π / 4) := by rw [tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have hc : 0 < cos phi := cos_pos_of_mem_Ioo hpb
  have hWp : 0 < W phi := by rw [hW]; dsimp only; positivity
  have c2 : cos phi = 2 * sin (phi / 2 + π / 4) * cos (phi / 2 + π / 4) := by
    rw [← sin_two_mul, ← sin_pi_div_two_sub, ← sin_pi_sub]; congr 1; ring
  have dt : HasDerivAt (fun p => tan (p / 2 + π / 4)) (tan (phi / 2 + π / 4) / cos phi) phi := by
    have := (hasDerivAt_tan hcos.ne').comp phi (((hasDerivAt_id phi).div_const 2).add_const (π / 4))
    refine this.congr_deriv ?_
    rw [c2, tan_eq_sin_div_cos]
    generalize phi / 2 + π / 4 = a at hsin hcos ⊢
    have := hsin.ne'
    have := hcos.ne'
    field_simp
  have dq : HasDerivAt (fun p => (1 - g.e * sin p) / (1 + g.e * sin p))
      (-(2 * g.e * cos phi) / (1 + g.e * sin phi) ^ 2) phi := by
    have := (((hasDerivAt_sin phi).const_mul g.e).const_sub 1).div
      (((hasDerivAt_sin phi).const_mul g.e).const_add 1) a2.ne'
    refine this.congr_deriv ?_
    field_simp
    ring
  have dW : HasDerivAt W (W phi * (g.c * (1 - g.e ^ 2) / (cos phi * (1 - (g.e * sin phi) ^ 2)))) phi := by
    have := ((dt.rpow_const (p := g.c) (Or.inl ht.ne')).const_mul g.k).mul
      (dq.rpow_const (p := g.ratexp) (Or.inl hq.ne'))
    refine this.congr_deriv ?_
    rw [hW]
    dsimp only
    rw [rpow_sub_one ht.ne', rpow_sub_one hq.ne', hr]
    generalize tan (phi / 2 + π / 4) ^ g.c = T
    generalize ((1 - g.e * sin phi) / (1 + g.e * sin phi)) ^ (1 / 2 * g.c * g.e) = Q
    have h3 : 1 - (g.e * sin phi) ^ 2 ≠ 0 := by
      have : 1 - (g.e * sin phi) ^ 2 = (1 - g.e * sin phi) * (1 + g.e * sin phi) := by ring
      rw [this]; exact (mul_pos a1 a2).ne'
    have h4 : 1 - g.e ^ 2 * sin phi ^ 2 ≠ 0 := by rwa [← mul_pow]
    have htn := ht.ne'
    have := a1.ne'
    have := a2.ne'
    have := hc.ne'
    rw [mul_pow g.e]
    generalize tan (phi / 2 + π / 4) = t at htn ⊢
    field_simp
    rw [show cos phi ^ 2 = 1 - sin phi ^ 2 by linarith [sin_sq_add_cos_sq phi]]
    ring
  have val : gchi g phi = 2 * arctan (W phi) - π / 2 := by rw [formula]
  refine ⟨?_, ?_⟩
  · have a := arctan_pos.mpr hWp
    have b := arctan_lt_pi_div_two (W phi)
    rw [val, abs_lt]
    constructor <;> linarith
  · have d := ((dW.arctan).const_mul 2).sub_const (π / 2)
    rw [← formula] at d
    refine d.congr_deriv ?_
    have hcos2 : cos (gchi g phi) = 2 * W phi / (1 + W phi ^ 2) := by
      rw [val, cos_sub_pi_div_two, sin_two_mul, sin_arctan, cos_arctan]
      have h5 : √(1 + W phi ^ 2) ^ 2 = 1 + W phi ^ 2 := sq_sqrt (by positivity)
      have h6 : 0 < √(1 + W phi ^ 2) := by positivity
      rw [show 2 * (W phi / √(1 + W phi ^ 2)) * (1 / √(1 + W phi ^ 2)) = 2 * W phi / √(1 + W phi ^ 2) ^ 2 by
        field_simp, h5]
    rw [hcos2]
    ring

end FlatJ5

open FlatJ5

noncomputable def Sterea.flatX (o : Sterea ℝ) (lam phi : ℝ) : ℝ := ((Sterea.forward o lam phi).toOption.getD (0, 0)).1
noncomputable def Sterea.flatY (o : Sterea ℝ) (lam phi : ℝ) : ℝ := ((Sterea.forward o lam phi).toOption.getD (0, 0)).2

/-- **`sterea` is conformal on the ellipsoid, exactly.** `χ` is the latitude on the sphere of Gauss, `D = 1 + cos z`
on that sphere, and the point scale is `k0 r2 / D * c cos χ √(1 - e² sin² φ) / cos φ`: the parallel arc is `k` times
the radius of the parallel and the meridian arc `k` times the radius of curvature of the meridian. -/
theorem Sterea.flat_conformal (o : Sterea ℝ) (χ₀ : ℝ) (hb : o.Built χ₀) (lam phi : ℝ) (hp : |phi| < π / 2)
    (hD : 0 < 1 + sin χ₀ * sin (Gauss.forward o.gauss 0 phi).2 +
      cos χ₀ * cos (Gauss.forward o.gauss 0 phi).2 * cos (o.gauss.c * lam)) :
    ∃ ux uy vx vy k : ℝ,
      HasDerivAt (fun l => Sterea.flatX o l phi) ux lam ∧ HasDerivAt (fun l => Sterea.flatY o l phi) uy lam ∧
      HasDerivAt (fun p => Sterea.flatX o lam p) vx phi ∧ HasDerivAt (fun p => Sterea.flatY o lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      k = o.k0 * o.r2 / (1 + sin χ₀ * sin (Gauss.forward o.gauss 0 phi).2 +
          cos χ₀ * cos (Gauss.forward o.gauss 0 phi).2 * cos (o.gauss.c * lam)) *
        (o.gauss.c * cos (Gauss.forward o.gauss 0 phi).2) * (√(1 - (o.gauss.e * sin phi) ^ 2) / cos phi) ∧
      √(ux ^ 2 + uy ^ 2) = k * (cos phi / √(1 - (o.gauss.e * sin phi) ^ 2)) ∧
      √(vx ^ 2 + vy ^ 2) * (√(1 - (o.gauss.e * sin phi) ^ 2) ^ 3 / (1 - o.gauss.e ^ 2)) = k := by
  obtain ⟨hχ, dχ⟩ := hasDerivAt_gchi o.gauss hb.k hb.ratexp hb.e0 hb.e1 phi hp
  have g2 : ∀ p, (Gauss.forward o.gauss 0 p).2 = gchi o.gauss p := fun p => rfl
  simp only [g2] at hD ⊢
  have hs : o.sinc0 ^ 2 + o.cosc0 ^ 2 = 1 := by rw [hb.sinc0, hb.cosc0]; exact sin_sq_add_cos_sq _
  rw [← hb.sinc0, ← hb.cosc0] at hD ⊢
  have hA : 0 < o.k0 * o.r2 := mul_pos hb.k0 hb.r2
  have hc := cos_pos' hp
  have hcχ := cos_pos' hχ
  have hes := abs_lt.mp (Gen.projmath.e_sin_lt hb.e0 hb.e1 phi)
  have he1 : 0 < 1 - o.gauss.e ^ 2 := by nlinarith [hb.e0, hb.e1]
  have hW : 0 < 1 - (o.gauss.e * sin phi) ^ 2 := by nlinarith
  have hgc := hb.c
  have formula : ∀ l p, 1 + o.sinc0 * sin (gchi o.gauss p) +
        o.cosc0 * cos (gchi o.gauss p) * cos (o.gauss.c * l) ≠ 0 →
      Sterea.flatX o l p = o.k0 * o.r2 / (1 + o.sinc0 * sin (gchi o.gauss p) +
          o.cosc0 * cos (gchi o.gauss p) * cos (o.gauss.c * l)) * cos (gchi o.gauss p) * sin (o.gauss.c * l) ∧
      Sterea.flatY o l p = o.k0 * o.r2 / (1 + o.sinc0 * sin (gchi o.gauss p) +
          o.cosc0 * cos (gchi o.gauss p) * cos (o.gauss.c * l)) *
        (o.cosc0 * sin (gchi o.gauss p) - o.sinc0 * cos (gchi o.gauss p) * cos (o.gauss.c * l)) := by
    intro l p h
    have e : Sterea.forward o l p = .ok (o.k0 * o.r2 / (1 + o.sinc0 * sin (gchi o.gauss p) +
          o.cosc0 * cos (gchi o.gauss p) * cos (o.gauss.c * l)) * cos (gchi o.gauss p) * sin (o.gauss.c * l),
        o.k0 * o.r2 / (1 + o.sinc0 * sin (gchi o.gauss p) +
          o.cosc0 * cos (gchi o.gauss p) * cos (o.gauss.c * l)) *
        (o.cosc0 * sin (gchi o.gauss p) - o.sinc0 * cos (gchi o.gauss p) * cos (o.gauss.c * l))) := by
      have g1 : Gauss.forward o.gauss l p = (o.gauss.c * l, gchi o.gauss p) := rfl
      unfold Sterea.forward
      simp only [g1]
      num_goal
      rw [ite_eq_right h]
    unfold Sterea.flatX Sterea.flatY
    rw [e]
    exact ⟨rfl, rfl⟩
  obtain ⟨ux, uy, vx, vy, a, b, c, d, dot, pos, nu, nv⟩ :=
    oblique_formula (o.k0 * o.r2) _ _ hs hA (o.gauss.c * lam) (gchi o.gauss phi) hχ hD
  have hl : HasDerivAt (fun l : ℝ => o.gauss.c * l) o.gauss.c lam := by
    simpa using (hasDerivAt_id lam).const_mul o.gauss.c
  have el : ∀ᶠ l in 𝓝 lam, 1 + o.sinc0 * sin (gchi o.gauss phi) +
      o.cosc0 * cos (gchi o.gauss phi) * cos (o.gauss.c * l) ≠ 0 := by
    have : Continuous fun l => 1 + o.sinc0 * sin (gchi o.gauss phi) +
        o.cosc0 * cos (gchi o.gauss phi) * cos (o.gauss.c * l) := by fun_prop
    exact (this.tendsto lam).eventually_ne hD.ne'
  have ep : ∀ᶠ p in 𝓝 phi, 1 + o.sinc0 * sin (gchi o.gauss p) +
      o.cosc0 * cos (gchi o.gauss p) * cos (o.gauss.c * lam) ≠ 0 := by
    have hg := dχ.continuousAt
    have : ContinuousAt (fun p => 1 + o.sinc0 * sin (gchi o.gauss p) +
        o.cosc0 * cos (gchi o.gauss p) * cos (o.gauss.c * lam)) phi :=
      (continuousAt_const.add (continuousAt_const.mul (continuous_sin.continuousAt.comp hg))).add
        ((continuousAt_const.mul (continuous_cos.continuousAt.comp hg)).mul continuousAt_const)
    exact this.eventually_ne hD.ne'
  set m := o.gauss.c * (1 - o.gauss.e ^ 2) / (cos phi * (1 - (o.gauss.e * sin phi) ^ 2)) with hm
  have mpos : 0 < m := div_pos (mul_pos hgc he1) (mul_pos hc hW)
  set K := o.k0 * o.r2 / (1 + o.sinc0 * sin (gchi o.gauss phi) +
    o.cosc0 * cos (gchi o.gauss phi) * cos (o.gauss.c * lam)) with hK
  have Kpos : 0 < K := div_pos hA hD
  have dp : 0 < cos (gchi o.gauss phi) * m := mul_pos hcχ mpos
  refine ⟨ux * o.gauss.c, uy * o.gauss.c, vx * (cos (gchi o.gauss phi) * m), vy * (cos (gchi o.gauss phi) * m), _,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · refine (a.comp lam hl).congr_of_eventuallyEq ?_
    filter_upwards [el] with l h using (formula l phi h).1
  · refine (b.comp lam hl).congr_of_eventuallyEq ?_
    filter_upwards [el] with l h using (formula l phi h).2
  · refine (c.comp phi dχ).congr_of_eventuallyEq ?_
    filter_upwards [ep] with p h using (formula lam p h).1
  · refine (d.comp phi dχ).congr_of_eventuallyEq ?_
    filter_upwards [ep] with p h using (formula lam p h).2
  · linear_combination (o.gauss.c * (cos (gchi o.gauss phi) * m)) * dot
  · have := mul_pos (mul_pos hgc dp) pos
    nlinarith
  · have hsq : 0 < √(1 - (o.gauss.e * sin phi) ^ 2) := sqrt_pos.mpr hW
    rw [show (ux * o.gauss.c) ^ 2 + (uy * o.gauss.c) ^ 2 = (K * cos (gchi o.gauss phi) * o.gauss.c) ^ 2 by
      linear_combination (o.gauss.c ^ 2) * nu, sqrt_sq (mul_pos (mul_pos Kpos hcχ) hgc).le]
    have h7 : √(1 - o.gauss.e ^ 2 * sin phi ^ 2) ≠ 0 := by rw [← mul_pow]; exact hsq.ne'
    have := hsq.ne'
    have := hc.ne'
    field_simp
  · have hsq : 0 < √(1 - (o.gauss.e * sin phi) ^ 2) := sqrt_pos.mpr hW
    rw [show (vx * (cos (gchi o.gauss phi) * m)) ^ 2 + (vy * (cos (gchi o.gauss phi) * m)) ^ 2 =
        (K * (cos (gchi o.gauss phi) * m)) ^ 2 by
      linear_combination ((cos (gchi o.gauss phi) * m) ^ 2) * nv, sqrt_sq (mul_pos Kpos dp).le]
    have h3 : √(1 - (o.gauss.e * sin phi) ^ 2) ^ 3 =
        √(1 - (o.gauss.e * sin phi) ^ 2) * (1 - (o.gauss.e * sin phi) ^ 2) := by
      rw [pow_succ, sq_sqrt hW.le, mul_comm]
    rw [h3, hm]
    have h4 := hW.ne'
    have h5 := he1.ne'
    have h6 := hc.ne'
    generalize √(1 - (o.gauss.e * sin phi) ^ 2) = s
    generalize (o.gauss.e * sin phi) ^ 2 = z at h4 ⊢
    field_simp

end ProjModel.Gen.projections.sterea
