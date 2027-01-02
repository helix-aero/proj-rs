import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.projections.laea.s01

/-! # `laea` on the sphere: the generated forward step preserves areas in all four aspects

On the sphere of radius 1 the area element is `cos φ`: it is the Jacobian determinant of the forward step. -/

namespace ProjModel.Gen.projections.laea

open Real LemmasB Filter Topology

noncomputable def Laea.flatX (o : Laea ℝ) (lam phi : ℝ) : ℝ := ((Laea.forward_sphere o lam phi).toOption.getD (0, 0)).1
noncomputable def Laea.flatY (o : Laea ℝ) (lam phi : ℝ) : ℝ := ((Laea.forward_sphere o lam phi).toOption.getD (0, 0)).2

namespace FlatJ5

/-- The four derivatives of `f, g` at `(lam, phi)`, with Jacobian determinant `j`. -/
def Jacobian (f g : ℝ → ℝ → ℝ) (lam phi j : ℝ) : Prop :=
  ∃ xl yl xp yp : ℝ,
    HasDerivAt (fun l => f l phi) xl lam ∧ HasDerivAt (fun l => g l phi) yl lam ∧
    HasDerivAt (fun p => f lam p) xp phi ∧ HasDerivAt (fun p => g lam p) yp phi ∧ xl * yp - yl * xp = j

theorem oblique_formula (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (lam phi : ℝ)
    (hD : 0 < 1 + s * sin phi + c * cos phi * cos lam) :
    Jacobian (fun l p => √(2 / (1 + s * sin p + c * cos p * cos l)) * cos p * sin l)
      (fun l p => √(2 / (1 + s * sin p + c * cos p * cos l)) * (c * sin p - s * cos p * cos l)) lam phi (cos phi) := by
  have hsp := sin_sq_add_cos_sq phi
  have hsl := sin_sq_add_cos_sq lam
  have dDl : HasDerivAt (fun l => 1 + s * sin phi + c * cos phi * cos l) (c * cos phi * -sin lam) lam :=
    ((hasDerivAt_cos lam).const_mul (c * cos phi)).const_add _
  have dDp : HasDerivAt (fun p => 1 + s * sin p + c * cos p * cos lam)
      (s * cos phi + c * -sin phi * cos lam) phi :=
    (((hasDerivAt_sin phi).const_mul s).const_add 1).add (((hasDerivAt_cos phi).const_mul c).mul_const (cos lam))
  have h2D : 0 < 2 / (1 + s * sin phi + c * cos phi * cos lam) := by positivity
  have kl := ((hasDerivAt_const lam (2 : ℝ)).div dDl hD.ne').sqrt h2D.ne'
  have kp := ((hasDerivAt_const phi (2 : ℝ)).div dDp hD.ne').sqrt h2D.ne'
  simp only [Pi.div_apply, zero_mul, zero_sub] at kl kp
  have a := (kl.mul_const (cos phi)).mul (hasDerivAt_sin lam)
  have b := kl.mul ((((hasDerivAt_cos lam).const_mul (s * cos phi)).const_sub (c * sin phi)))
  have cc := (kp.mul (hasDerivAt_cos phi)).mul_const (sin lam)
  have d := kp.mul (((hasDerivAt_sin phi).const_mul c).sub
    (((hasDerivAt_cos phi).const_mul s).mul_const (cos lam)))
  simp only [Pi.sub_apply] at a b cc d
  refine ⟨_, _, _, _, a, b, cc, d, ?_⟩
  set D := 1 + s * sin phi + c * cos phi * cos lam with hDdef
  set k := √(2 / D) with hk
  have hk2 : k ^ 2 = 2 / D := sq_sqrt h2D.le
  have hk0 : 0 < k := sqrt_pos.mpr h2D
  -- the derivative of `k` is `-k D' / (2 D)`
  have fk : ∀ D' : ℝ, -(2 * D') / D ^ 2 / (2 * k) = -(k * D') / (2 * D) := by
    intro D'
    have e : (2 : ℝ) = k ^ 2 * D := by rw [hk2]; field_simp
    have h1 := hk0.ne'
    have h2 := hD.ne'
    conv_lhs => rw [show -(2 * D') = -(k ^ 2 * D * D') by rw [← e]]
    field_simp
  rw [fk, fk]
  have J0 : cos phi * cos lam * (c * cos phi - s * -sin phi * cos lam) -
      s * cos phi * sin lam * (-sin phi * sin lam) = cos phi * (s * sin phi + c * cos phi * cos lam) := by
    linear_combination (s * cos phi * sin phi) * hsl
  have I1 : cos phi * sin lam * (c * cos phi - s * -sin phi * cos lam) -
      (-sin phi * sin lam) * (c * sin phi - s * cos phi * cos lam) = c * sin lam := by
    linear_combination (c * sin lam) * hsp
  have I2 : cos phi * cos lam * (c * sin phi - s * cos phi * cos lam) -
      cos phi * sin lam * (-(s * cos phi * -sin lam)) = c * cos phi * sin phi * cos lam - s * cos phi ^ 2 := by
    linear_combination (-s * cos phi ^ 2) * hsl
  have X : (c * cos phi * -sin lam) * (c * sin lam) +
      (s * cos phi + c * -sin phi * cos lam) * (c * cos phi * sin phi * cos lam - s * cos phi ^ 2) =
      -(cos phi * (1 - (s * sin phi + c * cos phi * cos lam) ^ 2)) := by
    linear_combination (-(cos phi * c ^ 2)) * hsl + (-(cos phi * c ^ 2 * cos lam ^ 2) - cos phi * s ^ 2) * hsp +
      (-cos phi) * hsc
  have hz : s * sin phi + c * cos phi * cos lam = D - 1 := by rw [hDdef]; ring
  rw [hz] at J0 X
  have expand : ∀ kl kp : ℝ,
      (kl * cos phi * sin lam + k * cos phi * cos lam) *
        (kp * (c * sin phi - s * cos phi * cos lam) + k * (c * cos phi - s * -sin phi * cos lam)) -
      (kl * (c * sin phi - s * cos phi * cos lam) + k * -(s * cos phi * -sin lam)) *
        ((kp * cos phi + k * -sin phi) * sin lam) =
      k ^ 2 * (cos phi * cos lam * (c * cos phi - s * -sin phi * cos lam) -
          s * cos phi * sin lam * (-sin phi * sin lam)) +
        kl * k * (cos phi * sin lam * (c * cos phi - s * -sin phi * cos lam) -
          (-sin phi * sin lam) * (c * sin phi - s * cos phi * cos lam)) +
        kp * k * (cos phi * cos lam * (c * sin phi - s * cos phi * cos lam) -
          cos phi * sin lam * (-(s * cos phi * -sin lam))) := fun kl kp => by ring
  rw [expand, J0, I1, I2]
  have h2 := hD.ne'
  have : k ^ 2 * (cos phi * (D - 1)) + -(k * (c * cos phi * -sin lam)) / (2 * D) * k * (c * sin lam) +
      -(k * (s * cos phi + c * -sin phi * cos lam)) / (2 * D) * k *
        (c * cos phi * sin phi * cos lam - s * cos phi ^ 2) =
      k ^ 2 * (cos phi * (D - 1) - ((c * cos phi * -sin lam) * (c * sin lam) +
        (s * cos phi + c * -sin phi * cos lam) * (c * cos phi * sin phi * cos lam - s * cos phi ^ 2)) / (2 * D)) := by
    ring
  rw [this, X, hk2]
  field_simp
  ring

theorem forward_oblique (o : Laea ℝ) (hm : o.mode = .Oblique) (lam phi : ℝ)
    (h : EPS10 < 1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos lam) :
    Laea.flatX o lam phi = √(2 / (1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos lam)) * cos phi * sin lam ∧
    Laea.flatY o lam phi = √(2 / (1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos lam)) *
      (o.cosb1 * sin phi - o.sinb1 * cos phi * cos lam) := by
  have e : Laea.forward_sphere o lam phi =
      .ok (√(2 / (1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos lam)) * cos phi * sin lam,
        √(2 / (1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos lam)) *
          (o.cosb1 * sin phi - o.sinb1 * cos phi * cos lam)) := by
    unfold Laea.forward_sphere
    simp only [hm]
    num_goal
    try simp only [reduceCtorEq, ite_false, show (2.0 : ℝ) = 2 by norm_num]
    rw [ite_eq_right (not_le.mpr h)]
  unfold Laea.flatX Laea.flatY
  rw [e]
  exact ⟨rfl, rfl⟩

end FlatJ5

open FlatJ5

/-- **Oblique aspect on the sphere: equal-area**, away from the antipode of the origin. -/
theorem Laea.flat_oblique_equal_area (o : Laea ℝ) (hm : o.mode = .Oblique) (hs : o.sinb1 ^ 2 + o.cosb1 ^ 2 = 1)
    (lam phi : ℝ) (h : EPS10 < 1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos lam) :
    Jacobian (Laea.flatX o) (Laea.flatY o) lam phi (cos phi) := by
  have hD : 0 < 1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos lam :=
    lt_trans (by show (0 : ℝ) < 1.0e-10; norm_num) h
  obtain ⟨xl, yl, xp, yp, a, b, c, d, j⟩ := oblique_formula _ _ hs lam phi hD
  have hl : ∀ᶠ l in 𝓝 lam, EPS10 < 1 + o.sinb1 * sin phi + o.cosb1 * cos phi * cos l :=
    (continuous_const.add (continuous_const.mul continuous_cos)).tendsto lam |>.eventually (lt_mem_nhds h)
  have hq : ∀ᶠ p in 𝓝 phi, EPS10 < 1 + o.sinb1 * sin p + o.cosb1 * cos p * cos lam :=
    ((continuous_const.add (continuous_const.mul continuous_sin)).add
      ((continuous_const.mul continuous_cos).mul continuous_const)).tendsto phi |>.eventually (lt_mem_nhds h)
  refine ⟨xl, yl, xp, yp, ?_, ?_, ?_, ?_, j⟩
  · refine a.congr_of_eventuallyEq ?_
    filter_upwards [hl] with l h' using (forward_oblique o hm l phi h').1
  · refine b.congr_of_eventuallyEq ?_
    filter_upwards [hl] with l h' using (forward_oblique o hm l phi h').2
  · refine c.congr_of_eventuallyEq ?_
    filter_upwards [hq] with p h' using (forward_oblique o hm lam p h').1
  · refine d.congr_of_eventuallyEq ?_
    filter_upwards [hq] with p h' using (forward_oblique o hm lam p h').2

/-- **Equatorial aspect on the sphere: equal-area**, away from the antipode of the origin. -/
theorem Laea.flat_equator_equal_area (o : Laea ℝ) (hm : o.mode = .Equator) (lam phi : ℝ)
    (h : EPS10 < 1 + cos phi * cos lam) : Jacobian (Laea.flatX o) (Laea.flatY o) lam phi (cos phi) := by
  have fwd : ∀ l p, EPS10 < 1 + cos p * cos l →
      Laea.flatX o l p = √(2 / (1 + 0 * sin p + 1 * cos p * cos l)) * cos p * sin l ∧
      Laea.flatY o l p = √(2 / (1 + 0 * sin p + 1 * cos p * cos l)) * (1 * sin p - 0 * cos p * cos l) := by
    intro l p h'
    have e : Laea.forward_sphere o l p =
        .ok (√(2 / (1 + cos p * cos l)) * cos p * sin l, √(2 / (1 + cos p * cos l)) * sin p) := by
      unfold Laea.forward_sphere
      simp only [hm]
      num_goal
      try simp only [ite_true, show (2.0 : ℝ) = 2 by norm_num, show (1.0 : ℝ) = 1 by norm_num]
      rw [ite_eq_right (not_le.mpr h')]
    unfold Laea.flatX Laea.flatY
    rw [e]
    simp only [zero_mul, add_zero, one_mul, sub_zero]
    exact ⟨rfl, rfl⟩
  have hD : 0 < 1 + 0 * sin phi + 1 * cos phi * cos lam := by
    simp only [zero_mul, add_zero, one_mul]
    exact lt_trans (by show (0 : ℝ) < 1.0e-10; norm_num) h
  obtain ⟨xl, yl, xp, yp, a, b, c, d, j⟩ := oblique_formula 0 1 (by norm_num) lam phi hD
  have hl : ∀ᶠ l in 𝓝 lam, EPS10 < 1 + cos phi * cos l :=
    (continuous_const.add (continuous_const.mul continuous_cos)).tendsto lam |>.eventually (lt_mem_nhds h)
  have hq : ∀ᶠ p in 𝓝 phi, EPS10 < 1 + cos p * cos lam :=
    (continuous_const.add (continuous_cos.mul continuous_const)).tendsto phi |>.eventually (lt_mem_nhds h)
  refine ⟨xl, yl, xp, yp, ?_, ?_, ?_, ?_, j⟩
  · refine a.congr_of_eventuallyEq ?_
    filter_upwards [hl] with l h' using (fwd l phi h').1
  · refine b.congr_of_eventuallyEq ?_
    filter_upwards [hl] with l h' using (fwd l phi h').2
  · refine c.congr_of_eventuallyEq ?_
    filter_upwards [hq] with p h' using (fwd lam p h').1
  · refine d.congr_of_eventuallyEq ?_
    filter_upwards [hq] with p h' using (fwd lam p h').2

/-- **Polar aspects on the sphere: equal-area**, away from the pole opposite to the origin. -/
theorem Laea.flat_polar_equal_area (o : Laea ℝ) (hm : o.mode = .North ∨ o.mode = .South) (lam phi : ℝ)
    (h : EPS10 < |phi + o.phi0|) : Jacobian (Laea.flatX o) (Laea.flatY o) lam phi (cos phi) := by
  have hsl := sin_sq_add_cos_sq lam
  have hh : HasDerivAt (fun p : ℝ => π / 4 - p * (1 / 2)) (-(1 / 2)) phi := by
    simpa using ((hasDerivAt_id phi).mul_const (1 / 2 : ℝ)).const_sub (π / 4)
  have two : 2 * sin (π / 4 - phi * (1 / 2)) * cos (π / 4 - phi * (1 / 2)) = cos phi := by
    rw [← sin_two_mul, ← sin_pi_div_two_sub]; congr 1; ring
  have hev : ∀ᶠ p in 𝓝 phi, EPS10 < |p + o.phi0| :=
    (continuous_abs.comp (continuous_id.add continuous_const)).tendsto phi |>.eventually (lt_mem_nhds h)
  rcases hm with hm | hm
  · have fwd : ∀ l p, EPS10 < |p + o.phi0| →
        Laea.flatX o l p = 2 * sin (π / 4 - p * (1 / 2)) * sin l ∧
        Laea.flatY o l p = 2 * sin (π / 4 - p * (1 / 2)) * -cos l := by
      intro l p h'
      have e : Laea.forward_sphere o l p =
          .ok (2 * sin (π / 4 - p * (1 / 2)) * sin l, 2 * sin (π / 4 - p * (1 / 2)) * -cos l) := by
        unfold Laea.forward_sphere
        simp only [hm]
        num_goal
        try simp only [ite_true, reduceCtorEq, ite_false, fracPi4_real, show (2.0 : ℝ) = 2 by norm_num,
          show (0.5 : ℝ) = 1 / 2 by norm_num]
        rw [ite_eq_right (not_lt.mpr h'.le)]
      unfold Laea.flatX Laea.flatY
      rw [e]
      exact ⟨rfl, rfl⟩
    have hr := (hh.sin).const_mul 2
    refine ⟨2 * sin (π / 4 - phi * (1 / 2)) * cos lam, 2 * sin (π / 4 - phi * (1 / 2)) * sin lam,
      2 * (cos (π / 4 - phi * (1 / 2)) * -(1 / 2)) * sin lam,
      2 * (cos (π / 4 - phi * (1 / 2)) * -(1 / 2)) * -cos lam, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (fun l => Laea.flatX o l phi) = fun l => 2 * sin (π / 4 - phi * (1 / 2)) * sin l from
        funext fun l => (fwd l phi h).1]
      exact (hasDerivAt_sin lam).const_mul _
    · rw [show (fun l => Laea.flatY o l phi) = fun l => 2 * sin (π / 4 - phi * (1 / 2)) * -cos l from
        funext fun l => (fwd l phi h).2]
      exact (((hasDerivAt_cos lam).neg).const_mul _).congr_deriv (by ring)
    · refine (hr.mul_const (sin lam)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp using (fwd lam p hp).1
    · refine (hr.mul_const (-cos lam)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp using (fwd lam p hp).2
    · linear_combination (2 * sin (π / 4 - phi * (1 / 2)) * cos (π / 4 - phi * (1 / 2))) * hsl + two
  · have fwd : ∀ l p, EPS10 < |p + o.phi0| →
        Laea.flatX o l p = 2 * cos (π / 4 - p * (1 / 2)) * sin l ∧
        Laea.flatY o l p = 2 * cos (π / 4 - p * (1 / 2)) * cos l := by
      intro l p h'
      have e : Laea.forward_sphere o l p =
          .ok (2 * cos (π / 4 - p * (1 / 2)) * sin l, 2 * cos (π / 4 - p * (1 / 2)) * cos l) := by
        unfold Laea.forward_sphere
        simp only [hm]
        num_goal
        try simp only [ite_true, reduceCtorEq, ite_false, fracPi4_real, show (2.0 : ℝ) = 2 by norm_num,
          show (0.5 : ℝ) = 1 / 2 by norm_num]
        rw [ite_eq_right (not_lt.mpr h'.le)]
      unfold Laea.flatX Laea.flatY
      rw [e]
      exact ⟨rfl, rfl⟩
    have hr := (hh.cos).const_mul 2
    refine ⟨2 * cos (π / 4 - phi * (1 / 2)) * cos lam, -(2 * cos (π / 4 - phi * (1 / 2)) * sin lam),
      2 * (-sin (π / 4 - phi * (1 / 2)) * -(1 / 2)) * sin lam,
      2 * (-sin (π / 4 - phi * (1 / 2)) * -(1 / 2)) * cos lam, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (fun l => Laea.flatX o l phi) = fun l => 2 * cos (π / 4 - phi * (1 / 2)) * sin l from
        funext fun l => (fwd l phi h).1]
      exact (hasDerivAt_sin lam).const_mul _
    · rw [show (fun l => Laea.flatY o l phi) = fun l => 2 * cos (π / 4 - phi * (1 / 2)) * cos l from
        funext fun l => (fwd l phi h).2]
      exact ((hasDerivAt_cos lam).const_mul _).congr_deriv (by ring)
    · refine (hr.mul_const (sin lam)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp using (fwd lam p hp).1
    · refine (hr.mul_const (cos lam)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp using (fwd lam p hp).2
    · linear_combination (2 * sin (π / 4 - phi * (1 / 2)) * cos (π / 4 - phi * (1 / 2))) * hsl + two

end ProjModel.Gen.projections.laea
