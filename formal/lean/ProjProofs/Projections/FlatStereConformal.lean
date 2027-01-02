import ProjProofs.Projections.Stere

/-! # `stere` on the sphere: conformality and point scale of the oblique aspect -/

namespace ProjModel.Gen.projections.stere

open Real LemmasB Filter Topology

namespace FlatJ5

noncomputable def sx (o : Stere ℝ) (lam phi : ℝ) : ℝ := ((Stere.forward_sphere o lam phi).toOption.getD (0, 0)).1
noncomputable def sy (o : Stere ℝ) (lam phi : ℝ) : ℝ := ((Stere.forward_sphere o lam phi).toOption.getD (0, 0)).2

/-- `u`, `v` are the images of the parallel and of the meridian directions of a conformal map of point scale `k`. -/
def Conformal (f g : ℝ → ℝ → ℝ) (lam phi k : ℝ) : Prop :=
  ∃ ux uy vx vy : ℝ,
    HasDerivAt (fun l => f l phi) ux lam ∧ HasDerivAt (fun l => g l phi) uy lam ∧
    HasDerivAt (fun p => f lam p) vx phi ∧ HasDerivAt (fun p => g lam p) vy phi ∧
    ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
    ux ^ 2 + uy ^ 2 = (k * cos phi) ^ 2 ∧ vx ^ 2 + vy ^ 2 = k ^ 2

/-- The oblique formula, with `s`, `c` the sine and cosine of the latitude of the origin. -/
theorem oblique_formula (A s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (hA : 0 < A) (lam phi : ℝ) (hp : |phi| < π / 2)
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

theorem forward_oblique (o : Stere ℝ) (hm : o.mode = .Oblique) (lam phi : ℝ)
    (h : EPS10 < 1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam) :
    sx o lam phi = o.akm1 / (1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam) * cos phi * sin lam ∧
    sy o lam phi = o.akm1 / (1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam) *
      (o.cosph0 * sin phi - o.sinph0 * cos phi * cos lam) := by
  have e : Stere.forward_sphere o lam phi =
      .ok (o.akm1 / (1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam) * cos phi * sin lam,
        o.akm1 / (1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam) *
          (o.cosph0 * sin phi - o.sinph0 * cos phi * cos lam)) := by
    unfold Stere.forward_sphere
    simp only [hm]
    num_goal
    rw [ite_eq_right (not_le.mpr h)]
  unfold sx sy
  rw [e]
  exact ⟨rfl, rfl⟩

end FlatJ5

open FlatJ5

/-- **The oblique stereographic on the sphere is conformal**, with point scale `akm1 / (1 + cos z)`, `z` the angular
distance to the origin. -/
theorem Stere.flat_oblique_conformal (o : Stere ℝ) (hm : o.mode = .Oblique) (hs : o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1)
    (hk : 0 < o.akm1) (lam phi : ℝ) (hp : |phi| < π / 2)
    (h : EPS10 < 1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam) :
    Conformal (sx o) (sy o) lam phi (o.akm1 / (1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam)) := by
  have hD : 0 < 1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos lam := lt_trans eps_pos h
  obtain ⟨ux, uy, vx, vy, a, b, c, d, rest⟩ := oblique_formula o.akm1 _ _ hs hk lam phi hp hD
  have hl : ∀ᶠ l in 𝓝 lam, EPS10 < 1 + o.sinph0 * sin phi + o.cosph0 * cos phi * cos l :=
    (continuous_const.add (continuous_const.mul continuous_cos)).tendsto lam |>.eventually (lt_mem_nhds h)
  have hq : ∀ᶠ p in 𝓝 phi, EPS10 < 1 + o.sinph0 * sin p + o.cosph0 * cos p * cos lam :=
    ((continuous_const.add (continuous_const.mul continuous_sin)).add
      ((continuous_const.mul continuous_cos).mul continuous_const)).tendsto phi |>.eventually (lt_mem_nhds h)
  refine ⟨ux, uy, vx, vy, ?_, ?_, ?_, ?_, rest⟩
  · refine a.congr_of_eventuallyEq ?_
    filter_upwards [hl] with l h' using (forward_oblique o hm l phi h').1
  · refine b.congr_of_eventuallyEq ?_
    filter_upwards [hl] with l h' using (forward_oblique o hm l phi h').2
  · refine c.congr_of_eventuallyEq ?_
    filter_upwards [hq] with p h' using (forward_oblique o hm lam p h').1
  · refine d.congr_of_eventuallyEq ?_
    filter_upwards [hq] with p h' using (forward_oblique o hm lam p h').2

end ProjModel.Gen.projections.stere
