import ProjProofs.LemmasB
import ProjModel.Gen.projections.bonne.s01

/-! # `bonne`: the Bonne projection -/

namespace ProjModel.Gen.projections.bonne

open Real LemmasB

theorem eps_pos : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num

/-- The radius of the parallel of `phi`, and the length of its degree over the one at the equator. -/
noncomputable def Bonne.radius (o : Bonne ℝ) (phi : ℝ) : ℝ :=
  match o.meridian with
  | some m => o.am1 + o.m1 - Gen.projmath.Meridian.forward m phi
  | none => o.am1 + o.phi1 - phi

noncomputable def Bonne.parallel (o : Bonne ℝ) (phi : ℝ) : ℝ :=
  match o.meridian with
  | some _ => cos phi / √(1 - o.es * sin phi * sin phi)
  | none => cos phi

/-- The latitude `inverse` reads from that of the forward: the identity on the sphere. -/
noncomputable def Bonne.lat (o : Bonne ℝ) (phi : ℝ) : ℝ :=
  match o.meridian with
  | some m => Gen.projmath.Meridian.inverse m (o.am1 + o.m1 - (o.am1 + o.m1 - Gen.projmath.Meridian.forward m phi))
  | none => phi

/-- Both hemispheres, sphere and ellipsoid: on the side of the apex, the latitude comes back through the meridian series
alone, and the longitude is right but for the ratio of the parallels at the two latitudes. -/
theorem Bonne.back (self : Bonne ℝ) (lam phi x y : ℝ) (side : 0 < self.radius phi * self.phi1)
    (far : EPS10 < |self.radius phi|) (h1 : -π < lam * self.parallel phi / self.radius phi)
    (h2 : lam * self.parallel phi / self.radius phi ≤ π) (hp : |self.lat phi| < π / 2 - EPS10)
    (hes : self.es < 1) (hes0 : 0 ≤ self.es) (ok : Bonne.forward self lam phi = .ok (x, y)) :
    Bonne.inverse self x y = .ok (lam * self.parallel phi / self.parallel (self.lat phi), self.lat phi) := by
  have hE := eps_pos
  have hr0 : self.radius phi ≠ 0 := left_ne_zero_of_mul side.ne'
  have hp1 : self.phi1 ≠ 0 := right_ne_zero_of_mul side.ne'
  have hcl := cos_pos' (show |self.lat phi| < π / 2 by linarith)
  have hd : ∀ t : ℝ, 0 < √(1 - self.es * sin t * sin t) := by
    intro t
    apply sqrt_pos.mpr
    nlinarith [sin_sq_le_one t, sq_nonneg (sin t)]
  obtain ⟨hx, hy⟩ : self.radius phi * sin (lam * self.parallel phi / self.radius phi) = x ∧
      self.am1 - self.radius phi * cos (lam * self.parallel phi / self.radius phi) = y := by
    unfold Bonne.forward at ok
    unfold Bonne.radius Bonne.parallel at *
    cases hm : self.meridian with
    | none =>
      simp only [hm] at ok far hr0 ⊢
      num_at ok
      simp only [ite_eq_right (not_le.mpr far), Option.isSome_none, Bool.false_eq_true, ite_false, Except.ok.injEq,
        Prod.mk.injEq] at ok
      exact ok
    | some m =>
      simp only [hm] at ok far hr0 ⊢
      num_at ok
      simp only [ite_eq_right (not_le.mpr far), Option.isSome_some, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok
      have hs := hd phi
      rw [show lam * (cos phi / √(1 - self.es * sin phi * sin phi)) /
        (self.am1 + self.m1 - Gen.projmath.Meridian.forward m phi) =
        cos phi * lam / ((self.am1 + self.m1 - Gen.projmath.Meridian.forward m phi) *
          √(1 - self.es * sin phi * sin phi)) by field_simp]
      exact ok
  have hy' : self.am1 - y = self.radius phi * cos (lam * self.parallel phi / self.radius phi) := by rw [← hy]; ring
  set θ := lam * self.parallel phi / self.radius phi with hθ
  obtain ⟨neg, pos⟩ := cone_back side h1 h2
  -- radius and angle, with the sign of `phi1`
  have hrh : (if self.phi1 < 0 then -|√(x ^ 2 + (self.am1 - y) ^ 2)| else |√(x ^ 2 + (self.am1 - y) ^ 2)|) =
      self.radius phi := by
    rw [hy', ← hx, abs_of_nonneg (sqrt_nonneg _)]
    split
    · rename_i h; rw [(neg h).1, neg_neg]
    · rename_i h; exact (pos (lt_of_le_of_ne (not_lt.mp h) hp1.symm)).1
  have hang : (if 0 < self.phi1 then Complex.arg ⟨self.am1 - y, x⟩ else Complex.arg ⟨-(self.am1 - y), -x⟩) = θ := by
    rw [hy', ← hx]
    split
    · rename_i h; exact (pos h).2.2
    · rename_i h; exact (neg (lt_of_le_of_ne (not_lt.mp h) hp1)).2.2
  have hite : ∀ lm : ℝ, (if 0 < self.phi1 then lm * Complex.arg ⟨self.am1 - y, x⟩ else
      lm * Complex.arg ⟨-(self.am1 - y), -x⟩) = lm * θ := by
    intro lm; rw [← hang]; split <;> rfl
  have hlam : ∀ p : ℝ, 0 < p → self.radius phi / p * θ = lam * self.parallel phi / p := by
    intro p hp'; rw [hθ]; field_simp
  unfold Bonne.inverse
  num_goal
  simp only [ite_self]
  simp only [hrh]
  unfold Bonne.lat at hp hcl ⊢
  unfold Bonne.radius at hrh hlam ⊢
  cases hm : self.meridian with
  | none =>
    simp only [hm] at hp hcl hlam ⊢
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, sub_sub_cancel]
    rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_le.mpr (by linarith)), hite, hlam _ hcl]
    have : ∀ p, self.parallel p = cos p := by intro p; unfold Bonne.parallel; rw [hm]
    rw [this phi]
  | some m =>
    simp only [hm] at hp hcl hlam ⊢
    simp only [Option.isSome_some, ite_true]
    have hpar : ∀ p, self.parallel p = cos p / √(1 - self.es * sin p * sin p) := by
      intro p; unfold Bonne.parallel; rw [hm]
    generalize Gen.projmath.Meridian.inverse m _ = q at *
    have hs := hd q
    rw [ite_eq_left (by linarith), hite, hpar q]
    have := hlam (cos q / √(1 - self.es * sin q * sin q)) (by positivity)
    rw [← this]
    congr 3
    field_simp

/-- On the sphere the round trip is exact. -/
theorem Bonne.sphere_round_trip (self : Bonne ℝ) (hs : self.meridian = none) (hes : self.es = 0) (lam phi x y : ℝ)
    (side : 0 < (self.am1 + self.phi1 - phi) * self.phi1) (far : EPS10 < |self.am1 + self.phi1 - phi|)
    (h1 : -π < lam * cos phi / (self.am1 + self.phi1 - phi)) (h2 : lam * cos phi / (self.am1 + self.phi1 - phi) ≤ π)
    (hp : |phi| < π / 2 - EPS10) (ok : Bonne.forward self lam phi = .ok (x, y)) :
    Bonne.inverse self x y = .ok (lam, phi) := by
  have a : self.radius phi = self.am1 + self.phi1 - phi := by unfold Bonne.radius; rw [hs]
  have b : ∀ p, self.parallel p = cos p := by intro p; unfold Bonne.parallel; rw [hs]
  have c : self.lat phi = phi := by unfold Bonne.lat; rw [hs]
  have hc := cos_pos' (show |phi| < π / 2 by linarith [eps_pos])
  have := Bonne.back self lam phi x y (by rwa [a]) (by rwa [a]) (by rwa [a, b]) (by rwa [a, b]) (by rwa [c])
    (by rw [hes]; norm_num) hes.ge ok
  rw [this, b, c, b, mul_div_cancel_right₀ _ hc.ne']

end ProjModel.Gen.projections.bonne
