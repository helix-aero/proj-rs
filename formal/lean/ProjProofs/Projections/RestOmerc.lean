import ProjProofs.Projections.EllAOmerc

/-! # `omerc`: the two poles survive the round trip -/

namespace ProjModel.Gen.projections.omerc

open Real LemmasB ProjModel.LotC

/-- The pole ordinates are those of the angle `g` whose sine and cosine are stored. -/
structure Omerc.PolesE7 (o : Omerc ℝ) (g : ℝ) : Prop where
  sin : o.singam = sin g
  cos : o.cosgam = cos g
  north : o.v_pole_n = o.ar_b * log (tan (π / 4 - 1 / 2 * g))
  south : o.v_pole_s = o.ar_b * log (tan (π / 4 + 1 / 2 * g))

/-- Both poles, `s = 1` north and `s = -1` south, with or without rotation and offset `u_0`: what the forward answers,
the inverse sends back to latitude `s·π/2` (and longitude 0), when the centre line's angle `g` is under a right angle. -/
theorem Omerc.pole_round_tripE7 (self : Omerc ℝ) (g s lam x y : ℝ) (hb : self.Built) (hp : self.PolesE7 g)
    (hg : |g| < π / 2) (hs : s = 1 ∨ s = -1)
    (ok : Omerc.forward self lam (s * (π / 2)) = .ok (x, y)) :
    Omerc.inverse self x y = .ok (0, s * (π / 2)) := by
  obtain ⟨_, _, ha, hbr, _, _, hrot⟩ := hb
  obtain ⟨hsin, hcos, hn, hso⟩ := hp
  obtain ⟨l, u⟩ := abs_lt.mp hg
  have hc : 0 < Real.cos g := cos_pos' hg
  have hpi := pi_pos
  have hat : |s * (π / 2)| = π / 2 := by
    rcases hs with rfl | rfl <;> simp [abs_of_pos, hpi]
  have off : ¬ EPS < |(|s * (π / 2)| - π / 2)| := by
    rw [hat, sub_self, abs_zero]; show ¬ (1.0e-10 : ℝ) < 0; norm_num
  have ht : 0 < tan (π / 4 - 1 / 2 * (s * g)) := by
    refine tan_pos_of_pos_of_lt_pi_div_two ?_ ?_ <;> rcases hs with rfl | rfl <;> linarith
  have hv : (if 0 < s * (π / 2) then self.v_pole_n else self.v_pole_s) =
      self.ar_b * log (tan (π / 4 - 1 / 2 * (s * g))) := by
    rcases hs with rfl | rfl
    · rw [if_pos (by linarith), hn, one_mul]
    · rw [if_neg (by linarith), hso]; congr 3; ring
  unfold Omerc.forward at ok
  num_at ok
  rw [if_neg off] at ok
  simp only [hv] at ok
  have huv : (if self.no_rot = true then (x, y) else
      (y * self.cosrot + x * self.sinrot + self.u_0, x * self.cosrot - y * self.sinrot)) =
      (self.ar_b * (s * (π / 2)), self.ar_b * log (tan (π / 4 - 1 / 2 * (s * g)))) := by
    by_cases hnr : self.no_rot = true
    · simp only [hnr, ite_true, Except.ok.injEq] at ok ⊢
      rw [← ok]
    · simp only [hnr, ite_false, Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
      have hr := hrot (by simpa using hnr)
      rw [← ok.1, ← ok.2]
      constructor
      · linear_combination (self.ar_b * (s * (π / 2)) - self.u_0) * hr
      · linear_combination (self.ar_b * log (tan (π / 4 - 1 / 2 * (s * g)))) * hr
  have hqp : exp (-self.br_a * (self.ar_b * log (tan (π / 4 - 1 / 2 * (s * g))))) =
      (tan (π / 4 - 1 / 2 * (s * g)))⁻¹ := by
    rw [hbr, show -(1 / self.ar_b) * (self.ar_b * log (tan (π / 4 - 1 / 2 * (s * g)))) =
      -log (tan (π / 4 - 1 / 2 * (s * g))) by field_simp, exp_neg, exp_log ht]
  have hbu : self.br_a * (self.ar_b * (s * (π / 2))) = s * (π / 2) := by rw [hbr]; field_simp
  have hvp : Real.sin (s * (π / 2)) = s := by rcases hs with rfl | rfl <;> simp
  -- the half angle `θ` with `2θ = π/2 - s g`
  set θ := π / 4 - 1 / 2 * (s * g) with hθ
  have hsθ : 0 < Real.sin θ := by
    refine sin_pos_of_pos_of_lt_pi ?_ ?_ <;> rcases hs with rfl | rfl <;> simp only [hθ] <;> linarith
  have hcθ : 0 < Real.cos θ := by
    refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> rcases hs with rfl | rfl <;> simp only [hθ] <;> linarith
  have h2 : 2 * θ = π / 2 - s * g := by rw [hθ]; ring
  have hcg : Real.cos g = 2 * Real.sin θ * Real.cos θ := by
    rw [← sin_two_mul, h2, sin_pi_div_two_sub]
    rcases hs with rfl | rfl <;> simp
  have hsg : s * Real.sin g = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [← cos_two_mul', h2, cos_pi_div_two_sub]
    rcases hs with rfl | rfl <;> simp
  have h1 := sin_sq_add_cos_sq θ
  have hup : (s * Real.cos g + 1 / 2 * ((tan θ)⁻¹ - 1 / (tan θ)⁻¹) * Real.sin g) /
      (1 / 2 * ((tan θ)⁻¹ + 1 / (tan θ)⁻¹)) = s := by
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsg' : Real.sin g = s * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
      rw [← hsg, ← mul_assoc, hss, one_mul]
    have e1 : 1 / 2 * ((tan θ)⁻¹ - 1 / (tan θ)⁻¹) = (Real.cos θ ^ 2 - Real.sin θ ^ 2) / Real.cos g := by
      rw [tan_eq_sin_div_cos, hcg]; field_simp
    have e2 : 1 / 2 * ((tan θ)⁻¹ + 1 / (tan θ)⁻¹) = 1 / Real.cos g := by
      rw [tan_eq_sin_div_cos, hcg]; field_simp; linear_combination h1
    have hq : Real.cos g ^ 2 + (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 = 1 := by
      rw [hcg]; linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * h1
    rw [e1, e2, hsg']
    field_simp
    linear_combination s * hq
  have hsabs : |(|s| - 1)| < EPS := by
    have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [this, sub_self, abs_zero]; show (0 : ℝ) < 1.0e-10; norm_num
  have hne : ¬ (tan θ)⁻¹ = 0 := (inv_pos.mpr ht).ne'
  unfold Omerc.inverse
  num_goal
  rw [huv]
  simp only [hqp, hbu, hvp, hcos, hsin, if_neg hne, hup, if_pos hsabs]
  rcases hs with rfl | rfl
  · rw [if_neg (by norm_num), one_mul]
  · rw [if_pos (by norm_num), neg_one_mul]

set_option maxHeartbeats 2000000 in
/-- Every step `build` returns, on every path, stores the pole ordinates of the same angle as its sine and cosine:
the hypothesis `Omerc.PolesE7` of the round trip. -/
theorem build_polesE7 (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (step : Gen.engine.Step ℝ) (ok : build name params frame = .ok (some step)) :
    ∃ o : Omerc ℝ, ∃ lam0 g : ℝ,
      step = Gen.engine.classic_step { frame with lam0 := lam0 } (Omerc.toKernel o) ∧ o.PolesE7 g := by
  have key : ∀ (a b e : ℝ) (g r u : ℝ) (nr : Bool) (ecc : ℝ),
      Omerc.PolesE7 ⟨a, b, e, a * (1 / b), 1 / (a * (1 / b)), 1 / b, sin g, cos g, sin r, cos r,
        a * (1 / b) * log (tan (π / 4 - 1 / 2 * g)), a * (1 / b) * log (tan (π / 4 + 1 / 2 * g)), u, nr, ecc⟩ g :=
    fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  have one : (1.0 : ℝ) = 1 := by norm_num
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  unfold build at ok
  split at ok
  · simp only [pure, Except.pure] at ok; cases ok
  simp only [pure_bind, Gen.ellipsoid.Ellipsoid.one_es, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.e'] at ok
  num_at ok
  try simp only [one, half] at ok
  revert ok
  repeat'
    first
    | (refine ite_elim (fun _ => ?_) (fun _ => ?_))
    | split
  all_goals intro ok
  all_goals
    try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq,
      Option.some.injEq, reduceCtorEq] at ok
  all_goals
    subst ok
    exact ⟨_, _, _, rfl, key _ _ _ _ _ _ _ _⟩

end ProjModel.Gen.projections.omerc
