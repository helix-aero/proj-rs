import ProjProofs.Projections.FullA
import ProjProofs.Projections.Ortho
import ProjModel.Gen.projections.ortho.s02
import ProjProofs.Projections.Z3Kernel

/-! # Azimuthal projections from their parameters, there and back, at the edge of the turn too

Their kernels see the longitude only by its sine and cosine, so no longitude is left out. With `+over` it must be within half a turn of the
central meridian. -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

open Real LemmasB LotC

/-- `+proj=gnom` on a sphere. -/
theorem z3_gnom_any (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : gnom.build "gnom" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2)
    (hl : f.over = true → -π < c.x - f.from_greenwich - f.lam0 ∧ c.x - f.from_greenwich - f.lam0 ≤ π)
    (far : 1.0e-10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨-, hp, -⟩ := z3_frame_facts params f hf
  obtain ⟨o, hbo, built, -⟩ := gnom.build_built params f hes hp
  rw [hbo] at hb
  cases hb
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y _ h1 h2 hF ex ey => ?_
  · show gnom.Gnom.forward o _ _ = gnom.Gnom.forward o _ _
    unfold gnom.Gnom.forward
    simp only [built.1, num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · exact gnom.Gnom.round_trip o built _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- `+proj=stere` on a sphere, the four aspects. -/
theorem z3_stere_sphere_any (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : |ts.getD (π / 2)| ≤ π / 2)
    (hb : stere.build "stere" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2)
    (hl : f.over = true → -π < c.x - f.from_greenwich - f.lam0 ∧ c.x - f.from_greenwich - f.lam0 ≤ π)
    (far : 1.0e-10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨hk, hp, -⟩ := z3_frame_facts params f hf
  obtain ⟨o, hbo, he, ha, -, hob⟩ := stere.build_sphere params f ts hr hes hp hk ht
  rw [hbo] at hb
  cases hb
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y _ h1 h2 hF ex ey => ?_
  · show stere.Stere.forward o _ _ = stere.Stere.forward o _ _
    unfold stere.Stere.forward stere.Stere.forward_sphere stere.Stere.forward_ellipsoid
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · exact stere.Stere.sphere_round_trip o ⟨he, ha, hob⟩ _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- `+proj=ortho` on a sphere, oblique aspect: the visible hemisphere comes back. -/
theorem z3_ortho_sphere_any (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (ob1 : 1e-10 < |f.phi0|) (ob2 : 1e-10 < |(|f.phi0| - π / 2)|)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) 
    (hl : f.over = true → -π < c.x - f.from_greenwich - f.lam0 ∧ c.x - f.from_greenwich - f.lam0 ≤ π) (vis : 0 ≤ sin f.phi0 * sin c.y + cos f.phi0 * cos c.y * cos (z3_lam f c.x))
    (far : ∀ o : ortho.Ortho ℝ, st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) → 1.0e-10 <
      √((ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).1 ^ 2 +
        (ortho.Ortho.rotate_inv o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra)).2 ^ 2))
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨hk, hp, -⟩ := z3_frame_facts params f hf
  obtain ⟨a, ha⟩ : ∃ a, Gen.engine.Params.radians (α := ℝ) params "alpha" = .ok a := by
    cases h : Gen.engine.Params.radians (α := ℝ) params "alpha" with
    | ok a => exact ⟨a, rfl⟩
    | error e => unfold ortho.build at hb; simp only [h, bind, Except.bind] at hb; cases hb
  obtain ⟨o, rfl, built, mode, hphi, es⟩ : ∃ o : ortho.Ortho ℝ,
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .Oblique ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have lt : |f.phi0| < π / 2 := lt_of_not_pole hp fun h => by linarith
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun _ => ⟨lt, rfl, rfl⟩⟩, ?_, rfl, ?_⟩
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real]
      rw [if_neg (not_le.mpr ob2), if_pos ob1]
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show ortho.Ortho.forward o _ _ = ortho.Ortho.forward o _ _
    unfold ortho.Ortho.forward ortho.Ortho.sphere_forward
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · obtain ⟨i, e⟩ := hi
    intro _; rw [hphi, e, cos_add_int_mul_two_pi]; exact vis
  · have := far o rfl
    rw [ex, ey]; exact this

end ProjModel.Gen.projections
