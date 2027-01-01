import ProjProofs.Projections.FullA
import ProjProofs.Projections.FullI
import ProjProofs.Projections.FullN
import ProjProofs.Projections.FullO
import ProjProofs.Projections.FullW
import ProjProofs.Projections.FullX
import ProjProofs.Projections.Ortho
import ProjModel.Gen.projections.ortho.s02
import ProjProofs.Projections.Z4Kernel

/-! # Azimuthal projections from their parameters, there and back, for every longitude: `aeqd`, `geos`, `nsper`, the other aspects of
`ortho`, and `stere`, `ups` and `laea` on an ellipsoid

Their kernels see the longitude only by its sine and cosine, so the edge of the turn needs no condition. With `+over` the longitude must be
within half a turn of the central meridian. -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

open Real LemmasB LotC

/-- The condition that `+over` asks: within half a turn of the central meridian. -/
def Z4Half (f : Gen.engine.Frame ℝ) (x : ℝ) : Prop :=
  f.over = true → -π < x - f.from_greenwich - f.lam0 ∧ x - f.from_greenwich - f.lam0 ≤ π

/-- `+proj=aeqd` on a sphere without `+guam`, the four aspects. -/
theorem z4_aeqd_sphere (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hgu : Gen.engine.Params.switch (α := ℝ) params "guam" = .ok false)
    (hb : aeqd.build "aeqd" params f = .ok (some st)) (hes : f.earth.es = 0) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (hl : Z4Half f c.x)
    (far : 1.0e-10 ≤ √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨-, hp, -⟩ := z3_frame_facts params f hf
  obtain ⟨o, hbo, built, -, -⟩ := aeqd.build_sphere params f hgu hes hp
  rw [hbo] at hb
  cases hb
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show aeqd.Aeqd.forward o _ _ = aeqd.Aeqd.forward o _ _
    simp only [aeqd.Aeqd.forward, built.geodesic, built.meridian, built.guam, aeqd.Aeqd.forward_sphere, num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, Bool.false_eq_true, if_false, Option.isNone_none, if_true]
  have far' : (aeqd.EPS10 : ℝ) ≤ √(x ^ 2 + y ^ 2) := by rw [ex, ey]; exact far
  have obl : o.mode = .Oblique ∨ o.mode = .Equator →
      aeqd.Aeqd.inverse o x y = .ok (l, c.y) := fun hm => by
    exact aeqd.Aeqd.round_trip_oblique o built hm _ _ x y h1 h2 hy far' hF
  have pol : o.mode = .North ∨ o.mode = .South → aeqd.Aeqd.inverse o x y = .ok (l, c.y) := fun hm =>
    aeqd.Aeqd.round_trip_polar o built.geodesic built.meridian built.guam hm _ _ x y h1 h2 hy far' hF
  cases hm : o.mode with
  | North => exact pol (Or.inl hm)
  | South => exact pol (Or.inr hm)
  | Oblique => exact obl (Or.inl hm)
  | Equator => exact obl (Or.inr hm)

/-- `+proj=laea +lat_0=±90` on an ellipsoid: longitude and height exactly, latitude the authalic series of the authalic latitude. -/
theorem z4_laea_polar (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es ≠ 0) (hp : |f.phi0| = π / 2) (hg : f.geoc = false) :
    ∃ o : laea.Laea ℝ, st.forward = (Gen.engine.classic_step f (laea.Laea.toKernel o)).forward ∧
      (|f.earth.n'| < 1 / 100 → ∀ phi, |o.lat phi - phi| ≤ 1600 * |f.earth.n'| ^ 7) ∧ ∀ c d : Gen.engine.Coord ℝ, |c.y| ≤ π / 2 → Z4Half f c.x →
      |laea.Laea.beta o c.y| < π / 2 →
      0 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2) →
      st.forward c = .ok d → Z3Comes st f c d (o.lat c.y) := by
  obtain ⟨-, -, e0, e1, hee⟩ := z3_frame_facts params f hf
  obtain ⟨o, hbo, built, hm, hnn⟩ := laea.build_polar_n params f hes hee e0 e1 hp
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  have pm : o.mode = .North ∨ o.mode = .South := by
    rw [hm]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨o, rfl, fun h p => by rw [← hnn] at h ⊢; exact laea.Laea.lat_near o h p, fun c d hy hl hβ far ok => ?_⟩
  refine z3_full_turns params f hf hg _ c d _ hy hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show laea.Laea.forward o _ _ = laea.Laea.forward o _ _
    unfold laea.Laea.forward laea.Laea.forward_sphere laea.Laea.forward_ellipsoid
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact laea.Laea.ellipsoid_polar o 0 built pm _ _ x y h1 h2 hβ (by rw [ex, ey]; exact far) hF

/-- `+proj=laea +lat_0=0` on an ellipsoid. -/
theorem z4_laea_equator (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es ≠ 0) (hp : f.phi0 = 0) (hg : f.geoc = false) :
    ∃ o : laea.Laea ℝ, st.forward = (Gen.engine.classic_step f (laea.Laea.toKernel o)).forward ∧ 0 < o.dd ∧
      (|f.earth.n'| < 1 / 100 → ∀ phi, |o.lat phi - phi| ≤ 1600 * |f.earth.n'| ^ 7) ∧ ∀ c d : Gen.engine.Coord ℝ, |c.y| ≤ π / 2 →
      Z4Half f c.x → |laea.Laea.beta o c.y| < π / 2 →
      1.0e-10 ≤ √((((f.to_meter * d.x - f.x0) * f.earth.ra) / o.dd) ^ 2 +
        (((f.to_meter * d.y - f.y0) * f.earth.ra) * o.dd) ^ 2) →
      st.forward c = .ok d → Z3Comes st f c d (o.lat c.y) := by
  obtain ⟨-, -, e0, e1, hee⟩ := z3_frame_facts params f hf
  obtain ⟨o, hbo, hm, he, hs, hq, hr, hd, hxm, hym, hnn⟩ := laea.build_equator_n params f hes hee e0 e1 hp
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  refine ⟨o, rfl, hd, fun h p => by rw [← hnn] at h ⊢; exact laea.Laea.lat_near o h p, fun c d hy hl hβ far ok => ?_⟩
  refine z3_full_turns params f hf hg _ c d _ hy hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show laea.Laea.forward o _ _ = laea.Laea.forward o _ _
    unfold laea.Laea.forward laea.Laea.forward_sphere laea.Laea.forward_ellipsoid
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact laea.Laea.equator_round_trip o hm he hs hq hr hd hxm hym _ _ x y h1 h2 hβ (by rw [ex, ey]; exact far) hF

/-- `+proj=laea` on an ellipsoid, oblique aspect (the kind of `EPSG:3035`). -/
theorem z4_laea_oblique (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es ≠ 0) (hp : 1e-10 ≤ |f.phi0|) (hp' : |f.phi0| < π / 2 - 1e-10) (β₁ : ℝ)
    (hβ₁ : β₁ = Gen.projmath.authalic_forward f.phi0 (sin f.phi0) f.earth.n' f.earth.e (1 - f.earth.es)
      (Gen.projmath.authalic_q 1 f.earth.e (1 - f.earth.es))) (hb1 : |β₁| < π / 2) (hg : f.geoc = false) :
    ∃ o : laea.Laea ℝ, st.forward = (Gen.engine.classic_step f (laea.Laea.toKernel o)).forward ∧ 0 < o.dd ∧
      (|f.earth.n'| < 1 / 100 → ∀ phi, |o.lat phi - phi| ≤ 1600 * |f.earth.n'| ^ 7) ∧
      ∀ c d : Gen.engine.Coord ℝ, |c.y| ≤ π / 2 → Z4Half f c.x →
      |laea.Laea.beta o c.y| < π / 2 →
      1.0e-10 ≤ √((((f.to_meter * d.x - f.x0) * f.earth.ra) / o.dd) ^ 2 +
        (((f.to_meter * d.y - f.y0) * f.earth.ra) * o.dd) ^ 2) →
      st.forward c = .ok d → Z3Comes st f c d (o.lat c.y) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have e0 : 0 ≤ f.earth.e := v.e0
  have e1 : f.earth.e < 1 := v.e1
  have hee : f.earth.es = f.earth.e * f.earth.e := by rw [v.es]; ring
  obtain ⟨o, hbo, hm, built, hnn⟩ := laea.build_oblique params f hes hee e0 e1 hp hp' β₁ hβ₁ hb1
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  have hdd := (built.oblique (Or.inl hm)).2.2.2.1
  refine ⟨o, rfl, hdd, fun h p => ?_, fun c d hy hl hβ far ok => ?_⟩
  · rw [← hnn] at h ⊢
    unfold laea.Laea.lat laea.Laea.beta
    exact Gen.projmath.authalic_round_trip_program h _ _ _ _ _ _
  refine z3_full_turns params f hf hg _ c d _ hy hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show laea.Laea.forward o _ _ = laea.Laea.forward o _ _
    unfold laea.Laea.forward laea.Laea.forward_sphere laea.Laea.forward_ellipsoid
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact laea.Laea.ellipsoid_oblique o β₁ built (Or.inl hm) _ _ x y h1 h2 hβ (by rw [ex, ey]; exact far) hF

/-- `+proj=ortho` on a sphere, `+lat_0=0`: the visible hemisphere comes back. -/
theorem z4_ortho_equator (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (h0 : f.phi0 = 0)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (hl : Z4Half f c.x) (vis : 0 ≤ cos c.y * cos (z3_lam f c.x))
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
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .Equator ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have hpi : (1e-10 : ℝ) < π / 2 := by
      have := pi_gt_three
      norm_num; linarith
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun _ => ⟨by rw [h0, abs_zero]; positivity, rfl, rfl⟩⟩, ?_, rfl, ?_⟩
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real]
      have n1 : ¬ |(|f.phi0| - π / 2)| ≤ 1e-10 := by
        rw [h0, abs_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]; exact not_le.mpr hpi
      have n2 : ¬ (1e-10 : ℝ) < |f.phi0| := by rw [h0, abs_zero]; norm_num
      rw [if_neg n1, if_neg n2]
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show ortho.Ortho.forward o _ _ = ortho.Ortho.forward o _ _
    unfold ortho.Ortho.forward ortho.Ortho.sphere_forward
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · obtain ⟨i, e⟩ := hi; intro _; rw [e, cos_add_int_mul_two_pi]; exact vis
  · rw [mode]; intro h; cases h
  · have := far o rfl
    rw [ex, ey]; exact this

/-- `+proj=ortho` on a sphere, `+lat_0=90`: the visible hemisphere comes back. -/
theorem z4_ortho_north (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (h0 : f.phi0 = π / 2)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (hl : Z4Half f c.x) (vis : 0 ≤ c.y)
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
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .North ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have n1 : |(|f.phi0| - π / 2)| ≤ 1e-10 := by
      rw [h0, abs_of_pos (by positivity : (0 : ℝ) < π / 2), sub_self, abs_zero]; norm_num
    have n2 : ¬ f.phi0 < 0 := by rw [h0]; exact not_lt.mpr (by positivity)
    have nm : (if |(|f.phi0| - π / 2)| ≤ 1e-10 then (if f.phi0 < 0 then ortho.Mode.South else ortho.Mode.North)
        else if 1e-10 < |f.phi0| then ortho.Mode.Oblique else ortho.Mode.Equator) = ortho.Mode.North := by
      rw [if_pos n1, if_neg n2]
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun h => ?_⟩, ?_, rfl, ?_⟩
    rotate_left
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      exact nm
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
    · exfalso
      revert h
      dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      rw [nm]
      intro h
      cases h
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show ortho.Ortho.forward o _ _ = ortho.Ortho.forward o _ _
    unfold ortho.Ortho.forward ortho.Ortho.sphere_forward
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · intro _; exact vis
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · have := far o rfl
    rw [ex, ey]; exact this

/-- `+proj=ortho` on a sphere, `+lat_0=-90`: the visible hemisphere comes back. -/
theorem z4_ortho_south (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (h0 : f.phi0 = -(π / 2))
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (hl : Z4Half f c.x) (vis : c.y ≤ 0)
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
      st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.Built ∧ o.mode = .South ∧ o.phi0 = f.phi0 ∧
        o.ellips = false := by
    unfold ortho.build at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    have n1 : |(|f.phi0| - π / 2)| ≤ 1e-10 := by
      rw [h0, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < π / 2), sub_self, abs_zero]; norm_num
    have n2 : f.phi0 < 0 := by rw [h0]; exact neg_lt_zero.mpr (by positivity)
    have nm : (if |(|f.phi0| - π / 2)| ≤ 1e-10 then (if f.phi0 < 0 then ortho.Mode.South else ortho.Mode.North)
        else if 1e-10 < |f.phi0| then ortho.Mode.Oblique else ortho.Mode.Equator) = ortho.Mode.South := by
      rw [if_pos n1, if_pos n2]
    refine ⟨_, rfl, ⟨ne_of_gt hk, sin_sq_add_cos_sq _, fun h => ?_⟩, ?_, rfl, ?_⟩
    rotate_left
    · dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      exact nm
    · show decide ((0.0 : ℝ) < f.earth.es) = false
      rw [hes]; exact decide_eq_false (by norm_num)
    · exfalso
      revert h
      dsimp only
      num_goal
      simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real,
        show (0.0 : ℝ) = 0 by norm_num]
      rw [nm]
      intro h
      cases h
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show ortho.Ortho.forward o _ _ = ortho.Ortho.forward o _ _
    unfold ortho.Ortho.forward ortho.Ortho.sphere_forward
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ortho.Ortho.sphere_round_trip o built es _ _ x y h1 h2 hy ?_ ?_ ?_ ?_ ?_ hF
  · rw [mode]; intro h; cases h
  · intro _; exact vis
  · rw [mode]; intro h; cases h
  · rw [mode]; intro h; cases h
  · have := far o rfl
    rw [ex, ey]; exact this

/-- `+proj=geos`, either `+sweep`, sphere or ellipsoid: every point that the satellite sees comes back. -/
theorem z4_geos (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : geos.build "geos" params f = .ok (some st))
    (hg : f.geoc = false) :
    ∃ o : geos.Geos ℝ, st = Gen.engine.classic_step f (geos.Geos.toKernel o) ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.y| < π / 2 → Z4Half f c.x →
      st.forward c = .ok d → Z3Comes st f c d c.y := by
  obtain ⟨v, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  obtain ⟨o, r, rfl, built, -⟩ := FullW.geos_built params f st es0 es1 hb
  refine ⟨o, rfl, fun c d hy hl ok => ?_⟩
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show geos.Geos.forward o _ _ = geos.Geos.forward o _ _
    unfold geos.Geos.forward
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact geos.Geos.round_trip o r built _ _ x y h1 h2 hy hF

/-- `+proj=nsper` without `+ellipsoidal`, the four aspects. -/
theorem z4_nsper (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : nsper.build "nsper" params f = .ok (some st))
    (hs : Gen.engine.Params.flag (α := ℝ) params "ellipsoidal" = false) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (hl : Z4Half f c.x)
    (far : nsper.EPS10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨o, rfl, built, tilt⟩ := FullX.nsper_built params f st hp hs hb
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show nsper.NsPer.forward o _ _ = nsper.NsPer.forward o _ _
    unfold nsper.NsPer.forward
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact nsper.NsPer.round_trip o built tilt _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- `+proj=stere` on an ellipsoid, the four aspects: longitude and height exactly, latitude within the bound of its loop. -/
theorem z4_stere_ellipsoid (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : |ts.getD (π / 2)| ≤ π / 2)
    (hb : stere.build "stere" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (he : f.earth.e ^ 2 ≤ 1 / 51)
    (hq : |f.phi0| ≤ 1e-10 → f.phi0 = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ)
    (hy : |c.y| < π / 2 - 1e-15) (hl : Z4Half f c.x) (anti : cos (z3_lam f c.x) ≠ -1)
    (far : 0 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) :
    ∃ phi', Z3Comes st f c d phi' ∧ |phi' - c.y| ≤ 1.1 * f.earth.e ^ 2 * 1e-10 + 3e-21 := by
  obtain ⟨v, hk, hp, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, χ, hbo, a1, a2, a3, a4, a5, a6, a7, oe⟩ := stere.build_ellipsoid params f ts hr hes v.e0 he hp hq hk ht
  rw [hbo] at hb
  cases hb
  have hy' : |c.y| ≤ π / 2 := by norm_num at hy; linarith
  refine z4_turns f (by rw [mul_comm]; exact v.ra) hu hv hrun hg _ c d _ hy' hl (fun l i => ?_) ok fun l x y hi h1 h2 hF ex ey => ?_
  · show stere.Stere.forward o _ _ = stere.Stere.forward o _ _
    unfold stere.Stere.forward stere.Stere.forward_sphere stere.Stere.forward_ellipsoid
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · obtain ⟨i, e⟩ := hi
    have r := stere.Stere.ellipsoid_round_trip o χ ⟨a1, a2, a3, a4, a5, a6, a7⟩ _ _ x y h1 h2 hy (by rw [ex, ey]; exact far)
      (fun _ => by rw [e, cos_add_int_mul_two_pi]; exact anti) hF
    rw [oe] at r
    exact r

/-- `+proj=ups` on an ellipsoid: the frame is that of its central meridian 0 and of its false origin of 2 000 km. -/
theorem z4_ups (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (south : Bool)
    (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.switch (α := ℝ) params "south" = .ok south)
    (hb : stere.build "ups" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (he : f.earth.e ^ 2 ≤ 1 / 51)
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2 - 1e-15) (hl : Z4Half { f with lam0 := 0 } c.x)
    (anti : cos (z3_lam { f with lam0 := 0 } c.x) ≠ -1)
    (far : 0 < √(((f.to_meter * d.x - 2000000) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - 2000000) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) :
    ∃ phi', Z3Comes st { f with lam0 := 0 } c d phi' ∧ |phi' - c.y| ≤ 1.1 * f.earth.e ^ 2 * 1e-10 + 3e-21 := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have e0 : 0 ≤ f.earth.e := v.e0
  obtain ⟨o, hbo, ho1, ho2, -, ho4, oe⟩ := stere.build_ups params f south hr hes e0 v.e1
  rw [hbo] at hb
  cases hb
  have pm : o.mode = .North ∨ o.mode = .South := by
    rw [ho2]; cases south
    · exact Or.inl rfl
    · exact Or.inr rfl
  have built : o.BuiltEllipsoid 0 :=
    ⟨ho1, by rw [oe]; exact e0, by rw [oe]; exact he, ho4, by rw [abs_zero]; positivity,
      fun h => by rcases pm with p | p <;> rcases h with q | q <;> rw [p] at q <;> exact absurd q (by decide), fun _ => rfl⟩
  have hy' : |c.y| ≤ π / 2 := by norm_num at hy; linarith
  refine z4_turns { f with lam0 := 0, x0 := 2000000, y0 := 2000000 } (by rw [mul_comm]; exact v.ra) hu hv hrun hg
    (stere.Stere.toKernel o) c d (fun p => |p - c.y| ≤ 1.1 * f.earth.e ^ 2 * 1e-10 + 3e-21) hy' hl (fun l i => ?_) ok
    fun l x y hi h1 h2 hF ex ey => ?_
  · show stere.Stere.forward o _ _ = stere.Stere.forward o _ _
    unfold stere.Stere.forward stere.Stere.forward_sphere stere.Stere.forward_ellipsoid
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · obtain ⟨i, e⟩ := hi
    have r := stere.Stere.ellipsoid_round_trip o 0 built _ _ x y h1 h2 hy (by rw [ex, ey]; exact far)
      (fun _ => by rw [e, cos_add_int_mul_two_pi]; exact anti) hF
    rw [oe] at r
    exact r

end ProjModel.Gen.projections
