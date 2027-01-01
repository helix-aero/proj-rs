import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.Lcc
import ProjProofs.Core.Merc
import ProjModel.Gen.engine.s02
import ProjModel.Gen.lcc.s01
import ProjModel.Gen.merc.s01

/-! # Final round trips of `lcc` and `merc`: built from parameters, frame included -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullC

open Real LemmasB LotC
open ProjModel.Gen.lcc ProjModel.Gen.merc

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame built from parameters without `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_full (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f (lamOf f c.x) c.y =
      (if f.over = true then lamOf f c.x + f.from_greenwich + f.lam0
        else Gen.angle.adjlon (lamOf f c.x + f.from_greenwich + f.lam0), c.y) := by
    unfold Gen.engine.finish_angular
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  change Gen.engine.Classic.forward ⟨f, K, none⟩ c = .ok d at ok
  show Gen.engine.Classic.inverse ⟨f, K, none⟩ d = _
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : K.forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    have hI := hk x y hF (cancel x f.x0).symm (cancel y f.y0).symm
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', cancel, hI, hg, num_add, bind, Except.bind, pure, Except.pure]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    obtain ⟨X, Y, z, t⟩ := c
    simp only at b1 hz ⊢
    cases ho : f.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true,
      ite_false] at b1 ⊢ <;> simp only [b1, hz]

/-- What a sphere and an ellipsoid of a built frame satisfy. -/
private theorem frame_facts (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) :
    0 < f.k0 ∧ |f.phi0| ≤ π / 2 ∧ 0 ≤ f.earth.e ∧ f.earth.e < 1 ∧ f.earth.es = f.earth.e * f.earth.e := by
  obtain ⟨v, hk, hp, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  exact ⟨hk, hp, v.e0, v.e1, by rw [v.es, sq]⟩

/-- The step of `+proj=lcc` is the classic frame around a cone built by `from_radians`. -/
theorem lcc_build (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : Gen.engine.build_lcc params f = .ok st) :
    ∃ (L : Lcc ℝ) (phi0 phi1 phi2 : ℝ), Lcc.from_radians f.earth (0.0 : ℝ) phi0 phi1 phi2 f.k0 = .ok L ∧
      st = Gen.engine.classic_step f (Lcc.toKernel L) := by
  unfold Gen.engine.build_lcc at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.mapError] at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | (cases hb
       rename_i heq
       repeat' split at heq
       all_goals first
         | (cases heq; done)
         | (cases heq; exact ⟨_, _, _, _, by assumption, rfl⟩))

/-- `+proj=lcc` on a sphere, from the parameters to the coordinates and back, `L` being the cone built. -/
theorem lcc_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_lcc params f = .ok st)
    (hes : f.earth.e = 0) (hg : f.geoc = false) :
    ∃ L : Lcc ℝ, st = Gen.engine.classic_step f (Lcc.toKernel L) ∧ L.n ≠ 0 ∧ ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| < π / 2 → -π < lamOf f c.x * L.n →
      lamOf f c.x * L.n ≤ π → |tan c.y| < 2 ^ 27 → ¬ |(|c.y| - π / 2)| < 1.0e-10 → st.forward c = .ok d →
      st.inverse d = .ok c := by
  obtain ⟨hk, -, e0, -, -⟩ := frame_facts params f hf
  have v := (Gen.engine.Frame.from_params_sound params f hf).1
  obtain ⟨L, p0, p1, p2, hL, rfl⟩ := lcc_build params f st hb
  obtain ⟨built, -, he, -⟩ := Lcc.from_radians_spec f.earth e0 v.es _ _ _ _ _ hk L hL
  refine ⟨L, rfl, built.n, fun c d hx hy h1 h2 ht off ok => ?_⟩
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF _ _ => ?_
  have hF' : Lcc.fwd_unit L (lamOf f c.x) c.y = .ok (x, y) := by
    change Except.mapError _ (Lcc.fwd_unit L (lamOf f c.x) c.y) = _ at hF
    cases h : Lcc.fwd_unit L (lamOf f c.x) c.y with
    | error err => rw [h] at hF; cases hF
    | ok p => rw [h] at hF; cases hF; rfl
  have r := Lcc.sphere_round_trip L built (by rw [he]; exact hes) _ _ x y h1 h2 hy ht off hF'
  change Except.mapError _ (Lcc.inv_unit L x y) = _
  rw [r]; rfl

/-- `+proj=lcc` on an ellipsoid: longitude and height exactly, latitude within the bound of the Newton iteration,
whenever that iteration ends. -/
theorem lcc_ellipsoid_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_lcc params f = .ok st)
    (hes : f.earth.e ≤ 0.9) (hg : f.geoc = false) :
    ∃ L : Lcc ℝ, st = Gen.engine.classic_step f (Lcc.toKernel L) ∧ L.n ≠ 0 ∧ ∀ (c d : Gen.engine.Coord ℝ) (ts phi' : ℝ), |c.x| < π - 1.0e-12 → |c.y| < π / 2 →
      -π < lamOf f c.x * L.n → lamOf f c.x * L.n ≤ π → ¬ |(|c.y| - π / 2)| < 1.0e-10 →
      ts = Gen.projmath.tsfn c.y (sin c.y) f.earth.e → |(1 / ts - ts) / 2| ≤ 1e7 →
      Gen.projmath.phi2 ts f.earth.e = .ok phi' → st.forward c = .ok d →
      st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |(1 / ts - ts) / 2| *
        (1 + exp (f.earth.e * artanh f.earth.e + 3e-21) / (1 - f.earth.e ^ 2)) + 5e-21 / (1 - f.earth.e ^ 2) := by
  obtain ⟨hk, -, e0, -, -⟩ := frame_facts params f hf
  have v := (Gen.engine.Frame.from_params_sound params f hf).1
  obtain ⟨L, p0, p1, p2, hL, rfl⟩ := lcc_build params f st hb
  obtain ⟨built, -, he, -⟩ := Lcc.from_radians_spec f.earth e0 v.es _ _ _ _ _ hk L hL
  refine ⟨L, rfl, built.n, fun c d ts phi' hx hy h1 h2 off hts hs conv ok => ?_⟩
  have split_ok : ∀ x y, (Lcc.toKernel L).forward (lamOf f c.x) c.y = .ok (x, y) →
      Lcc.fwd_unit L (lamOf f c.x) c.y = .ok (x, y) := by
    intro x y hF
    change Except.mapError _ (Lcc.fwd_unit L (lamOf f c.x) c.y) = _ at hF
    cases h : Lcc.fwd_unit L (lamOf f c.x) c.y with
    | error err => rw [h] at hF; cases hF
    | ok p => rw [h] at hF; cases hF; rfl
  have core : ∀ x y, (Lcc.toKernel L).forward (lamOf f c.x) c.y = .ok (x, y) →
      (Lcc.toKernel L).inverse x y = .ok (lamOf f c.x, phi') ∧ |phi' - c.y| ≤ 2 ^ (-27 : ℤ) / 5 *
        max 1 |(1 / ts - ts) / 2| * (1 + exp (f.earth.e * artanh f.earth.e + 3e-21) / (1 - f.earth.e ^ 2)) +
          5e-21 / (1 - f.earth.e ^ 2) := by
    intro x y hF
    have r := Lcc.ellipsoid_round_trip L built (by rw [he]; exact e0) (by rw [he]; exact hes) _ _ x y phi' h1 h2 hy off
      (split_ok x y hF) ts (by rw [he]; exact hts) hs (by rw [he]; exact conv)
    rw [he] at r
    refine ⟨?_, r.2⟩
    change Except.mapError _ (Lcc.inv_unit L x y) = _
    rw [r.1]; rfl
  obtain ⟨x, y, hF⟩ : ∃ x y, (Lcc.toKernel L).forward (lamOf f c.x) c.y = .ok (x, y) := by
    have hrun := (Gen.engine.Frame.from_params_sound params f hf).2.2.2.2.2.2.2.2
    have hx' : |c.x| < π := by norm_num at hx; linarith
    have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
      Gen.engine.prepare_forward_ok f c.x c.y hrun hg hx'.le hy.le
    have ok2 := ok
    change Gen.engine.Classic.forward ⟨f, Lcc.toKernel L, none⟩ c = .ok d at ok2
    unfold Gen.engine.Classic.forward at ok2
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
    cases hF : (Lcc.toKernel L).forward (lamOf f c.x) c.y with
    | error err => rw [hF] at ok2; cases ok2
    | ok p => exact ⟨p.1, p.2, rfl⟩
  refine ⟨classic_full params f hf hg _ c d phi' hx hy.le ok fun x' y' hF' _ _ => (core x' y' hF').1, (core x y hF).2⟩

end ProjModel.Gen.projections.FullC
