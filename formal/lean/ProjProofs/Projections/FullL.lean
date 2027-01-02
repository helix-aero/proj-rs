import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.TmercMeridian
import ProjProofs.Core.EngineUtm
import ProjProofs.Projections.Affine
import ProjModel.Gen.engine.s02
import ProjModel.Gen.tmerc.s01
import ProjModel.Gen.projections.affine.s02

/-! # Final round trips from parameters: `affine`, `vertoffset`, `etmerc` on the central meridian -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullL

open Real LemmasB LotC
open ProjModel.Gen.tmerc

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

private def Holds {β : Type} (P : β → Prop) (e : Except Gen.engine.CreateError β) : Prop := ∀ a, e = .ok a → P a

private theorem holds_bind {β γ : Type} (P : γ → Prop) (x : Except Gen.engine.CreateError β)
    (k : β → Except Gen.engine.CreateError γ) (h : ∀ a, Holds P (k a)) : Holds P (x >>= k) := by
  intro st e
  cases x with
  | error _ => cases e
  | ok a => exact h a st e

/-- `+proj=affine` from the parameters: whenever the 3x3 matrix and `tscale` can be inverted, the step is undone by its
inverse, time included. -/
theorem affine_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : affine.build "affine" params f = .ok (some st)) :
    ∃ a : affine.Affine ℝ, st = affine.Affine.toStep a ∧ (a.forward.matrix.det ≠ 0 → a.forward.tscale ≠ 0 →
      ∀ c q : Gen.engine.Coord ℝ, st.forward c = .ok q → st.inverse q = .ok c) := by
  have built : Holds (fun a : affine.Affine ℝ => a.reverse = affine.inverse_coeffs a.forward ∧ a.angular = false)
      (affine.affine_from params f) := by
    unfold affine.affine_from
    repeat' first
      | (refine holds_bind _ _ _ fun _ => ?_)
      | dsimp only
    intro a h
    cases h
    exact ⟨rfl, rfl⟩
  unfold affine.build at hb
  simp only [bind, Except.bind, pure, Except.pure] at hb
  cases ha : affine.affine_from params f with
  | error e => rw [ha] at hb; cases hb
  | ok a =>
    rw [ha] at hb
    cases hb
    obtain ⟨hr, hang⟩ := built a ha
    exact ⟨a, rfl, fun hd ht c q ok => affine.Affine.round_trip a hr hang hd ht c q ok⟩

/-- `+proj=vertoffset` from the parameters, with `+over` or not. With `+lon_wrap`, away from the meridian opposite to `+lon_0`. The longitude is
back up to whole turns, by none without `+over` or in the turn of the wrap. -/
theorem vertoffset_final (params frameParams : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params frameParams = .ok f) (hb : affine.build "vertoffset" params f = .ok (some st))
    (hg : f.geoc = false) (c q : Gen.engine.Coord ℝ)
    (hw : f.lon_wrap = none ∨ |angle.adjlon (c.x - f.from_greenwich - f.lam0)| < π - 1.0e-12) (h1 : |c.x| < π - 1.0e-12) (h2 : |c.y| ≤ π / 2)
    (ok : st.forward c = .ok q) :
    ∃ k : ℤ, st.inverse q = .ok { c with x := c.x + 2 * π * k } ∧
      (f.over = false ∨ (∀ w, f.lon_wrap = some w → |c.x - f.from_greenwich - w| < π) → k = 0) := by
  obtain ⟨-, -, -, -, -, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound frameParams f hf
  have built : Holds (fun a : affine.VertOffset ℝ => a.frame = f) (affine.vertoffset_from params f) := by
    unfold affine.vertoffset_from
    repeat' first
      | (refine holds_bind _ _ _ fun _ => ?_)
      | dsimp only
    intro a h
    cases h
    rfl
  unfold affine.build at hb
  simp only [bind, Except.bind, pure, Except.pure] at hb
  cases ha : affine.vertoffset_from params f with
  | error e => rw [ha] at hb; cases hb
  | ok a =>
    rw [ha] at hb
    cases hb
    have e : a.frame = f := built a ha
    subst e
    exact affine.VertOffset.round_trip a c q hr hg (by rw [mul_comm]; exact hv) hw h1 h2 ok

/-- `+proj=etmerc` (and the exact algorithm of `tmerc`) on the central meridian: the
longitude comes back exactly and the latitude within `32100 n^7`. -/
theorem etmerc_meridian_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_etmerc params f = .ok st)
    (hn : |f.earth.n'| ≤ 1 / 100) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| < π / 2) (central : lamOf f c.x = 0) (ok : st.forward c = .ok d) :
    ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 32100 * |f.earth.n'| ^ 7 := by
  obtain ⟨-, hk, -, -, -, -, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  unfold Gen.engine.build_etmerc at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  split at hb
  · cases hb
  cases hb
  have z : (0.0 : ℝ) = 0 := by norm_num
  obtain ⟨y0, p, hF, hI, bnd⟩ := Tmerc.meridian_round_trip f.earth (0.0 : ℝ) f.phi0 f.k0 (0.0 : ℝ) (0.0 : ℝ)
    (ne_of_gt hk) hn hy
  have kf : (Tmerc.toKernel (Tmerc.from_radians f.earth (0.0 : ℝ) f.phi0 f.k0 (0.0 : ℝ) (0.0 : ℝ))).forward
      (lamOf f c.x) c.y = .ok (0, y0) := by
    rw [central]; change Except.mapError _ (Tmerc.fwd_unit _ 0 c.y) = _; rw [hF]; rfl
  refine ⟨p, ?_, bnd⟩
  refine classic_full params f hf hg _ c d p hx hy.le ok fun x y h _ _ => ?_
  rw [kf] at h
  cases h
  rw [central]; change Except.mapError _ (Tmerc.inv_unit _ 0 y0) = _; rw [hI]; rfl

end ProjModel.Gen.projections.FullL
