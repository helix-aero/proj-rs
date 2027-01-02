import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Aea
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.aea.s02
import ProjModel.Gen.engine.s03

/-! # Final round trip of the ellipsoidal `aea` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullP

open Real LemmasB LotC
open ProjModel.Gen.projections.aea

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame with consistent units and no `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_frame (f : Gen.engine.Frame ℝ) (ha : f.earth.a * f.earth.ra = 1)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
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

/-- A successful `+proj=aea` on an ellipsoid stores `dd = 1/n` with `n` not zero. -/
theorem aea_build_ellipsoid (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : aea.build params f false = .ok st) (hes : 0 < f.earth.es) :
    ∃ o : Aea ℝ, st = Gen.engine.classic_step f (Aea.toKernel o) ∧ o.ellips = true ∧ o.Built := by
  unfold aea.build at hb
  simp only [Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hb
  cases h1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" with
  | error e => simp only [h1] at hb; cases hb
  | ok a1 =>
  cases h2 : Gen.engine.Params.radians (α := ℝ) params "lat_2" with
  | error e => simp only [h1, h2] at hb; cases hb
  | ok a2 =>
  have hd : decide (f.earth.es > (0.0 : ℝ)) = true := by
    rw [show (0.0 : ℝ) = 0 by norm_num]; exact decide_eq_true hes
  simp only [h1, h2, Gen.ellipsoid.Ellipsoid.es', hd, ite_true] at hb
  generalize a1.getD (0.0 : ℝ) = p1 at hb
  generalize a2.getD (0.0 : ℝ) = p2 at hb
  num_at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | (cases hb
       refine ⟨_, rfl, decide_eq_true hes, ⟨?_, ?_, fun h => absurd ((decide_eq_true hes).symm.trans h) (by decide)⟩⟩
       · first
           | assumption
           | (show sin p1 ≠ 0
              intro h0
              have hp1 : |p1| ≤ π / 2 := not_lt.mp ‹¬π / 2 < |p1|›
              have hz : p1 = 0 := by
                have hb' := abs_le.mp hp1
                exact (sin_eq_zero_iff_of_lt_of_lt (by linarith [hb'.1, pi_pos]) (by linarith [hb'.2, pi_pos])).mp h0
              have hsum : ¬|p1 + p2| < EPS10 := by assumption
              have hsec : ¬decide (EPS10 ≤ |p1 - p2|) = true := by assumption
              rw [hz, zero_add] at hsum
              rw [hz, zero_sub, abs_neg, decide_eq_true_eq] at hsec
              exact hsec (not_lt.mp hsum))
       · show _ = _
         norm_num)

/-- `+proj=aea` on an ellipsoid, from the parameters: longitude and height exactly, latitude `o.lat` of the very area
value `q(lat)` of the forward. `o` is the cone built. -/
theorem aea_ellipsoid_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : aea.build params f false = .ok st)
    (hes : f.earth.es ≠ 0) (hg : f.geoc = false) :
    ∃ o : Aea ℝ, st = Gen.engine.classic_step f (Aea.toKernel o) ∧ o.cone_n ≠ 0 ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → -π < lamOf f c.x * o.cone_n → lamOf f c.x * o.cone_n ≤ π →
      |Gen.projmath.authalic_q (sin c.y) o.e o.one_es| ≤ 2 →
      o.c - o.cone_n * Gen.projmath.authalic_q (sin c.y) o.e o.one_es ≠ 0 → st.forward c = .ok d →
      st.inverse d = .ok { c with y := (o.lat (Gen.projmath.authalic_q (sin c.y) o.e o.one_es)) } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have hpos : 0 < f.earth.es := lt_of_le_of_ne (by rw [v.es]; positivity) (Ne.symm hes)
  obtain ⟨o, rfl, he, built⟩ := aea_build_ellipsoid params f st hb hpos
  refine ⟨o, rfl, built.n, fun c d hx hy h1 h2 hq apex ok => ?_⟩
  refine classic_frame f ha hu hv hr hg _ c d _ hx hy ok fun x y hF _ _ => ?_
  exact Aea.ellipsoid_round_trip o built he _ _ x y h1 h2 hq apex hF

end ProjModel.Gen.projections.FullP
