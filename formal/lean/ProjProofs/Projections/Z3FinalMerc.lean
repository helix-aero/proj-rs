import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.Merc
import ProjProofs.Core.Projmath
import ProjProofs.Core.DatumOps
import ProjProofs.Projections.WebmercBatch
import ProjModel.Gen.engine.s02
import ProjModel.Gen.merc.s01
import ProjModel.Gen.engine.datum_ops.s03
import ProjProofs.Projections.FullG
import ProjProofs.Projections.Cea
import ProjModel.Gen.projections.eqc.s02
import ProjModel.Gen.projections.cea.s02
import ProjProofs.Projections.Z3Kernel

/-! # `merc`, `webmerc` and `cea`, there and back

Each from its parameters: any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`, no `+geoc`. `Z3Comes` says what comes back, for every
longitude up to 10 rad, the edge of its turn included. -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

section

open Real LemmasB LotC
open ProjModel.Gen.merc
open ProjModel.Gen.projections.FullG

/-- `+proj=merc` on a sphere, any `+lat_ts`, from the parameters to the coordinates and back. -/
theorem z3_merc_sphere (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_merc params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨m, rfl, hk, hs, -⟩ := merc_build params f st hf hb
  refine z3_full params f hf hg _ c d c.y hy.le ok fun x y hF _ _ => ?_
  change Except.ok (Mercator.fwd_unit m (z3_lam f c.x) c.y) = _ at hF
  injection hF with hF
  have r := Mercator.sphere_round_trip m hk (hs hes) (z3_lam f c.x) c.y hy
  rw [hF] at r
  change Except.mapError _ (Mercator.inv_unit m x y) = _
  rw [r]; rfl

/-- `+proj=merc` on an ellipsoid with `e ≤ 0.9`: longitude and height exactly, latitude within the bound of the Newton
iteration, whenever the inverse answers. -/
theorem z3_merc_ellipsoid (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_merc params f = .ok st)
    (hes : f.earth.es ≠ 0) (he : f.earth.e ≤ 0.9) (hg : f.geoc = false) :
    ∃ m : Mercator ℝ, st = Gen.engine.classic_step f (Mercator.toKernel m) ∧ ∀ (c d : Gen.engine.Coord ℝ)
      (lam' phi' : ℝ), |c.y| < π / 2 →
      |sinh ((Mercator.fwd_unit m (z3_lam f c.x) c.y).2 / m.k0)| ≤ 1e7 →
      Mercator.inv_unit m (Mercator.fwd_unit m (z3_lam f c.x) c.y).1 (Mercator.fwd_unit m (z3_lam f c.x) c.y).2 =
        .ok (lam', phi') →
      st.forward c = .ok d → Z3Comes st f c d (phi') ∧
        |phi' - c.y| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |sinh ((Mercator.fwd_unit m (z3_lam f c.x) c.y).2 / m.k0)| *
          (1 + exp (f.earth.e * artanh f.earth.e + 3e-21) / (1 - f.earth.e ^ 2)) + 5e-21 / (1 - f.earth.e ^ 2) := by
  obtain ⟨-, -, e0, -, -⟩ := z3_frame_facts params f hf
  obtain ⟨m, rfl, hk, -, hm⟩ := merc_build params f st hf hb
  refine ⟨m, rfl, fun c d lam' phi' hy hs inv ok => ?_⟩
  have r := Mercator.ellipsoid_round_trip m f.earth.e (hm hes) e0 he hk _ _ lam' phi' hy hs inv
  obtain ⟨rfl, bnd⟩ := r
  refine ⟨z3_full params f hf hg _ c d phi' hy.le ok fun x y hF _ _ => ?_, bnd⟩
  change Except.ok (Mercator.fwd_unit m (z3_lam f c.x) c.y) = _ at hF
  injection hF with hF
  rw [hF] at inv
  change Except.mapError _ (Mercator.inv_unit m x y) = _
  rw [inv]; rfl

/-- `+proj=webmerc`, with or without `+over`: from the parameters to the coordinates and back. -/
theorem z3_webmerc (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f)
    (hb : Gen.engine.datum_ops.build "webmerc" params f = .ok (some st)) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (ok : st.forward c = .ok d) :
    Z3Comes st f c d c.y := by
  unfold Gen.engine.datum_ops.build at hb
  simp only [bind, Except.bind, pure, Except.pure] at hb
  split at hb
  · cases hb
  rename_i s hw
  cases hb
  have same := webmerc_batch.wrap_forward f _ _ hw
  rw [(same c).1] at ok
  unfold Z3Comes
  rw [(same d).2]
  show Z3Comes (Gen.engine.classic_step f (Gen.engine.datum_ops.WebMerc.toKernel Gen.engine.datum_ops.WebMerc.mk)) f c d c.y
  refine z3_full params f hf hg _ c d c.y hy.le ok fun x y hF _ _ => ?_
  obtain ⟨y', h1, h2⟩ := Gen.engine.datum_ops.WebMerc.round_trip Gen.engine.datum_ops.WebMerc.mk (z3_lam f c.x) c.y hy
  have e := h1.symm.trans (show Gen.engine.datum_ops.WebMerc.forward Gen.engine.datum_ops.WebMerc.mk (z3_lam f c.x) c.y =
    .ok (x, y) from hF)
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact h2

end

section

open Real LemmasB LotC

/-- `+proj=cea` on a sphere, with a standard parallel inside `(-π/2, π/2)` or none. -/
theorem z3_cea_sphere (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : ∀ t, ts = some t → |t| < π / 2)
    (hb : cea.build "cea" params f = .ok (some st)) (hes : f.earth.es = 0) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (ok : st.forward c = .ok d) :
    Z3Comes st f c d c.y := by
  obtain ⟨hk, -⟩ := z3_frame_facts params f hf
  have z : Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show f.earth.es = 0.0; rw [hes]; norm_num
  have ell : decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ)) = false :=
    decide_eq_false (not_not.mpr z)
  obtain ⟨o, rfl, k0, hs⟩ : ∃ o : cea.Cea ℝ, st = Gen.engine.classic_step f (cea.Cea.toKernel o) ∧ o.k0 ≠ 0 ∧
      o.ellips = false := by
    unfold cea.build at hb
    simp only [ne_eq, not_true_eq_false, ite_false, hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, ell, Bool.false_eq_true] at hb
    cases ts with
    | none =>
      simp only at hb
      cases hb
      exact ⟨_, rfl, ne_of_gt hk, rfl⟩
    | some t =>
      simp only at hb
      split at hb
      · cases hb
      cases hb
      obtain ⟨l, u⟩ := abs_lt.mp (ht t rfl)
      exact ⟨_, rfl, ne_of_gt (cos_pos_of_mem_Ioo ⟨l, u⟩), rfl⟩
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  exact cea.Cea.round_trip o _ _ x y k0 hs hy hF

end

end ProjModel.Gen.projections
