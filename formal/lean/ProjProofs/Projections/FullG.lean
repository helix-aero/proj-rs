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

/-! # Final round trips: built from parameters, frame included (`merc`, `webmerc`) -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullG

open Real LemmasB LotC
open ProjModel.Gen.merc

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

private theorem try_sphere_ok (r l k x y : ℝ) (m : Mercator ℝ) (h : Mercator.try_sphere r l k x y = .ok m) :
    m.k0 = k ∧ m.model = .Sphere := by
  unfold Mercator.try_sphere at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)

private theorem try_ellipsoid_ok (e : Gen.ellipsoid.Ellipsoid ℝ) (l k x y : ℝ) (m : Mercator ℝ)
    (h : Mercator.try_ellipsoid e l k x y = .ok m) : m.k0 = k ∧ m.model = .Ellipsoid e.e := by
  unfold Mercator.try_ellipsoid at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)

/-- The step of `+proj=merc` is the classic frame around a spherical or ellipsoidal Mercator with `k0 ≠ 0`. -/
theorem merc_build (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_merc params f = .ok st) :
    ∃ m : Mercator ℝ, st = Gen.engine.classic_step f (Mercator.toKernel m) ∧ m.k0 ≠ 0 ∧
      (f.earth.es = 0 → m.model = .Sphere) ∧ (f.earth.es ≠ 0 → m.model = .Ellipsoid f.earth.e) := by
  obtain ⟨hk, -, e0, e1, -⟩ := frame_facts params f hf
  have v := (Gen.engine.Frame.from_params_sound params f hf).1
  unfold Gen.engine.build_merc at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  cases h1 : Gen.engine.Params.radians (α := ℝ) params "lat_ts" with
  | error e => rw [h1] at hb; cases hb
  | ok ts =>
  simp only [h1] at hb
  have z0 : f.earth.es = 0 → Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    intro h; rw [num_eq]; show f.earth.es = 0.0; rw [h]; norm_num
  have z1 : f.earth.es ≠ 0 → ¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    intro h; rw [num_eq]; show ¬ f.earth.es = 0.0
    rw [show (0.0 : ℝ) = 0 by norm_num]; exact h
  have sph : ∀ k : ℝ, k ≠ 0 → f.earth.es = 0 → ∀ m, Mercator.try_sphere (Gen.ellipsoid.Ellipsoid.a' f.earth)
      (0.0 : ℝ) k (0.0 : ℝ) (0.0 : ℝ) = .ok m → ∃ m' : Mercator ℝ,
      Gen.engine.Classic.toStep (Gen.engine.Classic.new f (Mercator.toKernel m)) =
        Gen.engine.classic_step f (Mercator.toKernel m') ∧ m'.k0 ≠ 0 ∧
        (f.earth.es = 0 → m'.model = .Sphere) ∧ (f.earth.es ≠ 0 → m'.model = .Ellipsoid f.earth.e) := by
    intro k hk0 hs m hm
    obtain ⟨a, b⟩ := try_sphere_ok _ _ _ _ _ m hm
    exact ⟨m, rfl, by rw [a]; exact hk0, fun _ => b, fun n => absurd hs n⟩
  have ell : ∀ k : ℝ, k ≠ 0 → f.earth.es ≠ 0 → ∀ m, Mercator.try_ellipsoid f.earth
      (0.0 : ℝ) k (0.0 : ℝ) (0.0 : ℝ) = .ok m → ∃ m' : Mercator ℝ,
      Gen.engine.Classic.toStep (Gen.engine.Classic.new f (Mercator.toKernel m)) =
        Gen.engine.classic_step f (Mercator.toKernel m') ∧ m'.k0 ≠ 0 ∧
        (f.earth.es = 0 → m'.model = .Sphere) ∧ (f.earth.es ≠ 0 → m'.model = .Ellipsoid f.earth.e) := by
    intro k hk0 hs m hm
    obtain ⟨a, b⟩ := try_ellipsoid_ok _ _ _ _ _ m hm
    exact ⟨m, rfl, by rw [a]; exact hk0, fun n => absurd n hs, fun _ => b⟩
  cases ts with
  | none =>
    simp only at hb
    by_cases hs : f.earth.es = 0
    · rw [if_pos (z0 hs)] at hb
      cases hm : Mercator.try_sphere (Gen.ellipsoid.Ellipsoid.a' f.earth) (0.0 : ℝ) f.k0 (0.0 : ℝ) (0.0 : ℝ) with
      | error e => rw [hm] at hb; cases hb
      | ok m => rw [hm] at hb; cases hb; exact sph _ (ne_of_gt hk) hs m hm
    · rw [if_neg (z1 hs)] at hb
      cases hm : Mercator.try_ellipsoid f.earth (0.0 : ℝ) f.k0 (0.0 : ℝ) (0.0 : ℝ) with
      | error e => rw [hm] at hb; cases hb
      | ok m => rw [hm] at hb; cases hb; exact ell _ (ne_of_gt hk) hs m hm
  | some t =>
    simp only at hb
    split at hb
    · cases hb
    rename_i ht
    have ht' : |t| < π / 2 := by
      have := not_le.mp ht
      simpa only [num_abs, fracPi2_real] using this
    by_cases hs : f.earth.es = 0
    · obtain ⟨l, u⟩ := abs_lt.mp ht'
      simp only [if_pos (z0 hs)] at hb
      cases hm : Mercator.try_sphere (Gen.ellipsoid.Ellipsoid.a' f.earth) (0.0 : ℝ) (Num.cos t) (0.0 : ℝ) (0.0 : ℝ) with
      | error e => rw [hm] at hb; cases hb
      | ok m => rw [hm] at hb; cases hb; exact sph _ (ne_of_gt (cos_pos_of_mem_Ioo ⟨l, u⟩)) hs m hm
    · have k := (projmath.msfn_mem e0 e1 ht').1
      rw [show f.earth.e ^ 2 = f.earth.es from v.es.symm] at k
      simp only [if_neg (z1 hs)] at hb
      cases hm : Mercator.try_ellipsoid f.earth (0.0 : ℝ)
          (Gen.projmath.msfn (Num.sin t) (Num.cos t) (Gen.ellipsoid.Ellipsoid.es' f.earth)) (0.0 : ℝ) (0.0 : ℝ) with
      | error e => rw [hm] at hb; cases hb
      | ok m => rw [hm] at hb; cases hb; exact ell _ (ne_of_gt k) hs m hm

/-- `+proj=merc` on a sphere, any `+lat_ts`, from the parameters to the coordinates and back. -/
theorem merc_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_merc params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| < π / 2) (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨m, rfl, hk, hs, -⟩ := merc_build params f st hf hb
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF _ _ => ?_
  change Except.ok (Mercator.fwd_unit m (lamOf f c.x) c.y) = _ at hF
  injection hF with hF
  have r := Mercator.sphere_round_trip m hk (hs hes) (lamOf f c.x) c.y hy
  rw [hF] at r
  change Except.mapError _ (Mercator.inv_unit m x y) = _
  rw [r]; rfl

/-- `+proj=merc` on an ellipsoid with `e ≤ 0.9`: longitude and height exactly, latitude within the bound of the Newton
iteration, whenever the inverse answers. -/
theorem merc_ellipsoid_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_merc params f = .ok st)
    (hes : f.earth.es ≠ 0) (he : f.earth.e ≤ 0.9) (hg : f.geoc = false) :
    ∃ m : Mercator ℝ, st = Gen.engine.classic_step f (Mercator.toKernel m) ∧ ∀ (c d : Gen.engine.Coord ℝ)
      (lam' phi' : ℝ), |c.x| < π - 1.0e-12 → |c.y| < π / 2 →
      |sinh ((Mercator.fwd_unit m (lamOf f c.x) c.y).2 / m.k0)| ≤ 1e7 →
      Mercator.inv_unit m (Mercator.fwd_unit m (lamOf f c.x) c.y).1 (Mercator.fwd_unit m (lamOf f c.x) c.y).2 =
        .ok (lam', phi') →
      st.forward c = .ok d → st.inverse d = .ok { c with y := phi' } ∧
        |phi' - c.y| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |sinh ((Mercator.fwd_unit m (lamOf f c.x) c.y).2 / m.k0)| *
          (1 + exp (f.earth.e * artanh f.earth.e + 3e-21) / (1 - f.earth.e ^ 2)) + 5e-21 / (1 - f.earth.e ^ 2) := by
  obtain ⟨-, -, e0, -, -⟩ := frame_facts params f hf
  obtain ⟨m, rfl, hk, -, hm⟩ := merc_build params f st hf hb
  refine ⟨m, rfl, fun c d lam' phi' hx hy hs inv ok => ?_⟩
  have r := Mercator.ellipsoid_round_trip m f.earth.e (hm hes) e0 he hk _ _ lam' phi' hy hs inv
  obtain ⟨rfl, bnd⟩ := r
  refine ⟨classic_full params f hf hg _ c d phi' hx hy.le ok fun x y hF _ _ => ?_, bnd⟩
  change Except.ok (Mercator.fwd_unit m (lamOf f c.x) c.y) = _ at hF
  injection hF with hF
  rw [hF] at inv
  change Except.mapError _ (Mercator.inv_unit m x y) = _
  rw [inv]; rfl

/-- `+proj=webmerc`, with or without `+over`: from the parameters to the coordinates and back. -/
theorem webmerc_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f)
    (hb : Gen.engine.datum_ops.build "webmerc" params f = .ok (some st)) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2) (ok : st.forward c = .ok d) :
    st.inverse d = .ok c := by
  unfold Gen.engine.datum_ops.build at hb
  simp only [bind, Except.bind, pure, Except.pure] at hb
  split at hb
  · cases hb
  rename_i s hw
  cases hb
  have same := webmerc_batch.wrap_forward f _ _ hw
  rw [(same c).1] at ok
  rw [(same d).2]
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF _ _ => ?_
  obtain ⟨y', h1, h2⟩ := Gen.engine.datum_ops.WebMerc.round_trip Gen.engine.datum_ops.WebMerc.mk (lamOf f c.x) c.y hy
  have e := h1.symm.trans (show Gen.engine.datum_ops.WebMerc.forward Gen.engine.datum_ops.WebMerc.mk (lamOf f c.x) c.y =
    .ok (x, y) from hF)
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact h2

end ProjModel.Gen.projections.FullG
