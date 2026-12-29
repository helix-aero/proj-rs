import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.Ellipsoid
import ProjProofs.Core.RoundTripBounds
import ProjProofs.Projections.Healpix
import ProjProofs.Projections.Rhealpix
import ProjProofs.Projections.ModelsHealpix
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.healpix.s02

/-! # Final round trips from the parameters: `healpix` and `rhealpix`, sphere or ellipsoid -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FinalBd

open Real LemmasB LotC

/-- The longitude a kernel receives. -/
noncomputable def lamIn (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The longitude the step returns for a kernel longitude. -/
noncomputable def lamOut (f : Gen.engine.Frame ℝ) (lam : ℝ) : ℝ :=
  if f.over then lam + f.from_greenwich + f.lam0 else Gen.angle.adjlon (lam + f.from_greenwich + f.lam0)

/-- The classic step in any frame with consistent units and no `+geoc`. -/
private theorem step_split (f : Gen.engine.Frame ℝ) (ha : f.earth.a * f.earth.ra = 1)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run)
    (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d) :
    ∃ x y, K.forward (lamIn f c.x) c.y = .ok (x, y) ∧ x = (f.to_meter * d.x - f.x0) * f.earth.ra ∧
      (Gen.engine.classic_step f K).inverse d =
        Except.map (fun p => (⟨lamOut f p.1, p.2, c.z, c.t⟩ : Gen.engine.Coord ℝ)) (K.inverse x y) ∧
      lamOut f (lamIn f c.x) = c.x := by
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamIn f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f (lamIn f c.x) c.y = (lamOut f (lamIn f c.x), c.y) := by
    unfold Gen.engine.finish_angular lamOut
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  change Gen.engine.Classic.forward ⟨f, K, none⟩ c = .ok d at ok
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : K.forward (lamIn f c.x) c.y with
  | error err => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    refine ⟨x, y, rfl, (cancel x f.x0).symm, ?_, b1⟩
    show Gen.engine.Classic.inverse ⟨f, K, none⟩ _ = _
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', cancel, hg, num_add, bind, Except.bind, pure, Except.pure]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    cases hI : K.inverse x y with
    | error err => rfl
    | ok q =>
      obtain ⟨l, q⟩ := q
      simp only [Except.map, lamOut]
      cases ho : f.over <;> simp [Gen.engine.finish_angular, ho, hg, hz]

/-- What `healpix::build` runs: the frame of the parameters, or that frame on another valid ellipsoid. -/
private theorem placed_frame (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (p : Gen.engine.Frame ℝ)
    (hp : p = f ∨ ∃ a es o, Gen.ellipsoid.Ellipsoid.try_from_a_es a es = .ok o ∧ p = { f with earth := o })
    (K : Gen.engine.Kernel ℝ) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step p K).forward c = .ok d) :
    ∃ x y, K.forward (lamIn f c.x) c.y = .ok (x, y) ∧
      (Gen.engine.classic_step p K).inverse d =
        Except.map (fun q => (⟨lamOut f q.1, q.2, c.z, c.t⟩ : Gen.engine.Coord ℝ)) (K.inverse x y) ∧
      lamOut f (lamIn f c.x) = c.x := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  rcases hp with rfl | ⟨a, es, o, ho, rfl⟩
  · have ha : p.earth.a * p.earth.ra = 1 := by rw [mul_comm]; exact v.ra
    obtain ⟨x, y, h1, -, h2, h3⟩ := step_split p ha hu hv hr hg K c d hx hy ok
    exact ⟨x, y, h1, h2, h3⟩
  · have vo := ((Gen.ellipsoid.Ellipsoid.try_from_a_es_spec a es).1 o ho).1
    have ha : o.a * o.ra = 1 := by rw [mul_comm]; exact vo.ra
    obtain ⟨x, y, h1, -, h2, h3⟩ := step_split { f with earth := o } ha hu hv hr hg K c d hx hy ok
    exact ⟨x, y, h1, h2, h3⟩

/-- The authalic latitude `healpix` puts on its sphere: the latitude itself when `es = 0`. -/
noncomputable def authOf (f : Gen.engine.Frame ℝ) (t : ℝ) : ℝ :=
  if Num.eq f.earth.es' (0.0 : ℝ) then t
  else Gen.projmath.authalic_forward t (Num.sin t) f.earth.n' f.earth.e' f.earth.one_es
    (Gen.projmath.authalic_q (α := ℝ) 1.0 f.earth.e' (Gen.ellipsoid.Ellipsoid.one_es f.earth))

/-- The kernel `healpix::build` stores, and the frame it puts it in. -/
private theorem built_h (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : healpix.build "healpix" params f = .ok (some st)) :
    ∃ o : healpix.Healpix ℝ, ∃ p : Gen.engine.Frame ℝ, st = Gen.engine.classic_step p o.toKernel ∧
      (p = f ∨ ∃ a es e, Gen.ellipsoid.Ellipsoid.try_from_a_es a es = .ok e ∧ p = { f with earth := e }) ∧
      o.n = f.earth.n' ∧ (∀ t, o.auth_forward t = authOf f t) ∧ o.rhealpix = false := by
  unfold healpix.build at hb
  by_cases he : Num.eq f.earth.es' (0.0 : ℝ)
  · simp only [he, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind, Except.bind, pure,
      Except.pure] at hb
    generalize Gen.engine.Params.radians (α := ℝ) params _ = r at hb
    cases r with
    | error e => simp only [reduceCtorEq] at hb
    | ok r =>
      simp only [Except.ok.injEq, Option.some.injEq] at hb
      exact ⟨_, f, hb.symm, .inl rfl, rfl, (fun t => by simp [authOf, he, healpix.Healpix.auth_forward]), rfl⟩
  · simp only [he, not_false_eq_true, decide_true, ite_true, bind, Except.bind, pure, Except.pure] at hb
    generalize hq : Gen.projmath.authalic_q (α := ℝ) 1.0 f.earth.e' (Gen.ellipsoid.Ellipsoid.one_es f.earth) = qp at hb
    cases ht : Gen.ellipsoid.Ellipsoid.try_from_a_es (f.earth.a' * Num.sqrt ((0.5 : ℝ) * qp)) f.earth.es' with
    | error e => rw [ht] at hb; simp only [Except.mapError, reduceCtorEq] at hb
    | ok o =>
      rw [ht] at hb
      simp only [Except.mapError] at hb
      generalize Gen.engine.Params.radians (α := ℝ) params _ = r at hb
      cases r with
      | error e => simp only [reduceCtorEq] at hb
      | ok r =>
        simp only [Except.ok.injEq, Option.some.injEq] at hb
        exact ⟨_, { f with earth := o }, hb.symm, .inr ⟨_, _, o, ht, rfl⟩, rfl, (fun t => by simp [authOf, he, hq, healpix.Healpix.auth_forward]), rfl⟩

private theorem built_r (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : healpix.build "rhealpix" params f = .ok (some st)) :
    ∃ o : healpix.Healpix ℝ, ∃ p : Gen.engine.Frame ℝ, st = Gen.engine.classic_step p o.toKernel ∧
      (p = f ∨ ∃ a es e, Gen.ellipsoid.Ellipsoid.try_from_a_es a es = .ok e ∧ p = { f with earth := e }) ∧
      o.n = f.earth.n' ∧ (∀ t, o.auth_forward t = authOf f t) ∧ o.rhealpix = true ∧ 0 ≤ o.north_square ∧ o.north_square ≤ 3 ∧
      0 ≤ o.south_square ∧ o.south_square ≤ 3 := by
  unfold healpix.build at hb
  by_cases he : Num.eq f.earth.es' (0.0 : ℝ)
  · simp only [he, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind, Except.bind, pure,
      Except.pure] at hb
    cases hn : healpix.square (α := ℝ) params "north_square" with
    | error e => rw [hn] at hb; simp only [reduceCtorEq] at hb
    | ok n =>
      cases hs : healpix.square (α := ℝ) params "south_square" with
      | error e => rw [hn, hs] at hb; simp only [reduceCtorEq] at hb
      | ok s =>
        rw [hn, hs] at hb
        simp only [Except.ok.injEq, Option.some.injEq] at hb
        have b1 := healpix.square_ok params _ n hn
        have b2 := healpix.square_ok params _ s hs
        exact ⟨_, f, hb.symm, .inl rfl, rfl, (fun t => by simp [authOf, he, healpix.Healpix.auth_forward]), rfl, b1.1, b1.2, b2.1, b2.2⟩
  · simp only [he, not_false_eq_true, decide_true, ite_true, bind, Except.bind, pure, Except.pure] at hb
    generalize hq : Gen.projmath.authalic_q (α := ℝ) 1.0 f.earth.e' (Gen.ellipsoid.Ellipsoid.one_es f.earth) = qp at hb
    cases ht : Gen.ellipsoid.Ellipsoid.try_from_a_es (f.earth.a' * Num.sqrt ((0.5 : ℝ) * qp)) f.earth.es' with
    | error e => rw [ht] at hb; simp only [Except.mapError, reduceCtorEq] at hb
    | ok o =>
      rw [ht] at hb
      simp only [Except.mapError] at hb
      cases hn : healpix.square (α := ℝ) params "north_square" with
      | error e => rw [hn] at hb; simp only [reduceCtorEq] at hb
      | ok n =>
        cases hs : healpix.square (α := ℝ) params "south_square" with
        | error e => rw [hn, hs] at hb; simp only [reduceCtorEq] at hb
        | ok s =>
          rw [hn, hs] at hb
          simp only [Except.ok.injEq, Option.some.injEq] at hb
          have b1 := healpix.square_ok params _ n hn
          have b2 := healpix.square_ok params _ s hs
          exact ⟨_, { f with earth := o }, hb.symm, .inr ⟨_, _, o, ht, rfl⟩, rfl, (fun t => by simp [authOf, he, hq, healpix.Healpix.auth_forward]), rfl, b1.1, b1.2, b2.1, b2.2⟩

/-- `+proj=healpix`, sphere or ellipsoid: longitude exact, latitude within `1600 n^7`. -/
theorem healpix_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : healpix.build "healpix" params f = .ok (some st))
    (hn : |f.earth.n'| < 1 / 100) (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| ≤ π / 2) (hl : |lamIn f c.x| ≤ π)
    (ha : |authOf f c.y| < π / 2)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) :
    e.x = c.x ∧ |e.y - c.y| ≤ 1600 * |f.earth.n'| ^ 7 ∧ e.z = c.z ∧ e.t = c.t := by
  obtain ⟨o, p, rfl, hp, on, au, hh⟩ := built_h params f st hb
  obtain ⟨x, y, hF, hI, hb'⟩ := placed_frame params f hf hg p hp _ c d hx hy ok
  rw [hI] at inv
  cases hK : o.toKernel.inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok q =>
    rw [hK] at inv
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    have h := abs_le.mp hl
    have hq := healpix.Healpix.back o hh h.1 h.2 (au c.y ▸ ha) q hF hK
    subst hq
    refine ⟨hb', ?_, rfl, rfl⟩
    rw [← on]
    exact healpix.Healpix.latitude_near o (on ▸ hn) c.y

/-- `+proj=rhealpix`, sphere or ellipsoid, away from the edges of the polar triangles. -/
theorem rhealpix_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : healpix.build "rhealpix" params f = .ok (some st))
    (hn : |f.earth.n'| < 1 / 100) (hg : f.geoc = false) (c d e : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| ≤ π / 2) (hl : |lamIn f c.x| ≤ π)
    (ha : |authOf f c.y| < π / 2)
    (hq : let q := healpix.healpix_sphere (lamIn f c.x) (authOf f c.y)
      |q.2| ≤ π / 4 ∨ π / 4 < |q.2| ∧ ∃ k : ℤ, 0 ≤ k ∧ k ≤ 3 ∧ |q.1 - healpix.tip k| + healpix.EPS < π / 2 - |q.2|)
    (ok : st.forward c = .ok d) (inv : st.inverse d = .ok e) :
    e.x = c.x ∧ |e.y - c.y| ≤ 1600 * |f.earth.n'| ^ 7 ∧ e.z = c.z ∧ e.t = c.t := by
  obtain ⟨o, p, rfl, hp, on, au, r, n0, n1, s0, s1⟩ := built_r params f st hb
  obtain ⟨x, y, hF, hI, hb'⟩ := placed_frame params f hf hg p hp _ c d hx hy ok
  rw [hI] at inv
  cases hK : o.toKernel.inverse x y with
  | error err => rw [hK] at inv; cases inv
  | ok q =>
    rw [hK] at inv
    simp only [Except.map, Except.ok.injEq] at inv
    subst inv
    have h := abs_le.mp hl
    have hr := healpix.Rhealpix.back o r n0 n1 s0 s1 h.1 h.2 (au c.y ▸ ha) _ rfl (by rw [au]; exact hq) q hF hK
    subst hr
    refine ⟨hb', ?_, rfl, rfl⟩
    rw [← on]
    exact healpix.Healpix.latitude_near o (on ▸ hn) c.y

end ProjModel.Gen.projections.FinalBd
