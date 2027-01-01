import ProjProofs.Core.Z1Wrap
import ProjProofs.Core.ChainRound
import ProjProofs.Core.ChainRun
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.UnitsAffine
import ProjProofs.Core.UnitsCreate
import ProjProofs.Projections.FinalAMolo
import ProjModel.Gen.engine.framed.s02

/-! # `+lon_wrap` in the built steps and in pipelines -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine Gen.engine.plan Gen.projections.conversions

/-- `+proj=geogoffset` from its parameters, with any `+lon_wrap`: the point comes back. -/
theorem z1_geogoffset_final (p frameParams : Params) (f : Frame ℝ) (a : Gen.projections.affine.Affine ℝ)
    (hf : Frame.from_params frameParams = .ok f) (built : Gen.projections.affine.geogoffset_from p f = .ok a)
    (hg : f.geoc = false) (ho : f.over = false) (c q : Coord ℝ) (h1 : |c.x| < π - 1.0e-12) (h2 : |c.y| ≤ π / 2)
    (ok : a.forward' c = .ok q) : a.inverse q = .ok c := by
  obtain ⟨-, -, -, -, -, hv, -, -, hr⟩ := Frame.from_params_sound frameParams f hf
  obtain ⟨ha, hf', hfw, hrv, ht, -⟩ := Gen.projections.affine.geogoffset_from_spec p f a built
  exact z1_geogoffset_round_trip p f a ha hf' hfw hrv ht c q hr hg (by rw [mul_comm]; exact hv) ho h1 h2 ok

/-- `+proj=molodensky` with a null shift, standard or abridged, any `+lon_wrap`: where both ways answer, the point comes back. -/
theorem z1_molodensky_null_round_trip (p frameParams : Params) (frame : Frame ℝ) (step : Step ℝ)
    (hfr : Frame.from_params frameParams = .ok frame) (ok : datum_ops.molodensky p frame = .ok step)
    (hx : datum_ops.required_number (α := ℝ) p "dx" = .ok 0) (hy : datum_ops.required_number (α := ℝ) p "dy" = .ok 0)
    (hz : datum_ops.required_number (α := ℝ) p "dz" = .ok 0) (ha : datum_ops.required_number (α := ℝ) p "da" = .ok 0)
    (hf : datum_ops.required_number (α := ℝ) p "df" = .ok 0) (hg : frame.geoc = false) (ho : frame.over = false)
    (c d e : Coord ℝ) (h1 : |c.x| < π - 1.0e-12) (h2 : |c.y| ≤ π / 2)
    (hd : step.forward c = .ok d) (he : step.inverse d = .ok e) : e = c := by
  obtain ⟨-, -, -, -, -, hv, -, -, hr⟩ := Frame.from_params_sound frameParams frame hfr
  obtain ⟨i1, i2, i3⟩ := datum_ops.molodensky_null_inverse_final p frame step ok hx hy hz ha hf d e he
  obtain ⟨dx, dy, dz, da, df, form, sw, ex, ey, ez, ea, ef, -, -, rfl⟩ := datum_ops.molodensky_built p frame step ok
  obtain rfl : (0 : ℝ) = dx := Except.ok.inj (hx.symm.trans ex)
  obtain rfl : (0 : ℝ) = dy := Except.ok.inj (hy.symm.trans ey)
  obtain rfl : (0 : ℝ) = dz := Except.ok.inj (hz.symm.trans ez)
  obtain rfl : (0 : ℝ) = da := Except.ok.inj (ha.symm.trans ea)
  obtain rfl : (0 : ℝ) = df := Except.ok.inj (hf.symm.trans ef)
  change datum_ops.Molodensky.forward ⟨frame, 0, 0, 0, 0, 0, form⟩ c = .ok d at hd
  obtain ⟨lam, phi, dlam, dphi, dh, hp, hdel, e1, e2, e3, e4⟩ := datum_ops.Molodensky.forward_adds _ c d hd
  obtain ⟨n1, n2, n3⟩ := datum_ops.Molodensky.deltas_null _ lam phi c.z dlam dphi dh rfl rfl rfl rfl rfl hdel
  subst n1 n2 n3
  have h1' : |c.x| ≤ π := by norm_num at h1; linarith
  change prepare_forward frame c.x c.y = .ok (lam, phi) at hp
  rw [prepare_forward_ok frame c.x c.y hr hg h1' h2, ho] at hp
  simp only [Bool.false_eq_true, if_false, Except.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨k, hk⟩ := z1_wrap_turns frame.lon_wrap (angle.adjlon (c.x - frame.from_greenwich - frame.lam0) + 0)
  have dx' : d.x = angle.adjlon (c.x - frame.from_greenwich - frame.lam0) + 2 * π * k := by
    rw [e1]; exact hk.trans (by ring)
  unfold finish_angular at i1
  simp only [hg, ho, Bool.false_eq_true, if_false, not_false_eq_true, if_true, num_add, id_run, id_pure, dx',
    z1_leave_frame frame c.x k ho h1, Prod.mk.injEq] at i1
  have hz' : e.z = c.z := by
    rw [i2, e3, add_zero]
    show frame.vto_meter * (frame.vfr_meter * (c.z + frame.z0)) - frame.z0 = c.z
    rw [← mul_assoc, mul_comm frame.vto_meter, hv, one_mul, add_sub_cancel_right]
  obtain ⟨x, y, z, t⟩ := c
  obtain ⟨x', y', z', t'⟩ := e
  simp only at i1 i3 hz' e2 e4
  rw [i1.1, i1.2, hz', i3, e4, e2, add_zero]

/-- `+proj=unitconvert` from its parameters, without time units, not from radians: any accepted units and any `+lon_wrap` are undone by the
inverse, up to whole turns, and exactly in the turn of the wrap. -/
theorem z1_unitconvert_final (params : Params) (f : Frame ℝ) (st : Step ℝ)
    (hb : Gen.projections.conversions.build "unitconvert" params f = .ok (some st))
    (t1 : parse_time (α := ℝ) params "t_in" = .ok none) (t2 : parse_time (α := ℝ) params "t_out" = .ok none)
    (hz : f.z0 = 0) (hv : f.vfr_meter = 1) :
    ∃ u : UnitConvert ℝ, st = u.toStep ∧ u.xy_factor ≠ 0 ∧ (u.left ≠ .Radians → ∀ c q : Coord ℝ, st.forward c = .ok q →
      ∃ k : ℤ, st.inverse q = .ok { c with x := c.x + 2 * π / u.xy_factor * k } ∧
        ((∀ w, f.lon_wrap = some w → |c.x * u.xy_factor - w| < π) → st.inverse q = .ok c)) := by
  unfold Gen.projections.conversions.build at hb
  simp only [bind, Except.bind, pure, Except.pure] at hb
  cases hu : UnitConvert.create params f with
  | error e => rw [hu] at hb; cases hb
  | ok u =>
    rw [hu] at hb
    cases hb
    obtain ⟨a, b, c1, c2, c3, c4, -, c6, cw, c7, c8⟩ := UnitConvert.create_spec params f u hu
    rw [t1] at c7; rw [t2] at c8
    refine ⟨u, rfl, a, fun hl c q ok => ?_⟩
    obtain ⟨k, h1, h2⟩ := z1_unitconvert_round_trip u c q a b (by injection c7 with h; exact h.symm)
      (by injection c8 with h; exact h.symm) (fun _ => ⟨by rw [c4, hv], by rw [c3, hz]⟩) hl ok
    exact ⟨k, h1, fun h => h2 (by rw [cw]; exact h)⟩

/-- A grid or a deformation in its frame, any `+lon_wrap`: the inverse undoes the forward as soon as the bare step finds its point
back from any turn of the longitude, which is what a grid does when it reduces the longitude to its own turn. -/
theorem z1_framed_round_trip (self : framed.Framed ℝ) (c d : Coord ℝ) (h2 : self.frame.vfr_meter * self.frame.vto_meter = 1)
    (hr : self.frame.prepare = .Run) (hg : self.frame.geoc = false) (ho : self.frame.over = false)
    (hi : self.inner.input_kind = .Angular) (hout : self.inner.output_kind = .Angular)
    (hu : ∀ a b (k : ℤ), self.inner.forward a = .ok b →
      ∃ j : ℤ, self.inner.inverse { b with x := b.x + 2 * π * k } = .ok { a with x := a.x + 2 * π * j })
    (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  have h1' : |c.x| ≤ π := by norm_num at hx; linarith
  have h2' : self.frame.vto_meter * self.frame.vfr_meter = 1 := by rw [mul_comm]; exact h2
  obtain ⟨x, y, z, t⟩ := c
  unfold framed.Framed.forward framed.Framed.enter_forward at ok
  simp only [hi, num_isNan, ne_eq, not_true_eq_false, Bool.false_eq_true, or_self, if_false,
    prepare_forward_ok self.frame x y hr hg h1' hy, ho, bind, Except.bind, pure, Except.pure] at ok
  cases hb : self.inner.forward ⟨angle.adjlon (x - self.frame.from_greenwich - self.frame.lam0), y, z, t⟩ with
  | error e => rw [hb] at ok; cases ok
  | ok b =>
    rw [hb] at ok
    cases ok
    obtain ⟨k, hk⟩ := z1_wrap_turns self.frame.lon_wrap b.x
    obtain ⟨j, hj⟩ := hu _ b k hb
    have e : self.enter_inverse (self.leave_forward b) = { b with x := b.x + 2 * π * k } := by
      unfold framed.Framed.enter_inverse framed.Framed.leave_forward
      simp only [hout, num_add, num_mul, num_sub, hk, ← mul_assoc, h2', one_mul, add_sub_cancel_right]
    unfold framed.Framed.inverse
    rw [e, hj]
    unfold framed.Framed.leave_inverse finish_angular
    simp only [hi, hg, ho, ne_eq, not_true_eq_false, Bool.false_eq_true, if_false, not_false_eq_true, if_true, num_add, id_run, id_pure,
      z1_leave_frame self.frame x j ho hx, bind, Except.bind, pure, Except.pure]

/-- A step of a chain of units and axes, with any `+lon_wrap` on the conversions into radians. -/
def Z1UnitsOrAxes (s : PipeStep ℝ) : Prop :=
  (∃ a : Gen.projections.axisswap.AxisSwap ℝ, a.Valid ∧ s.inner = a.toStep) ∨
  (∃ u : UnitConvert ℝ, s.inner = u.toStep ∧ s.inverted = false ∧ u.xy_factor ≠ 0 ∧ u.z_factor ≠ 0 ∧
    u.t_in = none ∧ u.t_out = none ∧ (u.right = .Radians → u.vfr_meter = 1 ∧ u.z0 = 0) ∧ u.left ≠ .Radians)

/-- Along the path of `c`, each conversion with `+lon_wrap` receives a longitude of the turn it writes. -/
def Z1InTurn : List (PipeStep ℝ) → Coord ℝ → Prop
  | [], _ => True
  | s :: t, c => (∀ u : UnitConvert ℝ, s.inner = u.toStep → ∀ w, u.lon_wrap = some w → |c.x * u.xy_factor - w| < π) ∧
      ∀ d, stepPoint false c s = .ok d → Z1InTurn t d

private theorem z1_chain_step (s : PipeStep ℝ) (h : Z1UnitsOrAxes s) (c : Coord ℝ)
    (inside : ∀ u : UnitConvert ℝ, s.inner = u.toStep → ∀ w, u.lon_wrap = some w → |c.x * u.xy_factor - w| < π) :
    ∃ d, stepPoint false c s = .ok d ∧ stepPoint true d s = .ok c := by
  rcases h with ⟨a, ha, e⟩ | ⟨u, e, hi, hx, hz, ti, tu, hr, hl⟩
  · have f (p : Coord ℝ) : s.inner.forward p = .ok (a.permute p false) := by rw [e]; rfl
    have g (p : Coord ℝ) : s.inner.inverse p = .ok (a.permute p true) := by rw [e]; rfl
    have rt := Gen.projections.axisswap.AxisSwap.round_trip a ha c
    cases hi : s.inverted
    · exact ⟨a.permute c false, by simp [stepPoint, hi, f], by simp [stepPoint, hi, g, rt.1]⟩
    · exact ⟨a.permute c true, by simp [stepPoint, hi, g], by simp [stepPoint, hi, f, rt.2]⟩
  · have f (p : Coord ℝ) : s.inner.forward p = u.forward p := by rw [e]; rfl
    have g (p : Coord ℝ) : s.inner.inverse p = u.inverse p := by rw [e]; rfl
    obtain ⟨d, hd⟩ : ∃ d, u.forward c = .ok d := by
      unfold UnitConvert.forward UnitConvert.convert convert_time
      simp only [num_isFinite, not_true_eq_false, if_false, ti, tu, bind, Except.bind, pure, Except.pure]
      split_ifs <;> exact ⟨_, rfl⟩
    refine ⟨d, by simp [stepPoint, hi, f, hd], ?_⟩
    simp only [stepPoint, hi, Bool.false_eq_true, ne_eq, not_false_eq_true, if_true, g]
    obtain ⟨-, -, back⟩ := z1_unitconvert_round_trip u c d hx hz ti tu hr hl hd
    exact back (inside u e)

/-- A pipeline of any number of `axisswap` and `unitconvert` steps with any `+lon_wrap`: every point is answered, and comes back
when the longitudes it takes are in the turns of the wraps. -/
theorem z1_units_axes_pipeline_round_trip (p : Pipeline ℝ) (hf : p.forward_plan = plan p.steps false)
    (hi : p.inverse_plan = plan p.steps true) (hu : p.uses_stack = false) (h : ∀ s ∈ p.steps, Z1UnitsOrAxes s)
    (ho : ∀ s ∈ p.steps, s.omit_fwd = s.omit_inv) (c : Coord ℝ) (inside : Z1InTurn (ordered p.steps false).toList c) :
    ∃ e, p.forward c = .ok e ∧ p.inverse e = .ok c := by
  have haff : ∀ s ∈ p.steps, Faithful s.inner := by
    intro s hs
    rcases h s hs with ⟨a, ha, e⟩ | ⟨u, e, -⟩
    · rw [e]; exact Gen.projections.axisswap.AxisSwap.affine_faithful a ha
    · rw [e]; exact UnitConvert.affine_faithful u
  have hl : ∀ s ∈ (ordered p.steps false).toList, Z1UnitsOrAxes s := by
    intro s hs
    apply h
    unfold ordered at hs
    simp at hs
    exact hs.1
  have chain : ∀ (l : List (PipeStep ℝ)) (c : Coord ℝ), (∀ s ∈ l, Z1UnitsOrAxes s) → Z1InTurn l c →
      Undone false l c ∧ ∃ e, l.foldlM (stepPoint false) c = .ok e := by
    intro l
    induction l with
    | nil => intro c _ _; exact ⟨trivial, c, rfl⟩
    | cons s t ih =>
      intro c hs ht
      obtain ⟨d, h1, h2⟩ := z1_chain_step s (hs s (by simp)) c ht.1
      obtain ⟨u, e, he⟩ := ih d (fun s' hs' => hs s' (by simp [hs'])) (ht.2 d h1)
      refine ⟨?_, e, ?_⟩
      · intro d' hd'
        rw [h1] at hd'
        cases hd'
        exact ⟨h2, u⟩
      · rw [List.foldlM_cons, h1]
        exact he
  obtain ⟨u, e, he⟩ := chain _ c hl inside
  have fw : p.forward c = .ok e := by
    have : p.forward c = run p.forward_plan c := by
      unfold Pipeline.forward
      simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
    rw [this, hf, plan_correct p.steps false haff, he]
  exact ⟨e, fw, pipeline_round_trip p hf hi hu haff ho c e u fw⟩

/-- `push +v_3`, `unitconvert` with any `+lon_wrap`, `pop +v_3`: the longitude comes out in the turn of the wrap, the height as it went
in; the inverse gives the point back when its longitude was in that turn. -/
theorem z1_push_unitconvert_pop (p : Pipeline ℝ) (hfp : p.forward_plan = plan p.steps false)
    (hip : p.inverse_plan = plan p.steps true) (hu : p.uses_stack = true)
    (s0 s1 s2 s3 : Array ℝ) (hst : p.stack = ⟨#[s0, s1, s2, s3]⟩) (n1 n2 n3 : String) (u : UnitConvert ℝ)
    (hS : p.steps = #[⟨n1, false, false, false, (PushPop.mk #[false, false, true, false] .Push).toStep⟩,
      ⟨n2, false, false, false, u.toStep⟩, ⟨n3, false, false, false, (PushPop.mk #[false, false, true, false] .Pop).toStep⟩])
    (hk : u.xy_factor ≠ 0) (ti : u.t_in = none) (tu : u.t_out = none) (hl : u.left ≠ .Radians) (hright : u.right = .Radians)
    (c : Coord ℝ) (inside : ∀ w, u.lon_wrap = some w → |c.x * u.xy_factor - w| < π) :
    p.forward c = .ok ⟨wrap_longitude u.lon_wrap (c.x * u.xy_factor), c.y * u.xy_factor, c.z, c.t⟩ ∧
      p.inverse ⟨wrap_longitude u.lon_wrap (c.x * u.xy_factor), c.y * u.xy_factor, c.z, c.t⟩ = .ok c := by
  obtain ⟨z', hd⟩ : ∃ z', u.forward c = .ok ⟨wrap_longitude u.lon_wrap (c.x * u.xy_factor), c.y * u.xy_factor, z', c.t⟩ := by
    unfold UnitConvert.forward UnitConvert.convert convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, hright, if_true]
    exact ⟨_, rfl⟩
  have hb (q : Coord ℝ) : u.inverse q = .ok ⟨q.x * (1 / u.xy_factor), q.y * (1 / u.xy_factor), q.z * (1 / u.z_factor), q.t⟩ := by
    unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, hl, num_mul, num_div, num_ofScientific, id_run, id_pure, pure, Except.pure, if_false]
    norm_num
  have e1 (x : ℝ) : x * u.xy_factor * (1 / u.xy_factor) = x := by field_simp
  have w0 := z1_wrap_inside u.lon_wrap (c.x * u.xy_factor) inside
  have faith : FaithfulStack u.toStep := by
    intro inv a h
    obtain ⟨good, eq⟩ := UnitConvert.affine_faithful u inv a h
    refine ⟨good, fun q st => ?_⟩
    cases inv
    · have : u.toStep.forward q = .ok (a.apply q) := by simpa using eq q
      show (u.toStep.forward q >>= fun t => pure (t, st)) = _
      rw [this]; rfl
    · have : u.toStep.inverse q = .ok (a.apply q) := by simpa using eq q
      show (u.toStep.inverse q >>= fun t => pure (t, st)) = _
      rw [this]; rfl
  have := push_step_pop p hfp hip hu false false true false s0 s1 s2 s3 hst n1 n2 n3 u.toStep hS faith
    (fun q st => by
      show (u.toStep.forward q >>= fun t => pure (t, st)) = _
      cases u.toStep.forward q <;> rfl)
    (fun q st => by
      show (u.toStep.inverse q >>= fun t => pure (t, st)) = _
      cases u.toStep.inverse q <;> rfl)
    c _ _ hd (hb _) (by simp [guarded, w0, hk])
  simpa [guarded] using this

end ProjModel
