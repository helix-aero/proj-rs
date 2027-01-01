import ProjProofs.Projections.Z2WrapSteps
import ProjProofs.Core.Z2WrapPipelines
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.UnitsAffine
import ProjProofs.Core.UnitsCreate
import ProjProofs.Projections.Eqc
import ProjModel.Gen.projections.eqc.s02

/-! # The steps as their parameters build them, there and back

`+lon_0`, `+pm`, `+lon_wrap`, `+over`, `+geoc`, units: whatever `Frame::from_params` accepts. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- What the theorems ask of a frame holds of every one that parameters build. -/
theorem z2_wrap_frame_built (params : Params) (f : Frame ℝ) (hf : Frame.from_params params = .ok f) :
    f.prepare = .Run ∧ f.vto_meter * f.vfr_meter = 1 ∧ f.fr_meter * f.to_meter = 1 ∧ f.earth.a' * f.earth.ra' = 1 ∧ 0 < f.factor_one_es ∧
      f.factor_one_es ≤ 1 ∧ 0 < f.earth.one_es ∧ f.earth.one_es ≤ 1 := by
  obtain ⟨v, -, -, -, hu, hv, he, -, hr⟩ := Frame.from_params_sound params f hf
  have e0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have e1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  have o : f.earth.one_es = 1 - f.earth.es := by simp [Gen.ellipsoid.Ellipsoid.one_es, one_lit]
  refine ⟨hr, by rw [mul_comm]; exact hv, hu, by rw [mul_comm]; exact v.ra, ?_, ?_, ?_, ?_⟩ <;> first | rw [he] | rw [o]
  all_goals linarith

/-- Such a frame is plain, for the pipelines, without `+over`, without `+geoc`, and with a wrap of at most 392 degrees or none. -/
theorem z2_wrap_plain_built (params : Params) (f : Frame ℝ) (hf : Frame.from_params params = .ok f) (ho : f.over = false)
    (hg : f.geoc = false) (hw : ∀ w, f.lon_wrap = some w → |w| ≤ 6.85) : Z2WrapMetres f := by
  obtain ⟨h1, h2, h3, h4, -⟩ := z2_wrap_frame_built params f hf
  exact ⟨⟨h1, ho, hg, by rw [mul_comm]; exact h2, hw⟩, h4, h3⟩

/-- `+proj=unitconvert` from its parameters, to radians and not from them, without time units, in the vertical frame by default: what the
pipelines ask, whatever `+lon_wrap`. -/
theorem z2_wrap_to_radians_built (params : Params) (f : Frame ℝ) (u : Gen.projections.conversions.UnitConvert ℝ)
    (hu : Gen.projections.conversions.UnitConvert.create params f = .ok u)
    (t1 : Gen.projections.conversions.parse_time (α := ℝ) params "t_in" = .ok none)
    (t2 : Gen.projections.conversions.parse_time (α := ℝ) params "t_out" = .ok none) (hz : f.z0 = 0) (hv : f.vfr_meter = 1)
    (hr : u.right = .Radians) (hl : u.left ≠ .Radians) : Z2WrapToRadians u := by
  obtain ⟨a, b, c1, c2, c3, c4, -, c6, cw, c7, c8⟩ := Gen.projections.conversions.UnitConvert.create_spec params f u hu
  rw [t1] at c7; rw [t2] at c8
  exact ⟨a, b, by injection c7 with h; exact h.symm, by injection c8 with h; exact h.symm, hr, hl, by rw [c4, hv], by rw [c3, hz]⟩

/-- A projection that the pipelines can end with: `eqc` on a sphere undoes itself at every point between the poles. -/
theorem z2_wrap_kernel_eqc (f : Frame ℝ) (hp : f.prepare = .Run) (hg : f.geoc = false) (k : Gen.projections.eqc.Eqc ℝ) (hr : k.rc ≠ 0) (hm : k.meridian = none) (q : Coord ℝ)
    (hy : |q.y| ≤ π / 2) : Z2WrapKernelAt f k.toKernel q :=
  ⟨hy, fun lam phi X Y enter h => by
    obtain ⟨-, -, -, t, ht, e⟩ := z2_wrap_enter f q.x q.y lam phi hp enter
    rw [latitude_gate_ok q.y hy] at ht
    cases ht
    have same : phi = q.y := by rw [e]; unfold z2_wrap_lat_in; simp [hg]
    exact Gen.projections.eqc.Eqc.round_trip_sphere k lam phi X Y hr hm (by rw [same]; exact hy) h⟩

/-- Which longitude and latitude a built step that writes longitudes accepts: 10 rad, and the poles by `1e-12` rad. -/
theorem z2_wrap_accepts (f : Frame ℝ) (hr : f.prepare = .Run) (x y : ℝ) :
    (∃ p, prepare_forward f x y = .ok p) ↔ |x| ≤ 10 ∧ |y| ≤ π / 2 + 1e-12 := by
  constructor
  · rintro ⟨⟨lam, phi⟩, h⟩
    obtain ⟨h1, -, -, t, ht, -⟩ := z2_wrap_enter f x y lam phi hr h
    refine ⟨h1, ?_⟩
    rcases latitude_gate_cases y with ⟨-, b⟩ | ⟨b, -⟩
    · rw [b] at ht; cases ht
    · exact b
  · rintro ⟨h1, h2⟩
    rcases latitude_gate_cases y with ⟨a, -⟩ | ⟨-, t, ht, -⟩
    · exact absurd h2 (not_le.mpr a)
    · have ten : ¬ (10.0 : ℝ) < |x| := by norm_num; exact h1
      unfold prepare_forward
      simp only [ht, num_isFinite, not_true, or_self, if_false, hr, reduceCtorEq, num_abs, num_gt, num_pi, num_sub, num_ofScientific, ten, bind,
        Except.bind, pure, Except.pure]
      by_cases p : π < |x| <;> by_cases g : f.geoc = true <;> by_cases ho : f.over = true <;>
        simp only [p, g, ho, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> exact ⟨_, rfl⟩

/-- `+proj=longlat`. -/
theorem z2_wrap_longlat_final (params p : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_longlat p f = .ok st) (c q : Coord ℝ) (ok : st.forward c = .ok q) :
    ∃ d, st.inverse q = .ok d ∧ Z2WrapBack f (0 - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -⟩ := z2_wrap_frame_built params f hf
  cases hb
  exact z2_wrap_longlat ⟨f⟩ c q h1 h2 ok

/-- `+proj=geogoffset`. -/
theorem z2_wrap_geogoffset_final (params p : Params) (f : Frame ℝ) (a : Gen.projections.affine.Affine ℝ)
    (hf : Frame.from_params params = .ok f) (hb : Gen.projections.affine.geogoffset_from p f = .ok a) (c q : Coord ℝ)
    (ok : a.toStep.forward c = .ok q) :
    ∃ d, a.toStep.inverse q = .ok d ∧ Z2WrapBack f (a.off.x - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -⟩ := z2_wrap_frame_built params f hf
  obtain ⟨ha, rfl, hfw, hrv, ht, -⟩ := Gen.projections.affine.geogoffset_from_spec p f a hb
  exact z2_wrap_geogoffset a ha hfw hrv ht c q h1 h2 ok

/-- `+proj=geoc`. -/
theorem z2_wrap_geoc_final (params p : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : Gen.projections.spheroid.build "geoc" p f = .ok (some st)) (c q : Coord ℝ) (ok : st.forward c = .ok q) :
    ∃ d, st.inverse q = .ok d ∧ Z2WrapBack f (0 - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -, -, -, -, h3, h4⟩ := z2_wrap_frame_built params f hf
  cases hb
  exact z2_wrap_geoc ⟨f⟩ c q h1 h2 h3 h4 ok

/-- `+proj=vertoffset`, with or without `+over`, any slope and any wrap. -/
theorem z2_wrap_vertoffset_final (params p : Params) (f : Frame ℝ) (v : Gen.projections.affine.VertOffset ℝ)
    (hf : Frame.from_params params = .ok f) (hb : Gen.projections.affine.vertoffset_from p f = .ok v) (c q : Coord ℝ)
    (ok : v.toStep.forward c = .ok q) :
    ∃ d, v.toStep.inverse q = .ok d ∧ Z2WrapBack f (f.lam0 - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -⟩ := z2_wrap_frame_built params f hf
  obtain ⟨rfl, -⟩ := Gen.projections.affine.vertoffset_from_spec p f v hb
  obtain ⟨-, -, d, -, hi, b⟩ := z2_wrap_vertoffset v c q h1 h2 ok
  exact ⟨d, hi, b⟩

/-- `+proj=molodensky` with a null shift, standard or abridged, where both ways answer. -/
theorem z2_wrap_molodensky_final (params p : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : datum_ops.molodensky p f = .ok st)
    (hx : datum_ops.required_number (α := ℝ) p "dx" = .ok 0) (hy : datum_ops.required_number (α := ℝ) p "dy" = .ok 0)
    (hz : datum_ops.required_number (α := ℝ) p "dz" = .ok 0) (ha : datum_ops.required_number (α := ℝ) p "da" = .ok 0)
    (hd : datum_ops.required_number (α := ℝ) p "df" = .ok 0) (c q d : Coord ℝ) (ok : st.forward c = .ok q) (back : st.inverse q = .ok d) :
    Z2WrapBack f (0 - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -⟩ := z2_wrap_frame_built params f hf
  exact z2_wrap_molodensky_null p f st hb hx hy hz ha hd h1 h2 c q d ok back

/-- Why `(-π, π)` is open: with `+lon_0=-1` rad, no `+pm`, no `+over` and no `+geoc`, the longitude `π` comes back as `-π`, the same meridian. -/
theorem z2_wrap_antimeridian (f : Frame ℝ) (hr : f.prepare = .Run) (ho : f.over = false) (hg : f.geoc = false) (h0 : f.lam0 = -1)
    (h1 : f.from_greenwich = 0) (hw : f.lon_wrap = none) (hv : f.vto_meter * f.vfr_meter = 1) (z t : ℝ) :
    ∃ q, LongLat.forward ⟨f⟩ ⟨π, 0, z, t⟩ = .ok q ∧ LongLat.inverse ⟨f⟩ q = .ok ⟨-π, 0, z, t⟩ := by
  have hp := pi_gt_three
  have e : angle.adjlon (π - 0 - -1) = 1 - π := by
    rw [show π - 0 - -1 = 1 - π + 2 * π * ((1 : ℤ) : ℝ) by push_cast; ring]
    exact angle.adjlon_add_turns (1 - π) 1 (by rw [abs_of_neg (by linarith)]; norm_num)
  have b : angle.adjlon (1 - π + 0 + -1) = -π := by
    rw [angle.adjlon_eq, if_pos]
    · ring
    · rw [show 1 - π + 0 + -1 = -π by ring, abs_neg, abs_of_pos pi_pos]; norm_num
  have p := prepare_forward_ok f π 0 hr hg (by rw [abs_of_pos pi_pos]) (by rw [abs_zero]; positivity)
  rw [ho, h0, h1] at p
  simp only [Bool.false_eq_true, if_false, e] at p
  refine ⟨⟨1 - π, 0, f.vfr_meter * (z + f.z0), t⟩, ?_, ?_⟩
  · unfold LongLat.forward
    simp only [p, hw, wrap_longitude, bind, Except.bind, pure, Except.pure, id_run, num_mul, num_add, Id.run]
  · rw [z2_wrap_longlat_inverse]
    unfold finish_angular
    simp only [h0, h1, ho, hg, Bool.false_eq_true, not_false_eq_true, if_true, if_false, id_run, id_pure, num_add, b, ← mul_assoc, hv, one_mul,
      add_sub_cancel_right]

end ProjModel
