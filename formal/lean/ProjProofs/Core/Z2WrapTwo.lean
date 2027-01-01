import ProjProofs.Core.Z2WrapFrame
import ProjProofs.Projections.Conversions
import ProjModel.Gen.projections.affine.s02
import ProjModel.Gen.engine.framed.s02

/-! # Two `+lon_wrap` for one place

The same step with two different wraps writes the same place: the same point, its longitude whole turns away. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- Any two wraps, or a wrap and none: whole turns apart. -/
theorem z2_wrap_two_turns (v w : Option ℝ) (l : ℝ) : ∃ k : ℤ, wrap_longitude w l = wrap_longitude v l + 2 * π * k := by
  obtain ⟨i, hi⟩ := z1_wrap_turns v l
  obtain ⟨j, hj⟩ := z1_wrap_turns w l
  exact ⟨j - i, by rw [hi, hj]; push_cast; ring⟩

/-- The two write the same number exactly when what the first writes is in the turn of the second: it is enough by `1e-12` rad, and nothing
farther than `1e-12` rad outside will do. -/
theorem z2_wrap_two_same (v w l : ℝ) :
    (|wrap_longitude (some v) l - w| < π - 1.0e-12 → wrap_longitude (some w) l = wrap_longitude (some v) l) ∧
      (wrap_longitude (some w) l = wrap_longitude (some v) l → |wrap_longitude (some v) l - w| < π + 1.0e-12) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := z2_wrap_two_turns (some v) (some w) l
    have r := (wrap_longitude_spec w l).2
    rw [hk] at r
    rw [hk, z2_wrap_zero_turns w _ k h r]; simp
  · intro h
    rw [← h]
    exact (wrap_longitude_spec w l).2

/-- Two wraps less than a turn apart: one turn apart at most, for every longitude. -/
theorem z2_wrap_two_near (v w l : ℝ) (h : |w - v| < 2 * π - 2.0e-12) :
    ∃ k : ℤ, |k| ≤ 1 ∧ wrap_longitude (some w) l = wrap_longitude (some v) l + 2 * π * k := by
  obtain ⟨k, hk⟩ := z2_wrap_two_turns (some v) (some w) l
  have a := (wrap_longitude_spec v l).2
  have b := (wrap_longitude_spec w l).2
  rw [hk] at b
  rw [abs_lt] at a b h
  norm_num at a b h
  have p3 := pi_gt_three
  have up : (k : ℝ) < 2 := by nlinarith
  have lo : (-2 : ℝ) < k := by nlinarith
  have a1 : k < 2 := by exact_mod_cast up
  have a2 : -2 < k := by exact_mod_cast lo
  exact ⟨k, by rw [abs_le]; omega, hk⟩

/-- A wrap and the same one whole turns further: the longitudes written are as many turns apart, off the edge of the turn. -/
theorem z2_wrap_two_names (w l : ℝ) (k : ℤ) (h : |wrap_longitude (some w) l - w| < π - 1.0e-12) :
    wrap_longitude (some (w + 2 * π * k)) l = wrap_longitude (some w) l + 2 * π * k := by
  obtain ⟨j, hj⟩ := z2_wrap_two_turns (some w) (some (w + 2 * π * k)) l
  have r := (wrap_longitude_spec (w + 2 * π * k) l).2
  rw [hj] at r ⊢
  have e : j - k = 0 := by
    refine z2_wrap_zero_turns w _ (j - k) h ?_
    convert r using 2
    push_cast; ring
  rw [show j = k by omega]

/-- A wrap after another: the last one wins; the same twice is once. -/
theorem z2_wrap_twice (v : Option ℝ) (w l : ℝ) :
    wrap_longitude (some w) (wrap_longitude (some w) l) = wrap_longitude (some w) l ∧
      (|wrap_longitude (some w) l - w| < π - 1.0e-12 → wrap_longitude (some w) (wrap_longitude v l) = wrap_longitude (some w) l) := by
  have e (l : ℝ) : wrap_longitude (some w) l = w + angle.adjlon (l - w) := by simp [wrap_longitude]
  constructor
  · rw [e (wrap_longitude (some w) l), e l, add_sub_cancel_left, angle.adjlon_idem]
  · intro h
    obtain ⟨i, hi⟩ := z1_wrap_turns v l
    obtain ⟨j, hj⟩ := z1_wrap_turns (some w) (wrap_longitude v l)
    obtain ⟨m, hm⟩ := z1_wrap_turns (some w) l
    have r := (wrap_longitude_spec w (wrap_longitude v l)).2
    have g : wrap_longitude (some w) (wrap_longitude v l) = wrap_longitude (some w) l + 2 * π * ((i + j - m : ℤ) : ℝ) := by
      rw [hj, hi, hm]; push_cast; ring
    rw [g] at r
    rw [g, z2_wrap_zero_turns w _ _ h r]; simp

/-! ## The steps -/

/-- The same answer but for whole turns of the longitude: both refuse with the same error, or both give a point. -/
def Z2WrapSamePlace (a b : Except TransformError (Coord ℝ)) : Prop :=
  (∃ e, a = .error e ∧ b = .error e) ∨ ∃ p, ∃ k : ℤ, a = .ok p ∧ b = .ok { p with x := p.x + 2 * π * k }

private theorem same_place (f : Frame ℝ) (x y : ℝ) (v w : Option ℝ) (g : ℝ × ℝ → Option ℝ → Except TransformError (Coord ℝ))
    (hg : ∀ p, ∃ l : ℝ, ∃ c : Coord ℝ, ∀ o, g p o = .ok { c with x := wrap_longitude o l }) :
    Z2WrapSamePlace (prepare_forward f x y >>= fun p => g p v) (prepare_forward f x y >>= fun p => g p w) := by
  cases hp : prepare_forward f x y with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok p =>
    obtain ⟨l, c, h⟩ := hg p
    obtain ⟨k, hk⟩ := z2_wrap_two_turns v w l
    exact Or.inr ⟨{ c with x := wrap_longitude v l }, k, h v, by
      show g p w = _
      rw [h w, hk]⟩

/-- `longlat` with one wrap or another, on every point: the same place, the same error; and the same inverse, which reads no wrap. -/
theorem z2_wrap_two_longlat (f : Frame ℝ) (v w : Option ℝ) (c : Coord ℝ) :
    Z2WrapSamePlace (LongLat.forward ⟨{ f with lon_wrap := v }⟩ c) (LongLat.forward ⟨{ f with lon_wrap := w }⟩ c) ∧
      LongLat.inverse ⟨{ f with lon_wrap := v }⟩ c = LongLat.inverse ⟨{ f with lon_wrap := w }⟩ c :=
  ⟨same_place f c.x c.y v w (fun p o => .ok ⟨wrap_longitude o p.1, p.2, f.vfr_meter * (c.z + f.z0), c.t⟩)
    (fun p => ⟨p.1, ⟨0, p.2, f.vfr_meter * (c.z + f.z0), c.t⟩, fun o => rfl⟩), rfl⟩

/-- `geoc`. -/
theorem z2_wrap_two_geoc (f : Frame ℝ) (v w : Option ℝ) (c : Coord ℝ) :
    Z2WrapSamePlace (Gen.projections.spheroid.Geoc.forward ⟨{ f with lon_wrap := v }⟩ c)
        (Gen.projections.spheroid.Geoc.forward ⟨{ f with lon_wrap := w }⟩ c) ∧
      Gen.projections.spheroid.Geoc.inverse ⟨{ f with lon_wrap := v }⟩ c =
        Gen.projections.spheroid.Geoc.inverse ⟨{ f with lon_wrap := w }⟩ c := by
  refine ⟨?_, rfl⟩
  unfold Gen.projections.spheroid.Geoc.forward
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false]
  exact same_place f c.x c.y v w (fun p o => .ok ⟨wrap_longitude o p.1, geographic_to_geocentric p.2 f.earth.one_es,
    f.vfr_meter * (c.z + f.z0), c.t⟩)
    (fun p => ⟨p.1, ⟨0, geographic_to_geocentric p.2 f.earth.one_es, f.vfr_meter * (c.z + f.z0), c.t⟩, fun o => rfl⟩)

/-- `geogoffset`. -/
theorem z2_wrap_two_geogoffset (a : Gen.projections.affine.Affine ℝ) (ha : a.angular = true) (v w : Option ℝ) (c : Coord ℝ) :
    Z2WrapSamePlace (Gen.projections.affine.Affine.forward' { a with frame := { a.frame with lon_wrap := v } } c)
        (Gen.projections.affine.Affine.forward' { a with frame := { a.frame with lon_wrap := w } } c) ∧
      Gen.projections.affine.Affine.inverse { a with frame := { a.frame with lon_wrap := v } } c =
        Gen.projections.affine.Affine.inverse { a with frame := { a.frame with lon_wrap := w } } c := by
  refine ⟨?_, rfl⟩
  unfold Gen.projections.affine.Affine.forward'
  simp only [ha, if_true]
  have h := same_place a.frame c.x c.y v w (fun p o =>
      let s := Gen.projections.affine.apply_forward a.forward a.off ⟨p.1, p.2, c.z, c.t⟩
      .ok ⟨wrap_longitude o s.x, s.y, a.frame.vfr_meter * (s.z + a.frame.z0), s.t⟩)
    (fun p => ⟨(Gen.projections.affine.apply_forward a.forward a.off ⟨p.1, p.2, c.z, c.t⟩).x,
      ⟨0, (Gen.projections.affine.apply_forward a.forward a.off ⟨p.1, p.2, c.z, c.t⟩).y,
        a.frame.vfr_meter * ((Gen.projections.affine.apply_forward a.forward a.off ⟨p.1, p.2, c.z, c.t⟩).z + a.frame.z0),
        (Gen.projections.affine.apply_forward a.forward a.off ⟨p.1, p.2, c.z, c.t⟩).t⟩, fun o => rfl⟩)
  exact h

private theorem one_name_turns (l : ℝ) : ∃ i : ℤ, Gen.projections.affine.one_name (angle.adjlon l) = l + 2 * π * i := by
  obtain ⟨k, hk⟩ := angle.adjlon_congr l
  unfold Gen.projections.affine.one_name
  split_ifs
  · refine ⟨1 - k, ?_⟩
    have e : (Rs.tau : ℝ) = 2 * π := by show (2.0 : ℝ) * π = 2 * π; norm_num
    rw [hk, e]; push_cast; simp only [num_add]; ring
  · exact ⟨-k, by rw [hk]; push_cast; ring⟩

private theorem offset_wrap (a : Gen.projections.affine.VertOffset ℝ) (v w : Option ℝ) (phi lam : ℝ) :
    ∃ j : ℤ, Gen.projections.affine.VertOffset.offset { a with frame := { a.frame with lon_wrap := w } } phi lam =
      Gen.projections.affine.VertOffset.offset { a with frame := { a.frame with lon_wrap := v } } phi lam +
        a.slope_lon * a.nu0 * (2 * π * j) * cos phi ∧ (v.isSome = w.isSome ∨ a.frame.over = false → j = 0) := by
  obtain ⟨i, hi⟩ := one_name_turns lam
  unfold Gen.projections.affine.VertOffset.offset
  cases ho : a.frame.over <;> cases v <;> cases w <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_true, if_false,
    num_mul, num_add, num_sub, num_cos, ho, not_false_eq_true, not_true_eq_false, or_true, or_false, or_self, true_or]
  · exact ⟨0, by simp, fun _ => rfl⟩
  · exact ⟨0, by simp, fun _ => rfl⟩
  · exact ⟨0, by simp, fun _ => rfl⟩
  · exact ⟨0, by simp, fun _ => rfl⟩
  · exact ⟨0, by simp, fun _ => rfl⟩
  · exact ⟨i, by rw [hi]; ring, by simp⟩
  · exact ⟨-i, by rw [hi]; push_cast; ring, by simp⟩
  · exact ⟨0, by simp, fun _ => rfl⟩

/-- `vertoffset`: the height written is the same too, for two wraps, with or without `+over`, and for a wrap and none without `+over`. With
`+over`, a wrap and none give heights that differ by the slope in longitude over whole turns: without a wrap the longitude is not reduced. -/
theorem z2_wrap_two_vertoffset (a : Gen.projections.affine.VertOffset ℝ) (hr : a.frame.prepare = .Run) (v w : Option ℝ) (c : Coord ℝ) :
    (∃ e, Gen.projections.affine.VertOffset.forward { a with frame := { a.frame with lon_wrap := v } } c = .error e ∧
        Gen.projections.affine.VertOffset.forward { a with frame := { a.frame with lon_wrap := w } } c = .error e) ∨
      ∃ p, ∃ k j : ℤ, Gen.projections.affine.VertOffset.forward { a with frame := { a.frame with lon_wrap := v } } c = .ok p ∧
        Gen.projections.affine.VertOffset.forward { a with frame := { a.frame with lon_wrap := w } } c =
          .ok ⟨p.x + 2 * π * k, p.y, p.z + a.frame.vfr_meter * (a.slope_lon * a.nu0 * (2 * π * j) * cos p.y), p.t⟩ ∧
        (v.isSome = w.isSome ∨ a.frame.over = false → j = 0) := by
  have e (o : Option ℝ) : prepare_forward { a.frame with lon_wrap := o } c.x c.y = prepare_forward a.frame c.x c.y := rfl
  unfold Gen.projections.affine.VertOffset.forward
  simp only [e]
  cases hp : prepare_forward a.frame c.x c.y with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok p =>
    obtain ⟨lam, phi⟩ := p
    obtain ⟨-, -, r, -⟩ := z2_wrap_enter a.frame c.x c.y lam phi hr hp
    obtain ⟨j, hj, j0⟩ := offset_wrap a v w phi lam
    obtain ⟨k, hk⟩ := z2_wrap_two_turns v w (lam + a.frame.lam0)
    refine Or.inr ⟨_, k, j, rfl, ?_, ?_⟩
    · simp only [num_mul, num_add, hk, hj, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Coord.mk.injEq, true_and, and_true]
      ring
    · exact j0

/-- The inverse of `vertoffset` with two wraps is one function, and so it is with a wrap and none without `+over`. -/
theorem z2_wrap_two_vertoffset_inverse (a : Gen.projections.affine.VertOffset ℝ) (v w : Option ℝ) (c : Coord ℝ)
    (h : v.isSome = w.isSome ∨ a.frame.over = false) :
    Gen.projections.affine.VertOffset.inverse { a with frame := { a.frame with lon_wrap := v } } c =
      Gen.projections.affine.VertOffset.inverse { a with frame := { a.frame with lon_wrap := w } } c := by
  have same (l : ℝ) : Gen.projections.affine.VertOffset.offset { a with frame := { a.frame with lon_wrap := v } } c.y l =
      Gen.projections.affine.VertOffset.offset { a with frame := { a.frame with lon_wrap := w } } c.y l := by
    obtain ⟨j, hj, j0⟩ := offset_wrap a v w c.y l
    rw [hj, j0 h]; simp
  obtain ⟨L, hL⟩ : ∃ L, L = (if ¬ a.frame.over = true then angle.adjlon (c.x - a.frame.lam0) else c.x - a.frame.lam0) := ⟨_, rfl⟩
  have out (o : Option ℝ) : Gen.projections.affine.VertOffset.inverse { a with frame := { a.frame with lon_wrap := o } } c =
      .ok ⟨(Gen.projections.affine.finish_angular a.frame L c.y).1, (Gen.projections.affine.finish_angular a.frame L c.y).2,
        a.frame.vto_meter * c.z - a.frame.z0 -
          Gen.projections.affine.VertOffset.offset { a with frame := { a.frame with lon_wrap := o } } c.y L, c.t⟩ := by
    rw [hL]
    unfold Gen.projections.affine.VertOffset.inverse
    simp only [num_sub, num_mul]
    split_ifs <;> rfl
  rw [out v, out w, same L]

/-- `unitconvert`. -/
theorem z2_wrap_two_unitconvert (u : Gen.projections.conversions.UnitConvert ℝ) (v w : Option ℝ) (c : Coord ℝ) :
    Z2WrapSamePlace (Gen.projections.conversions.UnitConvert.forward { u with lon_wrap := v } c)
        (Gen.projections.conversions.UnitConvert.forward { u with lon_wrap := w } c) ∧
      Gen.projections.conversions.UnitConvert.inverse { u with lon_wrap := v } c =
        Gen.projections.conversions.UnitConvert.inverse { u with lon_wrap := w } c := by
  refine ⟨?_, rfl⟩
  cases time : Gen.projections.conversions.convert_time c.t u.t_in u.t_out with
  | error e =>
    left
    unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
    simp only [time, bind, Except.bind]
    first | exact ⟨_, rfl, rfl⟩ | trivial
  | ok t =>
  right
  by_cases h : u.right = .Radians
  · obtain ⟨k, hk⟩ := z2_wrap_two_turns v w (c.x * u.xy_factor)
    refine ⟨⟨wrap_longitude v (c.x * u.xy_factor), c.y * u.xy_factor, u.vfr_meter * (c.z * u.z_factor + u.z0),
      t⟩, k, ?_, ?_⟩
    · unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
      simp only [time, bind, Except.bind, num_mul, num_add, id_run, id_pure, pure, Except.pure, h, if_true]
    · unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
      simp only [time, bind, Except.bind, num_mul, num_add, id_run, id_pure, pure, Except.pure, h, if_true, hk]
  · refine ⟨⟨c.x * u.xy_factor, c.y * u.xy_factor, c.z * u.z_factor, t⟩, 0, ?_, ?_⟩
    · unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
      simp only [time, bind, Except.bind, num_mul, num_add, id_run, id_pure, pure, Except.pure, h, if_false]
    · unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
      simp only [time, bind, Except.bind, num_mul, num_add, id_run, id_pure, pure, Except.pure, h, if_false, Int.cast_zero, mul_zero, add_zero]

/-- A grid or a deformation in its frame. -/
theorem z2_wrap_two_framed (s : Step ℝ) (f : Frame ℝ) (hout : s.output_kind = .Angular) (v w : Option ℝ) (c : Coord ℝ) :
    Z2WrapSamePlace (framed.Framed.forward ⟨s, { f with lon_wrap := v }⟩ c) (framed.Framed.forward ⟨s, { f with lon_wrap := w }⟩ c) ∧
      framed.Framed.inverse ⟨s, { f with lon_wrap := v }⟩ c = framed.Framed.inverse ⟨s, { f with lon_wrap := w }⟩ c := by
  refine ⟨?_, rfl⟩
  have e : framed.Framed.enter_forward ⟨s, { f with lon_wrap := v }⟩ c = framed.Framed.enter_forward ⟨s, { f with lon_wrap := w }⟩ c := rfl
  unfold framed.Framed.forward
  rw [e]
  cases framed.Framed.enter_forward ⟨s, { f with lon_wrap := w }⟩ c with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok d =>
    simp only [bind, Except.bind]
    cases s.forward d with
    | error e => exact Or.inl ⟨e, rfl, rfl⟩
    | ok b =>
      obtain ⟨k, hk⟩ := z2_wrap_two_turns v w b.x
      refine Or.inr ⟨_, k, rfl, ?_⟩
      unfold framed.Framed.leave_forward
      simp only [hout, hk, pure, Except.pure]

end ProjModel
