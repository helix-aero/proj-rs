import ProjProofs.Core.DatumOps

/-! # `datum_ops`: what `+proj=helmert` and `+proj=molobadekas` build, and what they refuse -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.datum_ops

open LotC

/-- `convention` is accepted exactly when it is one of the two names, and `helmert` refuses
`coordinate_frame` together with `+towgs84`. -/
theorem convention_of_ok (p : Params) (tw : Bool) (c : Convention) :
    convention_of (α := ℝ) p tw = .ok c ↔
      (Params.text (α := ℝ) p "convention" = some "position_vector" ∧ c = .PositionVector) ∨
      (Params.text (α := ℝ) p "convention" = some "coordinate_frame" ∧ c = .CoordinateFrame ∧
        ¬ (tw = true ∧ Params.flag (α := ℝ) p "towgs84" = true)) := by
  unfold convention_of
  cases h : Params.text (α := ℝ) p "convention" with
  | none => simp only [h]; split_ifs <;> simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | some s =>
    by_cases h1 : s = "position_vector"
    · subst h1; cases c <;> simp [pure, Except.pure, bind, Except.bind]
    by_cases h2 : s = "coordinate_frame"
    · subst h2
      cases c <;> cases tw <;> cases hf : Params.flag (α := ℝ) p "towgs84" <;>
        simp [hf, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    simp [h1, h2, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A parameter that is absent reads as zero. -/
theorem optional_number_absent (p : Params) (key : String) (h : Params.flag (α := ℝ) p key = false) :
    optional_number (α := ℝ) p key = .ok 0 := by
  unfold optional_number
  simp [h, pure, Except.pure]
  norm_num

/-- A required parameter is refused exactly when it is absent or when its value is refused. -/
theorem required_number_ok (p : Params) (key : String) (v : ℝ) :
    required_number (α := ℝ) p key = .ok v ↔
      Params.flag (α := ℝ) p key = true ∧ optional_number (α := ℝ) p key = .ok v := by
  unfold required_number
  cases h : Params.flag (α := ℝ) p key <;> simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- An empty `+towgs84` is the seven zeros. -/
theorem towgs84_values_empty : towgs84_values (α := ℝ) "" = .ok #[0, 0, 0, 0, 0, 0, 0] := by
  unfold towgs84_values
  simp [show "".isEmpty = true from rfl, pure, Except.pure, zero_lit, Array.replicate]

/-- `+proj=molobadekas`: the reference point is folded into the translation, the rotation is read in
arc-seconds, and nothing has a rate, so the step never depends on the time of the point. -/
theorem molobadekas_built (p : Params) (frame : Frame ℝ) (step : Step ℝ)
    (h : molobadekas p frame = .ok step) :
    ∃ x y z rx ry rz px py pz s : ℝ, ∃ angles c,
      optional_number (α := ℝ) p "x" = .ok x ∧ optional_number (α := ℝ) p "y" = .ok y ∧
      optional_number (α := ℝ) p "z" = .ok z ∧ optional_number (α := ℝ) p "rx" = .ok rx ∧
      optional_number (α := ℝ) p "ry" = .ok ry ∧ optional_number (α := ℝ) p "rz" = .ok rz ∧
      optional_number (α := ℝ) p "px" = .ok px ∧ optional_number (α := ℝ) p "py" = .ok py ∧
      optional_number (α := ℝ) p "pz" = .ok pz ∧ optional_number (α := ℝ) p "s" = .ok s ∧
      convention_of (α := ℝ) p false = .ok c ∧ -1000000 < s ∧
      step = EpochShift.toStep (EpochShift.new frame #[x + px, y + py, z + pz] #[0, 0, 0] 0
        (.Spatial angles c s 0 (rx * ARCSEC_TO_RAD) (ry * ARCSEC_TO_RAD) (rz * ARCSEC_TO_RAD) 0 0 0 px py pz)) := by
  unfold molobadekas at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have big : -1000000 < s := by
    by_contra n
    have n : s ≤ -1.0e6 := by norm_num at n ⊢; linarith
    simp only [num_isFinite, not_true_eq_false, false_or, num_le, n, ite_true] at h
    cases h
  have fine : ¬ s ≤ -1.0e6 := by norm_num; linarith
  simp only [num_isFinite, not_true_eq_false, false_or, num_le, fine, ite_false] at h
  obtain ⟨px, hpx, h⟩ := bind_eq_ok h
  obtain ⟨py, hpy, h⟩ := bind_eq_ok h
  obtain ⟨pz, hpz, h⟩ := bind_eq_ok h
  obtain ⟨sw, -, h⟩ := bind_eq_ok h
  rw [show (Array.replicate (Int.toNat (3 : Int)) (0.0 : ℝ)) = #[0, 0, 0] by rw [zero_lit]; rfl] at h
  have h' : ∃ angles : AngleLaw, (do
      let x ← optional_number (α := ℝ) p "x"
      let y ← optional_number (α := ℝ) p "y"
      let z ← optional_number (α := ℝ) p "z"
      let rx ← optional_number (α := ℝ) p "rx"
      let ry ← optional_number (α := ℝ) p "ry"
      let rz ← optional_number (α := ℝ) p "rz"
      pure (EpochShift.toStep (EpochShift.new frame #[x + px, y + py, z + pz] #[0, 0, 0] 0
        (.Spatial angles c s 0 (rx * ARCSEC_TO_RAD) (ry * ARCSEC_TO_RAD) (rz * ARCSEC_TO_RAD) 0 0 0 px py pz)))) = .ok step := by
    rcases sw with _ | sw
    · exact ⟨.Linear, by simpa only [zero_lit] using h⟩
    · cases sw
      · exact ⟨.Linear, by simpa only [zero_lit] using h⟩
      · exact ⟨.Exact, by simpa only [zero_lit] using h⟩
  obtain ⟨angles, h⟩ := h'
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rx, hrx, h⟩ := bind_eq_ok h
  obtain ⟨ry, hry, h⟩ := bind_eq_ok h
  obtain ⟨rz, hrz, h⟩ := bind_eq_ok h
  cases h
  exact ⟨x, y, z, rx, ry, rz, px, py, pz, s, angles, c, hx, hy, hz, hrx, hry, hrz, hpx, hpy, hpz, hs, hc, big, rfl⟩

/-- A shift without rates whose scale is not `-1000000` ppm is undone by its inverse at every epoch:
this is the step `molobadekas +exact` builds. -/
theorem static_round_trip (frame : Frame ℝ) (x y z rx ry rz px py pz s : ℝ) (c : Convention)
    (coord q : Gen.engine.Coord ℝ) (hu : frame.to_meter * frame.fr_meter = 1) (hs : s ≠ -1000000)
    (step : Step ℝ) (hstep : step = EpochShift.toStep (EpochShift.new frame #[x, y, z] #[0, 0, 0] 0
      (.Spatial .Exact c s 0 rx ry rz 0 0 0 px py pz)))
    (hq : step.forward coord = .ok q) : step.inverse q = .ok coord := by
  subst hstep
  change EpochShift.forward _ coord = .ok q at hq
  change EpochShift.inverse _ q = .ok coord
  obtain ⟨a, b, d, t⟩ := coord
  have u (v : ℝ) : frame.to_meter * (frame.fr_meter * v) = v := by rw [← mul_assoc, hu, one_mul]
  simp only [EpochShift.forward, Except.ok.injEq] at hq
  subst hq
  simp only [EpochShift.inverse, Except.ok.injEq, EpochShift.new, id_run, idx0, idx1, idx2,
    EpochShift.apply, EpochShift.observed_dt, num_isFinite, num_add, num_sub, num_mul, if_true,
    zero_mul, add_zero, u, num_ofScientific, one_lit, one_mul]
  simp only [show (1.0 : ℝ) = 1 by norm_num, one_mul, id_pure, sub_zero, zero_mul, add_zero]
  simp only [u]
  rw [spatial_round_trip_exact (⟨x, y, z, s, rx, ry, rz, px, py, pz, .Exact, c⟩ : SpatialNow ℝ) a b d rfl hs]

end ProjModel.Gen.engine.datum_ops
