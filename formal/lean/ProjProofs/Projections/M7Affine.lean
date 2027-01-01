import ProjProofs.LemmasA
import ProjProofs.Core.Angle
import ProjModel.Gen.projections.affine.s01

/-! # `affine`, `geogoffset` and `vertoffset`: the parts not read yet -/

namespace ProjModel.Gen.projections.affine

open ProjModel.LotA

/-- The matrix of departure moves the point by the offsets and nothing else. -/
theorem m7_identity_translates (o : Offsets ℝ) (c : engine.Coord ℝ) :
    apply_forward (Coeffs.identity (α := ℝ)) o c = ⟨o.x + c.x, o.y + c.y, o.z + c.z, o.t + c.t⟩ := by
  unfold apply_forward Coeffs.identity
  simp only [engine.Coord.mk.injEq]
  change o.x + 1.0 * c.x + 0.0 * c.y + 0.0 * c.z = _ ∧ o.y + 0.0 * c.x + 1.0 * c.y + 0.0 * c.z = _ ∧
    o.z + 0.0 * c.x + 0.0 * c.y + 1.0 * c.z = _ ∧ o.t + 1.0 * c.t = _
  rw [lit0, lit1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The matrix of departure is its own inverse. -/
theorem m7_identity_inverse : inverse_coeffs (Coeffs.identity (α := ℝ)) = some (Coeffs.identity (α := ℝ)) := by
  unfold inverse_coeffs Coeffs.identity
  simp only [Id.run, num_isFinite, not_true_eq_false, or_false, num_eq]
  norm_num [pure, OfScientific.ofScientific]

/-- Without an inverse matrix the way back is refused, whatever the point; with one it always answers. -/
theorem m7_inverse_raw_refused {α : Type} [Num α] (s : Affine α) (c : engine.Coord α) :
    Affine.inverse_raw s c = .error .NoInverse ↔ s.reverse = none := by
  unfold Affine.inverse_raw
  cases h : s.reverse <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- An affine step reads and gives the same kind: radians, or anything. -/
theorem m7_kinds {α : Type} [Num α] (s : Affine α) :
    Affine.input_kind s = Affine.output_kind s ∧
    (Affine.input_kind s = .Angular ↔ s.angular = true) := by
  unfold Affine.input_kind Affine.output_kind
  cases s.angular <;> simp

/-- The slopes do nothing at the origin: the offset there is `dh`. -/
theorem m7_offset_origin (s : VertOffset ℝ) : VertOffset.offset s s.frame.phi0 0 = s.zoff := by
  have z : angle.adjlon (0 : ℝ) = 0 := angle.adjlon_of_lt 0 (by rw [abs_zero]; exact Real.pi_pos)
  unfold VertOffset.offset
  simp only [z, ite_self]
  change s.zoff + s.slope_lat * s.rho0 * (s.frame.phi0 - s.frame.phi0) + s.slope_lon * s.nu0 * 0 * _ = _
  ring

/-- Without a slope the offset is `dh` everywhere. -/
theorem m7_offset_flat (s : VertOffset ℝ) (h1 : s.slope_lat = 0) (h2 : s.slope_lon = 0) (phi lam : ℝ) :
    VertOffset.offset s phi lam = s.zoff := by
  unfold VertOffset.offset
  simp only []
  generalize (if s.frame.lon_wrap.isSome = true then angle.adjlon lam else lam) = l
  change s.zoff + s.slope_lat * s.rho0 * (phi - s.frame.phi0) + s.slope_lon * s.nu0 * l * Real.cos phi = _
  rw [h1, h2]; ring

/-- On the parallel of the origin, two longitudes at the same distance from it have a mean offset of `dh`. With `+lon_wrap`, when they are in
the turn of the origin or name a place more than `1e-12` rad away from the opposite meridian. -/
theorem m7_offset_odd (s : VertOffset ℝ) (lam : ℝ)
    (h : s.frame.lon_wrap = none ∨ |lam| < Real.pi + 1.0e-12 ∨ |angle.adjlon lam| < Real.pi - 1.0e-12) :
    VertOffset.offset s s.frame.phi0 lam + VertOffset.offset s s.frame.phi0 (-lam) = 2 * s.zoff := by
  obtain ⟨l, e1, e2⟩ : ∃ l, (if s.frame.lon_wrap.isSome = true then angle.adjlon lam else lam) = l ∧
      (if s.frame.lon_wrap.isSome = true then angle.adjlon (-lam) else -lam) = -l := by
    rcases h with h | h | h
    · exact ⟨lam, by simp [h], by simp [h]⟩
    · refine ⟨lam, ?_, ?_⟩
      · have e : angle.adjlon lam = lam := by rw [angle.adjlon_eq]; exact if_pos h
        rw [e, ite_self]
      · have e : angle.adjlon (-lam) = -lam := by rw [angle.adjlon_eq]; exact if_pos (by rwa [abs_neg])
        rw [e, ite_self]
    · by_cases w : s.frame.lon_wrap.isSome = true
      · refine ⟨angle.adjlon lam, by rw [if_pos w], ?_⟩
        obtain ⟨k, hk⟩ := angle.adjlon_congr lam
        rw [if_pos w, ← angle.adjlon_add_turns (-angle.adjlon lam) (-k) (by rwa [abs_neg])]
        congr 1
        rw [hk]; push_cast; ring
      · exact ⟨lam, by rw [if_neg w], by rw [if_neg w]⟩
  unfold VertOffset.offset
  simp only [e1, e2]
  change s.zoff + s.slope_lat * s.rho0 * (s.frame.phi0 - s.frame.phi0) + s.slope_lon * s.nu0 * l * Real.cos _ +
    (s.zoff + s.slope_lat * s.rho0 * (s.frame.phi0 - s.frame.phi0) + s.slope_lon * s.nu0 * (-l) * Real.cos _) = _
  ring

/-- `diagonal`: an absent coefficient keeps its default, a present one is read. -/
theorem m7_diagonal {α : Type} [Num α] (p : engine.Params) (k : String) (d : α) :
    (engine.Params.flag (α := α) p k = false → diagonal p k d = .ok d) ∧
    (engine.Params.flag (α := α) p k = true → diagonal p k d = term p k) := by
  unfold diagonal
  constructor <;> intro h <;> simp [h]

/-- A term that is not written is zero. -/
theorem m7_term_absent {α : Type} [Num α] (p : engine.Params) (k : String)
    (h : engine.Params.text (α := α) p k = none) : term (α := α) p k = .ok (0.0 : α) := by
  unfold term engine.Params.number
  rw [h]; rfl

/-- The keys go to the three names of the file only. -/
theorem m7_extra_keys_iff {α : Type} [Num α] (n : String) :
    (extra_keys (α := α) n).isSome ↔ n ∈ ["affine", "geogoffset", "vertoffset"] := by
  unfold extra_keys
  split <;> simp_all

end ProjModel.Gen.projections.affine
