import ProjProofs.Core.Infinite
import ProjProofs.Projections.Inflate
import ProjProofs.Projections.PaSphere
import ProjProofs.Core.Ellipsoid
import ProjModel.Gen.projections.affine.s02
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s00
import ProjModel.Gen.engine.nkg.s03
import ProjModel.Gen.engine.plan.s00

/-! # Small steps: what each of them tells of itself, and `wink2` -/

set_option linter.unusedSectionVars false

namespace ProjModel.S2Steps

open ProjModel Gen.engine Gen.projections Real

section Any

variable {α : Type} [Num α]

/-- The ellipsoid a step gives for distances is the one it was made with: that of the frame for `affine` and `vertoffset`, the two
numbers kept for a chain of the NKG. -/
theorem s2_distance_ellipsoid (a : affine.Affine α) (v : affine.VertOffset α) (links : Array (nkg.Baked α)) (r es : α) :
    a.toStep.distance_ellipsoid = (a.frame.earth.a, a.frame.earth.es) ∧ a.distance_ellipsoid = (a.frame.earth.a, a.frame.earth.es) ∧
      v.toStep.distance_ellipsoid = (v.frame.earth.a, v.frame.earth.es) ∧ v.distance_ellipsoid = (v.frame.earth.a, v.frame.earth.es) ∧
      (nkg.Chain.mk links r es).toStep.distance_ellipsoid = (r, es) ∧ (nkg.Chain.mk links r es).distance_ellipsoid = (r, es) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `vertoffset` takes angles and gives angles, in both directions; the step made from it says so, and not that they are degrees. -/
theorem s2_vertoffset_kinds (v : affine.VertOffset α) :
    v.input_kind = IoKind.Angular ∧ v.output_kind = IoKind.Angular ∧ v.toStep.input_kind = v.input_kind ∧ v.toStep.output_kind = v.output_kind ∧
      v.toStep.angular_input_forward = true ∧ v.toStep.angular_output_forward = true ∧ v.toStep.degree_input_forward = false ∧
      v.toStep.degree_output_forward = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A failure without a reason, met in a directory of a TIFF, is an invalid file, not a file that cannot be read by parts. -/
theorem s2_ifd_fail : gridshift.geotiff.ifd.IfdFail.from_Unit (α := α) () = .Invalid ∧
    gridshift.geotiff.ifd.IfdFail.from_Unit (α := α) () ≠ .NotLazy := ⟨rfl, fun h => by cases h⟩

/-- An operation on the stack keeps the axes and the direction it is given, so two different ones stay different. -/
theorem s2_stack_op (axes axes' : Array Bool) (push push' : Bool) :
    (plan.StackOp.new (α := α) axes push).axes = axes ∧ (plan.StackOp.new (α := α) axes push).push = push ∧
      (plan.StackOp.new (α := α) axes push = plan.StackOp.new (α := α) axes' push' ↔ axes = axes' ∧ push = push') :=
  ⟨rfl, rfl, by simp [plan.StackOp.new]⟩

private theorem s2bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {v : γ} (h : (x >>= k) = .ok v) : ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Every point given by a step of `sphere2`: the formulae of the projection at the point prepared by the frame, times the radius,
moved by the false origin, in the unit of the frame; the height is moved in its own unit and the time is kept. A point that is not a
number gives no error. -/
theorem s2_sphere2_step (frame : Frame α) (kernel : Kernel α) (p q : Coord α) (h : (sphere2.step frame kernel).forward p = .ok q) :
    (sphere2.step frame kernel).distance_ellipsoid = (frame.earth.a, frame.earth.es) ∧
    ((Num.isNan p.x = true ∨ Num.isNan p.y = true) ∧ q = ⟨Num.nan, Num.nan, p.z, p.t⟩ ∨
      (¬ (Num.isNan p.x = true ∨ Num.isNan p.y = true) ∧ refuse_infinite p = .ok () ∧ ∃ lam phi x y, prepare_forward frame p.x p.y = .ok (lam, phi) ∧
        kernel.forward lam phi = .ok (x, y) ∧
        q = ⟨frame.fr_meter * (frame.earth.a * x + frame.x0), frame.fr_meter * (frame.earth.a * y + frame.y0),
          frame.vfr_meter * (p.z + frame.z0), p.t⟩)) := by
  refine ⟨rfl, ?_⟩
  have h : Classic.forward (Classic.new frame kernel) p = .ok q := h
  unfold Classic.forward at h
  split at h
  · rename_i c; cases h; exact .inl ⟨c, rfl⟩
  · rename_i c
    obtain ⟨⟨⟩, h0, h⟩ := s2bind h
    obtain ⟨⟨lam, phi⟩, h1, h⟩ := s2bind h
    obtain ⟨⟨x, y⟩, h2, h⟩ := s2bind h
    cases h
    exact .inr ⟨c, h0, lam, phi, x, y, h1, h2, rfl⟩

end Any

/-- A reader of bits that has just been made: nothing is read yet, all the bits of the bytes are there, and the first eight are the
first byte. -/
theorem s2_bits_new (data : Array ℤ) (h : ∀ b ∈ data, 0 ≤ b ∧ b < 256) :
    (models.inflate.Bits.new (α := ℝ) data).left = models.inflate.ahead data.toList ∧
      (models.inflate.Bits.new (α := ℝ) data).count = 8 * data.size ∧
      ∀ hs : 0 < data.size, (models.inflate.Bits.pull (α := ℝ) (models.inflate.Bits.new (α := ℝ) data) 8).1 = some data[0] := by
  have l : (models.inflate.Bits.new (α := ℝ) data).left = models.inflate.ahead data.toList := by
    simp [models.inflate.Bits.left, models.inflate.Bits.new]
  have c : (models.inflate.Bits.new (α := ℝ) data).count = 8 * data.size := by
    simp [models.inflate.Bits.count, models.inflate.Bits.new]
  refine ⟨l, c, fun hs => ?_⟩
  have k := models.inflate.Bits.pull_spec _ 8 (models.inflate.Bits.new_ok data h) (by norm_num) (by norm_num)
  rw [ite_eq_left (by rw [c]; omega)] at k
  rw [k.1, l]
  obtain ⟨a⟩ := data
  cases a with
  | nil => simp at hs
  | cons b t =>
    have := h b (by simp)
    simp only [models.inflate.ahead, List.foldr_cons, List.getElem_toArray, List.getElem_cons_zero, Option.some.injEq]
    generalize List.foldr _ _ _ = r
    norm_num
    omega

/-- The number of an identifier read as a real number is itself: distinct integers stay distinct and in their order. -/
theorem s2_i64_to_f64 (m n : ℤ) : nkg.i64_to_f64 (α := ℝ) n = n ∧ (nkg.i64_to_f64 (α := ℝ) m < nkg.i64_to_f64 (α := ℝ) n ↔ m < n) := by
  have e : ∀ k : ℤ, nkg.i64_to_f64 (α := ℝ) k = k := fun k => rfl
  exact ⟨e n, by rw [e, e]; exact Int.cast_lt⟩

/-- The frame given to a Helmert step of the NKG: the ellipsoid is GRS 1980, made from its two numbers and valid, and nothing else acts:
no origin, no false origin, every factor is 1, no wrapping, no geocentric latitude. -/
theorem s2_unused_frame :
    let f := nkg.unused_frame (α := ℝ)
    f.earth.Valid ∧ f.earth.a = 6378137 ∧ f.earth.f = 1 / 298.257222101 ∧ f.factor_es = f.earth.es ∧ f.factor_one_es = 1 - f.earth.es ∧
      (f.lam0 = 0 ∧ f.phi0 = 0 ∧ f.x0 = 0 ∧ f.y0 = 0 ∧ f.z0 = 0 ∧ f.from_greenwich = 0) ∧
      (f.k0 = 1 ∧ f.to_meter = 1 ∧ f.fr_meter = 1 ∧ f.vto_meter = 1 ∧ f.vfr_meter = 1) ∧
      f.over = false ∧ f.geoc = false ∧ f.lon_wrap = none ∧ f.prepare = Prepare.Run := by
  intro f
  obtain ⟨o, h⟩ := (Gen.ellipsoid.Ellipsoid.try_new_spec 6378137.0 298.257222101).2.mpr ⟨by norm_num, by norm_num⟩
  have e : f.earth = o := by
    show Gen.ellipsoid.Ellipsoid.grs80 (α := ℝ) = o
    unfold Gen.ellipsoid.Ellipsoid.grs80; rw [h]; rfl
  obtain ⟨v, a, i⟩ := (Gen.ellipsoid.Ellipsoid.try_new_spec _ _).1 o h
  have z : ((0.0 : ℝ)) = 0 := by norm_num
  have u : ((1.0 : ℝ)) = 1 := by norm_num
  refine ⟨e ▸ v, by rw [e, a]; norm_num, by rw [e, i], rfl, ?_, ⟨z, z, z, z, z, z⟩, ⟨u, u, u, u, u⟩, rfl, rfl, rfl, rfl⟩
  show (1.0 : ℝ) - f.earth.es = _
  rw [u]

/-- `wink2` refuses no point; its parallels are straight, evenly divided by the meridians, symmetrical about the central one, and a point at
latitude `phi` is at most at `(π / 2 + |phi|) / 2` from the equator and at `|lam| (1 + |cosphi1|) / 2` from the central meridian. -/
theorem s2_wink2_forward (w : sphere2.Wink2 ℝ) (phi : ℝ) :
    ∃ k y, (∀ lam, w.forward lam phi = .ok (lam * k, y)) ∧ |k| ≤ (1 + |w.cosphi1|) / 2 ∧ |y| ≤ (π / 2 + |phi|) / 2 := by
  obtain ⟨t, -, h⟩ := sphere2.wink2_xy_pa phi
  refine ⟨(cos t + w.cosphi1) / 2, (π / 2 * sin t + phi) / 2, fun lam => ?_, ?_, ?_⟩
  · exact congrArg Except.ok (h _ _)
  · rw [abs_div, abs_two]
    have := abs_add_le (cos t) w.cosphi1
    have := abs_cos_le_one t
    gcongr; linarith
  · rw [abs_div, abs_two]
    have a := abs_add_le (π / 2 * sin t) phi
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)] at a
    have b := abs_sin_le_one t
    have := pi_pos
    gcongr; nlinarith

end ProjModel.S2Steps
