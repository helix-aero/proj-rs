import ProjProofs.Iso.PipeHelmert
import ProjModel.Gen.projections.affine.s02

/-! # `iso19111::transform_export`: the `affine` steps of the similarity, parametric and 3D methods -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportAffine
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjModel.Gen.projections.affine ProjProofs.PipeHelmert LotC

/-- A parameter of a method in its own unit, zero when absent. -/
noncomputable def rawOf (m : String) (ps : Array (Parameter ℝ)) (code : ℤ) : ℝ :=
  ((measure_of_method (α := ℝ) m ps code).map (Measure.value' (α := ℝ))).getD 0

noncomputable def siOf (m : String) (ps : Array (Parameter ℝ)) (code : ℤ) : ℝ :=
  ((measure_of_method (α := ℝ) m ps code).map (Measure.si_value (α := ℝ))).getD 0

/-- The plane `affine` step: offsets and the four coefficients, third axis and time untouched. -/
noncomputable def planeCoeffs (s11 s12 s21 s22 : ℝ) : Coeffs ℝ := ⟨s11, s12, 0, s21, s22, 0, 0, 0, 1, 1⟩

theorem similarity_written (m : String) (ps : Array (Parameter ℝ)) (f : PipelineFormatter) :
    similarity_steps (α := ℝ) m ps f =
      built f "affine" [("xoff", proj_number (α := ℝ) (rawOf m ps 8621)),
        ("s11", proj_number (α := ℝ) (rawOf m ps 1061 * Real.cos (siOf m ps 8614))),
        ("s12", proj_number (α := ℝ) (rawOf m ps 1061 * Real.sin (siOf m ps 8614))),
        ("yoff", proj_number (α := ℝ) (rawOf m ps 8622)),
        ("s21", proj_number (α := ℝ) (-rawOf m ps 1061 * Real.sin (siOf m ps 8614))),
        ("s22", proj_number (α := ℝ) (rawOf m ps 1061 * Real.cos (siOf m ps 8614)))] := by
  have z : (0.0 : ℝ) = 0 := zero_lit
  unfold similarity_steps rawOf siOf
  simp only [Id.run, id_pure, id_bind, add_step_built, number_built, List.nil_append, List.cons_append, z]
  rfl

/-- What the six numbers of the step do once `affine` runs them (EPSG 9621): a rotation by the angle of parameter 8614
(radians) and a scaling by `k` (parameter 1061) about the source origin, then the offsets 8621, 8622. Distances are
multiplied by `|k|`, heights and times are untouched. -/
theorem similarity_geometry (X0 Y0 k θ : ℝ) (self : Affine ℝ) (hc : self.forward = planeCoeffs (k * Real.cos θ)
      (k * Real.sin θ) (-k * Real.sin θ) (k * Real.cos θ)) (ho : self.off = ⟨X0, Y0, 0, 0⟩)
    (p q : Gen.engine.Coord ℝ) :
    ((self.forward_raw p).x = X0 + k * (p.x * Real.cos θ + p.y * Real.sin θ) ∧
      (self.forward_raw p).y = Y0 + k * (-p.x * Real.sin θ + p.y * Real.cos θ) ∧
      (self.forward_raw p).z = p.z ∧ (self.forward_raw p).t = p.t) ∧
    ((self.forward_raw p).x - (self.forward_raw q).x) ^ 2 + ((self.forward_raw p).y - (self.forward_raw q).y) ^ 2 =
      k ^ 2 * ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) := by
  have e : ∀ c : Gen.engine.Coord ℝ,
      (self.forward_raw c).x = X0 + k * (c.x * Real.cos θ + c.y * Real.sin θ) ∧
      (self.forward_raw c).y = Y0 + k * (-c.x * Real.sin θ + c.y * Real.cos θ) ∧
      (self.forward_raw c).z = c.z ∧ (self.forward_raw c).t = c.t := by
    intro c
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Affine.forward_raw, apply_forward, hc, ho, planeCoeffs, num_add, num_mul]; ring
  refine ⟨e p, ?_⟩
  rw [(e p).1, (e p).2.1, (e q).1, (e q).2.1]
  linear_combination (k ^ 2 * ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2)) * Real.sin_sq_add_cos_sq θ

/-- The parametric transformation (EPSG 9624): `A0 A1 A2` go to `xoff s11 s12`, `B0 B1 B2` to `yoff s21 s22`
(codes 8623-8625, 8639-8641), each in its own unit. It cannot fail. -/
theorem affine_written (op : Transformation ℝ) (f : PipelineFormatter) :
    affine (α := ℝ) op f = .ok (built f "affine"
      [("xoff", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8623)),
       ("s11", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8624)),
       ("s12", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8625)),
       ("yoff", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8639)),
       ("s21", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8640)),
       ("s22", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8641))]) := by
  have z : (0.0 : ℝ) = 0 := zero_lit
  unfold affine affine_steps rawOf
  simp only [Id.run, id_pure, id_bind, add_step_built, number_built, List.nil_append, List.cons_append, z]
  rfl

/-- A parameter found by name, in its own unit, zero when absent. -/
noncomputable def named (op : Transformation ℝ) (n : String) : ℝ :=
  ((measure_named (α := ℝ) op.parameters n).map (Measure.value' (α := ℝ))).getD 0

/-- The 3D parametric transformation: the twelve coefficients by rank; `A3 B3 C0 C1 C2 C3` are found by name. -/
theorem affine_3d_written (op : Transformation ℝ) (f : PipelineFormatter) :
    affine_3d (α := ℝ) op f = .ok (built f "affine"
      [("xoff", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8623)),
       ("s11", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8624)),
       ("s12", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8625)),
       ("s13", proj_number (α := ℝ) (named op "A3")),
       ("yoff", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8639)),
       ("s21", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8640)),
       ("s22", proj_number (α := ℝ) (rawOf op.method.name op.parameters 8641)),
       ("s23", proj_number (α := ℝ) (named op "B3")),
       ("zoff", proj_number (α := ℝ) (named op "C0")),
       ("s31", proj_number (α := ℝ) (named op "C1")),
       ("s32", proj_number (α := ℝ) (named op "C2")),
       ("s33", proj_number (α := ℝ) (named op "C3"))]) := by
  have z : (0.0 : ℝ) = 0 := zero_lit
  unfold affine_3d affine_3d_steps named rawOf
  simp only [Id.run, id_pure, id_bind, add_step_built, number_built, List.nil_append, List.cons_append, z]
  rfl

/-! ## The offsets a `geogoffset` step applies -/

/-- The exporter writes `v = x / ARC_SECOND` arc-seconds for an angle of `x` radians; `geogoffset` turns `v` back with
its own decimal constant, so the applied angle is `x` within `1e-16` relative. -/
theorem arc_second_round_trip (x : ℝ) :
    |x / ARC_SECOND * Gen.projections.affine.ARCSEC_TO_RAD - x| ≤ |x| / 10 ^ 16 := by
  have h1 : (180.0 : ℝ) = 180 := by norm_num
  have h2 : (3600.0 : ℝ) = 3600 := by norm_num
  have hp : (Num.pi : ℝ) = Real.pi := rfl
  have c : (0.017453292519943296 : ℝ) = 17453292519943296 / 10 ^ 18 := by norm_num
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  have key : |(0.017453292519943296 : ℝ) * 180 / Real.pi - 1| ≤ 1 / 10 ^ 16 := by
    rw [c, abs_le]
    have p := Real.pi_pos
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ p]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ p]; nlinarith
  have e : x / ARC_SECOND * Gen.projections.affine.ARCSEC_TO_RAD - x =
      x * ((0.017453292519943296 : ℝ) * 180 / Real.pi - 1) := by
    unfold ARC_SECOND Gen.projections.affine.ARCSEC_TO_RAD
    simp only [num_div, hp, h1, h2]
    field_simp
  rw [e, abs_mul, div_eq_mul_one_div |x|]
  exact mul_le_mul_of_nonneg_left key (abs_nonneg x)

end ProjProofs.ExportAffine
