import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.projections.models.deformation_generic.s08
import ProjModel.Gen.projections.models.deformation_generic.s12
import ProjModel.Gen.projections.models.deformation.s13
import ProjModel.Gen.projections.models.tinshift.s10
import ProjModel.Gen.projections.misc.s02
import ProjModel.Gen.projections.more.s02

/-! Steps made from a model file: the kinds they take, the empty and null cases, the bands of a velocity grid. -/

namespace ProjModel.Gen.projections
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- `deformation` works on geocentric coordinates and `tinshift` on whatever its file says, the same on both
sides; their distances are measured on the ellipsoid given. -/
theorem m7_model_step_kinds (d : models.deformation.Deformation α) (t : models.tinshift.TinShift α) :
    d.input_kind = Gen.engine.IoKind.Cartesian ∧ d.output_kind = Gen.engine.IoKind.Cartesian ∧
    t.input_kind = Gen.engine.IoKind.Any ∧ t.output_kind = Gen.engine.IoKind.Any := ⟨rfl, rfl, rfl, rfl⟩

/-- An empty list of grids is refused as a missing argument, for the two kinds of grid of `deformation`. -/
theorem m7_no_grids :
    models.deformation.load_list (α := α) "" = .error (Gen.engine.CreateError.MissingArgument "grids") ∧
    models.deformation_generic.load (α := α) "" = .error (Gen.engine.CreateError.MissingArgument "grids") :=
  ⟨rfl, rfl⟩

/-- Outside every velocity grid the point is refused, and where the null grid answers first the velocity is
zero. -/
theorem m7_velocity_edges (sets : Array (gridshift.public'.GenericShiftGridSet α)) (lam phi : α) :
    (sets.findSome? (fun s => s.grid_at lam phi) = none →
      models.deformation_generic.sample sets lam phi = .error Gen.engine.TransformError.OutsideGrid) ∧
    ∀ g, sets.findSome? (fun s => s.grid_at lam phi) = some g → g.is_null_grid = true →
      models.deformation_generic.sample sets lam phi = .ok (0.0, 0.0, 0.0) := by
  unfold models.deformation_generic.sample
  constructor
  · intro h; rw [h]; rfl
  · intro g h n; rw [h]; simp [Rs.okOr, n]

/-- A velocity grid with no band is read as east, north, up in the first three bands, unless it says its unit is
something else than millimetres per year, and then it is refused. -/
theorem m7_velocity_bands (g : gridshift.public'.Grid α) (h : g.samples_per_pixel = 0) :
    models.deformation_generic.velocity_bands g =
      if g.unit 0 = "" ∨ g.unit 0 = "millimetres per year" then .ok (0, 1, 2)
      else .error Gen.engine.TransformError.OutsideDomain := by
  have r : Rs.rangeI 0 0 = #[] := by simp [Rs.rangeI]
  unfold models.deformation_generic.velocity_bands
  simp only [h, r]
  by_cases e : g.unit 0 = "" <;> by_cases m : g.unit 0 = "millimetres per year" <;> simp [e, m]

/-- The projections built here are exactly those that have a line in the table of keys: a name one of them does
not know is unknown to both, and building never fails for another reason. -/
theorem m7_misc_build (name : String) (p : Gen.engine.Params) (f : Gen.engine.Frame α) :
    (∃ r, misc.build name p f = .ok r ∧ r.isSome = (misc.extra_keys (α := α) name).isSome) := by
  unfold misc.build misc.extra_keys
  split <;> exact ⟨_, rfl, by simp_all⟩

/-- `urm5` is refused without `+n`, whatever else is given. -/
theorem m7_urm5_needs_n (p : Gen.engine.Params) (f : Gen.engine.Frame α) (h : p.flag (α := α) "n" = false) :
    more.build "urm5" p f = .error (Gen.engine.CreateError.missing (α := α) "Missing parameter n.") := by
  unfold more.build; simp [h]

/-- A name with no line in the table of keys of `more.rs` is not built there, and that is no error. -/
theorem m7_more_unknown (name : String) (p : Gen.engine.Params) (f : Gen.engine.Frame α)
    (h : more.extra_keys (α := α) name = none) : more.build name p f = .ok none := by
  unfold more.extra_keys at h
  unfold more.build
  split at h <;> simp_all

end ProjModel.Gen.projections
