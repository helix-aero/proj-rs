import ProjProofs.LemmasC
import ProjModel.Gen.projections.axisswap.s02
import ProjModel.Gen.projections.nsper.s02
import ProjModel.Gen.projections.spheroid.s02
import ProjModel.Gen.projections.interrupted.s02
import ProjModel.Gen.projections.interrupted.s03
import ProjModel.Gen.projections.models.grid.s00
import ProjModel.Gen.projections.models.defmodel_grids.s07

/-! # What the accepted steps say of themselves, and the reads of the correction grids -/

set_option linter.unusedVariables false

namespace ProjModel.S1Steps

open ProjModel Gen LotC

variable {α : Type} [Num α]

/-- An axis swap, whatever its axes and its signs, takes and gives any kind of coordinate, and its distances
are those of the unit sphere. -/
theorem s1_axisswap_kinds (s : projections.axisswap.AxisSwap α) :
    (projections.axisswap.AxisSwap.toStep s).input_kind = .Any ∧ (projections.axisswap.AxisSwap.toStep s).output_kind = .Any ∧
    (projections.axisswap.AxisSwap.toStep s).distance_ellipsoid = (1.0, 0.0) ∧
    projections.axisswap.AxisSwap.input_kind s = .Any ∧ projections.axisswap.AxisSwap.output_kind s = .Any ∧
    projections.axisswap.AxisSwap.distance_ellipsoid s = (1.0, 0.0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The perspective on an ellipsoid, once built: it takes angles, gives a plane, and its distances are those of the
ellipsoid of the frame it was built with. -/
theorem s1_perspective_kinds (frame : engine.Frame α) (h h0 : α) (p : projections.nsper.Perspective α)
    (hp : projections.nsper.Perspective.new frame h h0 = .ok p) :
    projections.nsper.Perspective.input_kind p = .Angular ∧ projections.nsper.Perspective.output_kind p = .Projected ∧
    projections.nsper.Perspective.distance_ellipsoid p = (frame.earth.a, frame.earth.es) ∧
    (projections.nsper.Perspective.toStep p).input_kind = .Angular ∧
    (projections.nsper.Perspective.toStep p).output_kind = .Projected ∧
    (projections.nsper.Perspective.toStep p).distance_ellipsoid = (frame.earth.a, frame.earth.es) := by
  unfold projections.nsper.Perspective.new at hp
  by_cases c : h > 0.0 ∧ Num.isFinite h = true
  · rw [ite_eq_right (not_not_intro c)] at hp
    cases hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_left c] at hp
    cases hp

/-- `+proj=geoc` is accepted whatever its parameters; the step takes angles, gives angles, and its distances are those of
the ellipsoid of its frame. -/
theorem s1_geoc_kinds (params : engine.Params) (frame : engine.Frame α) :
    ∃ step, projections.spheroid.build "geoc" params frame = .ok (some step) ∧
      step = projections.spheroid.Geoc.toStep ⟨frame⟩ ∧
      step.input_kind = projections.spheroid.Geoc.input_kind (α := α) ⟨frame⟩ ∧ step.input_kind = .Angular ∧
      step.output_kind = projections.spheroid.Geoc.output_kind (α := α) ⟨frame⟩ ∧ step.output_kind = .Angular ∧
      step.distance_ellipsoid = projections.spheroid.Geoc.distance_ellipsoid ⟨frame⟩ ∧
      step.distance_ellipsoid = (frame.earth.a, frame.earth.es) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A point whose longitude or latitude is not a number goes through `+proj=geoc`, both ways, without error: its place is
lost, its height and its time are kept as they are, neither shifted nor scaled. -/
theorem s1_nan_plane (s : projections.spheroid.Geoc α) (c : engine.Coord α) (h : Num.isNan c.x = true ∨ Num.isNan c.y = true) :
    projections.spheroid.Geoc.forward s c = .ok (projections.spheroid.nan_plane c) ∧
    projections.spheroid.Geoc.inverse s c = .ok (projections.spheroid.nan_plane c) ∧
    projections.spheroid.nan_plane c = ⟨Num.nan, Num.nan, c.z, c.t⟩ := by
  refine ⟨?_, ?_, rfl⟩
  · unfold projections.spheroid.Geoc.forward
    rw [ite_eq_left h]; rfl
  · unfold projections.spheroid.Geoc.inverse
    rw [ite_eq_left h]; rfl

/-- The two transverse Mercator that an interrupted projection repeats take angles and give a plane; their distances are those
of the semi-major axis and the eccentricity they were made with. -/
theorem s1_tmerc_kinds (e : projections.interrupted.ExactTmerc α) (s : projections.interrupted.SphereTmerc α) :
    (projections.interrupted.ExactTmerc.toStep e).input_kind = projections.interrupted.ExactTmerc.input_kind e ∧
    projections.interrupted.ExactTmerc.input_kind e = .Angular ∧
    (projections.interrupted.ExactTmerc.toStep e).output_kind = projections.interrupted.ExactTmerc.output_kind e ∧
    projections.interrupted.ExactTmerc.output_kind e = .Projected ∧
    (projections.interrupted.ExactTmerc.toStep e).distance_ellipsoid = projections.interrupted.ExactTmerc.distance_ellipsoid e ∧
    projections.interrupted.ExactTmerc.distance_ellipsoid e = (e.a, e.es) ∧
    (projections.interrupted.SphereTmerc.toStep s).input_kind = projections.interrupted.SphereTmerc.input_kind s ∧
    projections.interrupted.SphereTmerc.input_kind s = .Angular ∧
    (projections.interrupted.SphereTmerc.toStep s).output_kind = projections.interrupted.SphereTmerc.output_kind s ∧
    projections.interrupted.SphereTmerc.output_kind s = .Projected ∧
    (projections.interrupted.SphereTmerc.toStep s).distance_ellipsoid = projections.interrupted.SphereTmerc.distance_ellipsoid s ∧
    projections.interrupted.SphereTmerc.distance_ellipsoid s = (s.a, s.es) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On a sphere the step hands the whole coordinate to the operation it holds, and gives back its answer, refusals included:
the step is undone by its inverse wherever the operation is. -/
theorem s1_sphere_tmerc (s : projections.interrupted.SphereTmerc α) (c : engine.Coord α) :
    projections.interrupted.SphereTmerc.forward s c = engine.Operation.forward s.operation c ∧
    projections.interrupted.SphereTmerc.inverse s c = engine.Operation.inverse s.operation c := ⟨rfl, rfl⟩

/-- The description and the unit of a band of a model grid: the text stored at its rank, and the empty text past the last. -/
theorem s1_grid_texts (g : projections.models.grid.Grid α) (n : ℕ) :
    projections.models.grid.Grid.description g n = (if h : n < g.desc.size then g.desc[n] else "") ∧
    projections.models.grid.Grid.unit' g n = (if h : n < g.unit.size then g.unit[n] else "") := by
  constructor
  · unfold projections.models.grid.Grid.description Rs.getO
    by_cases h : n < g.desc.size <;> simp [h]
  · unfold projections.models.grid.Grid.unit' Rs.getO
    by_cases h : n < g.unit.size <;> simp [h]

/-- The grid read by a cell of a shift file is the one of its own file and of its own number (none is the null grid), and a cell
found for a place, when the file holds no cell made in advance, has the number found for this place. -/
theorem s1_shift_grid_node (n : projections.models.defmodel_grids.ShiftGridNode α)
    (f : projections.models.defmodel_grids.ShiftGridFile α) (x y : α) (i : Option ℤ)
    (hi : projections.gridshift.public'.GenericShiftGridSet.grid_id_at f.set x y = some i)
    (hn : f.null = none) (hg : ∀ k, i = some k → Rs.getO f.grids k = some none) :
    projections.models.defmodel_grids.ShiftGridNode.grid n = ⟨n.set.opened, n.id'⟩ ∧
    (projections.models.defmodel_grids.ShiftGridFile.grid_at f x y).map projections.models.defmodel_grids.ShiftGridNode.grid
      = some ⟨f.set.opened, i⟩ := by
  refine ⟨rfl, ?_⟩
  unfold projections.models.defmodel_grids.ShiftGridFile.grid_at
  rw [hi]
  cases i with
  | none => simp only [Option.bind_eq_bind, Option.bind_some, hn]; rfl
  | some k => simp only [Option.bind_eq_bind, Option.bind_some, hg k rfl]; rfl

end ProjModel.S1Steps
