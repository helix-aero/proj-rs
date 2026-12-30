import ProjProofs.LemmasC
import ProjModel.Gen.projections.conversions.s01
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.ntv1.s00
import ProjModel.Gen.projections.gridshift.ntv2.s00
import ProjModel.Gen.projections.gridshift.geotiff.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s00
import ProjModel.Gen.projections.polyhedral.s00
import ProjModel.Gen.crs.s15

/-! # What a step says of its two sides, and the small parts of the grids, the polyhedra and the old datum shifts -/

namespace ProjModel.S3Steps

open Gen.projections Gen.projections.conversions Gen.engine

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-! ## `noop`, `push`, `pop`, `set`, `unitconvert` -/

/-- `noop`, `push`, `pop` and `set` read and give any coordinate, and measure distances on a sphere of radius 1. -/
theorem s3_kinds_any (n : Noop) (p : PushPop) (s : conversions.Set α) :
    n.input_kind (α := α) = .Any ∧ n.output_kind (α := α) = .Any ∧ n.distance_ellipsoid = ((1.0 : α), (0.0 : α)) ∧
      p.input_kind (α := α) = .Any ∧ p.output_kind (α := α) = .Any ∧ p.distance_ellipsoid = ((1.0 : α), (0.0 : α)) ∧
      s.input_kind = .Any ∧ s.output_kind = .Any ∧ s.distance_ellipsoid = ((1.0 : α), (0.0 : α)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def s3_side (params : Params) (key : String) : IoKind :=
  if params.flag (α := α) key = true ∧ params.text (α := α) key = some "deg" then .Degrees
  else if params.flag (α := α) key = true ∧ params.text (α := α) key = some "rad" then .Angular
  else .Any

theorem s3_named (x : NamedUnit α) (h : x ∈ named_units (α := α)) :
    Horizontal.kind (α := α) x.horizontal = if x.id' = "deg" then .Degrees else if x.id' = "rad" then .Angular else .Any := by
  revert x
  simp [named_units, Horizontal.kind]

theorem s3_known (text : String) (h : (named_units (α := α)).find? (fun u => decide (u.id' = text)) = none) : text ≠ "deg" ∧ text ≠ "rad" := by
  rw [Array.find?_eq_none] at h
  have h1 : (⟨"deg", DEG_TO_RAD (α := α), false, .Degrees⟩ : NamedUnit α) ∈ named_units (α := α) := by simp [named_units]
  have h2 : (⟨"rad", (1.0 : α), false, .Radians⟩ : NamedUnit α) ∈ named_units (α := α) := by simp [named_units]
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h _ h1 (by simp)
  · rintro rfl; exact h _ h2 (by simp)

attribute [local irreducible] named_units

theorem s3_resolve (text key : String) (u : Resolved α) (hu : resolve_unit (α := α) text key = .ok u) :
    Horizontal.kind (α := α) u.horizontal = if text = "deg" then .Degrees else if text = "rad" then .Angular else .Any := by
  unfold resolve_unit at hu
  cases hx : (named_units (α := α)).find? (fun u => decide (u.id' = text)) with
  | some x =>
    rw [hx] at hu
    cases hu
    have hid : x.id' = text := by simpa using Array.find?_some hx
    rw [← hid]
    exact s3_named x (Array.mem_of_find?_eq_some hx)
  | none =>
    obtain ⟨nd, nr⟩ := s3_known text hx
    rw [hx] at hu
    rw [ite_eq_right nd, ite_eq_right nr]
    dsimp only at hu
    cases hp : proj_number (α := α) text with
    | none => rw [hp] at hu; cases hu
    | some f =>
      rw [hp] at hu
      dsimp only at hu
      split at hu
      · cases hu
      · cases hu; rfl

theorem s3_take_scale (params : Params) (key : String) (r : Option (Resolved α)) (h : take_scale (α := α) params key = .ok r) :
    (r.elim .Any fun u => Horizontal.kind (α := α) u.horizontal) = s3_side (α := α) params key := by
  unfold take_scale at h
  unfold s3_side
  by_cases f : params.flag (α := α) key = true
  · rw [ite_eq_right (by simp [f])] at h
    obtain ⟨u, hu, h⟩ := LotC.bind_eq_ok h
    cases h
    have words := s3_resolve _ _ u hu
    simp only [Option.elim, words, f, true_and]
    cases params.text (α := α) key <;> simp
  · rw [ite_eq_left (by simpa using f)] at h
    cases h
    simp [f]

/-- Every `unitconvert` accepted: it reads degrees exactly when `xy_in` is `deg`, radians exactly when it is `rad`, and anything else
otherwise, a factor or a unit of length included; the same for what it gives, with `xy_out`. Its distances are on the ellipsoid of the frame. -/
theorem s3_unitconvert_sides (params : Params) (frame : Frame α) (u : UnitConvert α) (h : UnitConvert.create (α := α) params frame = .ok u) :
    u.input_kind = s3_side (α := α) params "xy_in" ∧ u.output_kind = s3_side (α := α) params "xy_out" ∧
      u.distance_ellipsoid = (frame.earth.a', frame.earth.es') := by
  unfold UnitConvert.create at h
  obtain ⟨i, hi, h⟩ := LotC.bind_eq_ok h
  have ki := s3_take_scale params _ i hi
  cases i <;> dsimp only at h <;>
  · obtain ⟨o, ho, h⟩ := LotC.bind_eq_ok h
    have ko := s3_take_scale params _ o ho
    rw [← ki, ← ko]
    cases o <;> dsimp only at h <;>
    · obtain ⟨_, -, h⟩ := LotC.bind_eq_ok h
      obtain ⟨zi, -, h⟩ := LotC.bind_eq_ok h
      cases zi <;> dsimp only at h <;>
      · obtain ⟨zo, -, h⟩ := LotC.bind_eq_ok h
        cases zo <;> dsimp only at h <;>
        · obtain ⟨_, -, h⟩ := LotC.bind_eq_ok h
          obtain ⟨_, -, h⟩ := LotC.bind_eq_ok h
          obtain ⟨_, -, h⟩ := LotC.bind_eq_ok h
          cases h
          exact ⟨rfl, rfl, rfl⟩

/-! ## Grids and polyhedra -/

/-- The four files that store a shift on 32 bits round it in the same way; over the reals, where rounding is a stand-in, nothing is lost. -/
theorem s3_f32 (x : α) (r : ℝ) :
    gridshift.ntv1.f32_from_f64 x = gridshift.f32_from_f64 x ∧ gridshift.ntv1.f32_from_f64 x = gridshift.ntv2.f32_from_f64 x ∧
      gridshift.ntv1.f32_from_f64 x = gridshift.geotiff.samples.f32_from_f64 x ∧ gridshift.ntv1.f32_from_f64 r = r := ⟨rfl, rfl, rfl, rfl⟩

/-- A reading that is contained gives its own answer, value or refusal. -/
theorem s3_contained {T : Type} [Inhabited T] (read : Unit → Except Unit T) :
    gridshift.geotiff.contained (α := α) read = read () := rfl

/-- The mesh has the corners and the faces it is given, all of them and in order. -/
theorem s3_mesh (verts : Array (Array α)) (faces : Array (Array ℤ)) :
    (polyhedral.mesh verts faces).verts = verts ∧ (polyhedral.mesh verts faces).faces = faces := by
  refine ⟨rfl, ?_⟩
  unfold polyhedral.mesh
  simp

/-! ## The old datum shifts -/

theorem s3_deep_create (n : ℕ) (d : String) :
    ((Gen.crs.ignf_definition.deep (α := α) (n + 1) ()).part0.engine_Operation_create) d =
      Operation.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) d := by
  rw [Gen.crs.ignf_definition.deep]

/-- A step opened for the old datum shifts is the one of the operation read from the same text with `+break_cs2cs_recursion` at its end, and is
refused exactly when that operation is, for the same reason. For any depth of calls, and for the depth of the program. -/
theorem s3_legacy_open (n : ℕ) (definition : String) :
    let made := Operation.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) (definition ++ " +break_cs2cs_recursion")
    let opened := legacy.open'.once (α := α) (Gen.crs.ignf_definition.deep (α := α) (n + 1)) definition
    (∀ s, opened = .ok s ↔ ∃ op, made = .ok op ∧ op.step = s) ∧ (∀ e, opened = .error e ↔ made = .error e) ∧
      (n + 1 = Rs.loopFuel → legacy.open' (α := α) definition = opened) := by
  intro made opened
  have e : opened = made >>= fun op => pure op.step := by
    show legacy.open'.once _ _ = _
    unfold legacy.open'.once
    rw [s3_deep_create]
  refine ⟨fun s => ?_, fun s => ?_, fun h => ?_⟩
  · rw [e]
    cases made with
    | error x => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
    | ok op => exact ⟨fun h => ⟨op, rfl, by cases h; rfl⟩, fun ⟨_, h, k⟩ => by cases h; cases k; rfl⟩
  · rw [e]
    cases made with
    | error x => exact ⟨fun h => (by cases h; rfl), fun h => by cases h; rfl⟩
    | ok op => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · show legacy.open' definition = legacy.open'.once (Gen.crs.ignf_definition.deep (n + 1)) definition
    rw [h]
    rfl

end ProjModel.S3Steps
