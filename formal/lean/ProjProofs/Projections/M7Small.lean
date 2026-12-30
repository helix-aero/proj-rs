import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.engine.nkg.s01
import ProjModel.Gen.engine.legacy.s02
import ProjModel.Gen.projections.gridshift.s05
import ProjModel.Gen.projections.models.defmodel.s02
import ProjModel.Gen.projections.models.tinshift.s10

/-! What the small readers do with what is absent: a cell, a grid file, a unit, an authority. -/

namespace ProjModel.Gen.engine.nkg
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- A cell of the base read as a number: NULL is absent, never zero; a real and a whole number are themselves; bytes
are refused. A row that cannot be read is an error. -/
theorem m7_cell_f64 (row : outside.Row α) (i : Int) :
    (outside.Row.get_ref row i = .ok .Null → cell_f64 row i = .ok none) ∧
    (∀ v, outside.Row.get_ref row i = .ok (.Real v) → cell_f64 row i = .ok (some v)) ∧
    (∀ n, outside.Row.get_ref row i = .ok (.Integer n) → cell_f64 row i = .ok (some (Num.ofInt n))) ∧
    (∀ b, outside.Row.get_ref row i = .ok (.Blob b) → ∃ e, cell_f64 row i = .error e) ∧
    (∀ e, outside.Row.get_ref row i = .error e → cell_f64 row i = .error e) := by
  unfold cell_f64
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h]; rfl
  · intro v h; rw [h]; rfl
  · intro v h; rw [h]; rfl
  · intro v h; rw [h]; exact ⟨_, rfl⟩
  · intro v h; rw [h]; rfl

/-- The same for a cell read as a text: NULL is absent, never an empty text, and a whole number is written out. -/
theorem m7_cell_text (row : outside.Row α) (i : Int) :
    (outside.Row.get_ref row i = .ok .Null → cell_text row i = .ok none) ∧
    (∀ n, outside.Row.get_ref row i = .ok (.Integer n) → cell_text row i = .ok (some (toString n))) ∧
    (∀ b, outside.Row.get_ref row i = .ok (.Blob b) → ∃ e, cell_text row i = .error e) ∧
    (∀ e, outside.Row.get_ref row i = .error e → cell_text row i = .error e) := by
  unfold cell_text
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [h]; rfl
  · intro v h; rw [h]; rfl
  · intro v h; rw [h]; exact ⟨_, rfl⟩
  · intro v h; rw [h]; rfl

/-- A unit that must be there and has no factor in the base is an error: no factor is made up. -/
theorem m7_required_conv (c : outside.Connection α) (code : String) :
    (conv c "EPSG" code = .ok none → required_conv c code = .error .QueryReturnedNoRows) ∧
    (∀ v, required_conv c code = .ok v ↔ conv c "EPSG" code = .ok (some v)) := by
  unfold required_conv
  cases conv c "EPSG" code with
  | error e => exact ⟨fun h => (by cases h), fun v => ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  | ok o =>
    cases o with
    | none => exact ⟨fun _ => rfl, fun v => ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    | some w => exact ⟨fun h => (by cases h), fun v => ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩⟩

end ProjModel.Gen.engine.nkg

namespace ProjModel.Gen.engine.legacy
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- When the inner step works on the stack of the pipeline, many points are done one by one, exactly as single ones,
both ways. -/
theorem m7_batch_stack (l : Legacy α) (h : l.inner.needs_pipeline_stack = true) (c : Array (Coord α))
    (f : Array (Option TransformError)) :
    Legacy.forward_batch l c f = one_by_one c f (Legacy.forward l) ∧
    Legacy.inverse_batch l c f = one_by_one c f (Legacy.inverse l) := by
  unfold Legacy.forward_batch Legacy.inverse_batch
  simp only [h, ite_true]
  exact ⟨rfl, rfl⟩

end ProjModel.Gen.engine.legacy

namespace ProjModel.Gen.projections.gridshift
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- An empty list of grids, and a lone `@`, are refused. -/
theorem m7_no_name (o : String → Except Fail (GridSet α)) :
    load_names "" o = .error (grid_not_found (α := α)) ∧ load_names "@" o = .error (grid_not_found (α := α)) :=
  ⟨rfl, rfl⟩

/-- Two grid files with a different number of grids are not the same; over the reals a file is the same as itself. -/
theorem m7_same_set (a b : GridSet ℝ) :
    (a.nodes.size ≠ b.nodes.size → same_set a b = false) ∧ same_set a a = true := by
  constructor
  · intro h
    have h' : (Int.ofNat a.nodes.size) ≠ (Int.ofNat b.nodes.size) := by simpa using h
    unfold same_set
    simp only [Id.run, ite_eq_left h']
    rfl
  · have fold : ∀ xs : List Int,
        List.foldl (fun (_ : Option Bool × Unit) (_ : Int) => (none, ())) (none, ()) xs = (none, ()) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    unfold same_set
    simp [Id.run, ← Array.foldl_toList, fold]
    rfl

/-- A grid in projected coordinates never goes round the earth, however wide it is. -/
theorem m7_full_world (e : Extent α) (h : e.geographic = false) : Extent.full_world e = false := by
  unfold Extent.full_world
  simp [h]

end ProjModel.Gen.projections.gridshift

namespace ProjModel.Gen.projections.models
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- A CRS of a deformation model without an authority, that is without a colon, is taken as geographic, and the base is
not asked. -/
theorem m7_no_authority (d : String) (h : Rs.splitOnce d (Rs.pChar ':') = none) :
    defmodel.is_geographic (α := α) d = true := by
  unfold defmodel.is_geographic
  rw [h]
  rfl

/-- `tinshift` without `+file`, or with an empty one, is refused, and nothing is read. -/
theorem m7_tin_needs_file (p : engine.Params) (f : engine.Frame α)
    (h : p.text (α := α) "file" = none ∨ p.text (α := α) "file" = some "") :
    tinshift.build p f = .error (engine.CreateError.missing (α := α) "+file= should be specified.") := by
  unfold tinshift.build
  rcases h with h | h <;> rw [h] <;> rfl

end ProjModel.Gen.projections.models
