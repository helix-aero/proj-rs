import ProjProofs.Core.PipeTextInvert
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.conversion_export.s02
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.transform_export.s03

/-! # The PROJ string of a conversion: its inverse, its refusals -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3BuildText
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.model LotC ProjProofs.PipeInv

variable {α : Type} [Num α]

/-- The steps of a text, read from an empty formatter. -/
def stepsOf (α : Type) [Num α] (t : String) : Array Step :=
  (PipelineFormatter.ingest_proj_string (α := α) (PipelineFormatter.with_grid_names (α := α) #[]) t).steps

/-- What `start_inversion`, the reading of a text and `stop_inversion` give: its steps in the opposite order, each inverted. -/
theorem inverted_text (t : String) :
    let g := PipelineFormatter.stop_inversion (α := α) (PipelineFormatter.ingest_proj_string (α := α)
      (PipelineFormatter.start_inversion (α := α) (PipelineFormatter.with_grid_names (α := α) #[])) t)
    g.steps = ((stepsOf α t).map ProjProofs.PipeInv.flip).reverse ∧ g.inversions = #[] := by
  have e : PipelineFormatter.ingest_proj_string (α := α) (PipelineFormatter.start_inversion (α := α) (PipelineFormatter.with_grid_names (α := α) #[])) t =
      { PipelineFormatter.ingest_proj_string (α := α) (PipelineFormatter.with_grid_names (α := α) #[]) t with inversions := #[0] } := by
    unfold PipelineFormatter.ingest_proj_string
    rfl
  dsimp only
  rw [e]
  have k := stop_inversion_eq { PipelineFormatter.ingest_proj_string (α := α) (PipelineFormatter.with_grid_names (α := α) #[]) t with inversions := #[0] }
    #[] (stepsOf α t) #[] (by simp [stepsOf]) rfl
  have k' : PipelineFormatter.stop_inversion (α := α) { PipelineFormatter.ingest_proj_string (α := α) (PipelineFormatter.with_grid_names (α := α) #[]) t with inversions := #[0] } = _ := k
  rw [k']
  exact ⟨by simp, rfl⟩

/-- A conversion that is not inverted is written without calling the exporter again. -/
theorem forward_once (r r' : ∀ (c : Conversion α) (a : TmercExport), Except FactoryError String) (c : Conversion α) (a : TmercExport)
    (h : c.inverted = false) : Conversion.export_to_proj_inner.once r c a = Conversion.export_to_proj_inner.once r' c a := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := c
  dsimp only at h
  subst h
  unfold Conversion.export_to_proj_inner.once
  simp only [Bool.false_eq_true, ite_false]

/-- **The string of an inverse is the string of the conversion read backwards.** For an inverted conversion that is not itself a PROJ
string: it is refused when it has a source or a target CRS; else, when it is written, the conversion that is not inverted is written too,
and the text is that of its steps in the opposite order, each with `+inv` flipped. -/
theorem n3_inverted_conversion (c : Conversion α) (a : TmercExport) (t : String) (hp : OperationMethod.proj_based_text c.method = none)
    (hi : c.inverted = true) (h : Conversion.export_to_proj_inner c a = .ok t) :
    c.source_crs = none ∧ c.target_crs = none ∧
      ∃ forward g, Conversion.export_to_proj_inner { c with inverted := false } a = .ok forward ∧
        t = PipelineFormatter.finish (α := α) g .Single ∧ g.steps = ((stepsOf α forward).map ProjProofs.PipeInv.flip).reverse := by
  unfold Conversion.export_to_proj_inner at h
  rw [show Conversion.export_to_proj_inner.deep (α := α) Rs.loopFuel =
    Conversion.export_to_proj_inner.once (Conversion.export_to_proj_inner.deep 999999) from rfl] at h
  unfold Conversion.export_to_proj_inner.once at h
  rw [hp] at h
  change (if c.inverted = true then _ else _) = _ at h
  rw [ite_eq_left hi] at h
  by_cases q : c.source_crs.isSome = true ∨ c.target_crs.isSome = true
  · change (if c.source_crs.isSome = true ∨ c.target_crs.isSome = true then _ else _) = _ at h
    rw [ite_eq_left q] at h; cases h
  · change (if c.source_crs.isSome = true ∨ c.target_crs.isSome = true then _ else _) = _ at h
    rw [ite_eq_right q] at h
    push Not at q
    refine ⟨by simpa using q.1, by simpa using q.2, ?_⟩
    change (Conversion.export_to_proj_inner.once _ { c with inverted := false } a >>= _) = _ at h
    cases e : Conversion.export_to_proj_inner.once (Conversion.export_to_proj_inner.deep 999999) { c with inverted := false } a with
    | error x => rw [e] at h; cases h
    | ok f =>
      rw [e] at h
      cases h
      refine ⟨f, _, ?_, rfl, (inverted_text f).1⟩
      unfold Conversion.export_to_proj_inner
      rw [forward_once _ (Conversion.export_to_proj_inner.deep 999999) _ _ rfl]
      exact e

/-- `export_proj_based_definition`: an empty text and `+proj=noop` are their own inverse; any other text is kept with single spaces, or
read backwards. -/
theorem n3_proj_based_definition (s : String) :
    let n := Rs.join (Rs.words s) " "
    if n.isEmpty = true ∨ n = "+proj=noop" then ∀ d, buildop.export_proj_based_definition (α := α) s d = .ok "+proj=noop"
    else buildop.export_proj_based_definition (α := α) s .Forward = .ok n ∧
      ∃ g, buildop.export_proj_based_definition (α := α) s .Inverse = .ok (PipelineFormatter.finish (α := α) g .Single) ∧
        g.steps = ((stepsOf α n).map ProjProofs.PipeInv.flip).reverse := by
  intro n
  unfold buildop.export_proj_based_definition
  split
  · rename_i h; intro d; dsimp only; rw [ite_eq_left h]; rfl
  · rename_i h
    dsimp only
    rw [ite_eq_right h, ite_eq_right h]
    exact ⟨rfl, _, rfl, (inverted_text n).1⟩

/-- `belgian_lambert_on`: a string for a direct conversion of EPSG method 9803, and for no other. -/
theorem n3_belgian_lambert (c : Conversion α) (e : Ellipsoid α) :
    (Conversion.belgian_lambert_on c e).isSome = true ↔ c.inverted = false ∧ c.method.epsg_number = 9803 := by
  unfold Conversion.belgian_lambert_on
  simp only [id_run, id_pure, id_bind]
  split
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨a, b⟩
    simp [a, b] at h
  · rename_i h
    push Not at h
    simpa [and_assoc] using h

/-- `polar_stereographic_c_on`: a string for a direct conversion of EPSG method 9830, and for no other. -/
theorem n3_polar_c_when (c : Conversion α) (e : Ellipsoid α) :
    (Conversion.polar_stereographic_c_on c e).isSome = true ↔ c.inverted = false ∧ c.method.epsg_number = 9830 := by
  unfold Conversion.polar_stereographic_c_on
  simp only [id_run, id_pure, id_bind]
  split
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨a, b⟩
    simp [a, b] at h
  · rename_i h
    push Not at h
    simpa [and_assoc] using h

/-- `on_ellipsoid`: the two methods whose string needs the ellipsoid never answer for the same conversion, so their order does not matter. -/
theorem n3_on_ellipsoid (c : Conversion α) (e : Ellipsoid α) (t : String) :
    Conversion.on_ellipsoid c e = some t ↔ Conversion.belgian_lambert_on c e = some t ∨ Conversion.polar_stereographic_c_on c e = some t := by
  unfold Conversion.on_ellipsoid
  have one := n3_belgian_lambert c e
  have two := n3_polar_c_when c e
  cases h : Conversion.belgian_lambert_on c e with
  | none => simp
  | some a =>
    have : Conversion.polar_stereographic_c_on c e = none := by
      cases k : Conversion.polar_stereographic_c_on c e with
      | none => rfl
      | some b =>
        have n1 := (one.1 (by rw [h]; rfl)).2
        have n2 := (two.1 (by rw [k]; rfl)).2
        rw [n1] at n2; exact absurd n2 (by decide)
    rw [this]; simp

/-- `vertical_unit_factor`: the size of the source unit in target units, for two vertical CRS; anything else is refused. -/
theorem n3_vertical_unit_factor (s t : Option (Crs α)) (x : α) :
    conversion_export.vertical_unit_factor s t = .ok x ↔ ∃ a b, s = some (.Vertical a) ∧ t = some (.Vertical b) ∧
      x = a.coordinate_system.axis.unit.conversion_to_si / b.coordinate_system.axis.unit.conversion_to_si := by
  unfold conversion_export.vertical_unit_factor
  constructor
  · intro h
    split at h
    · rename_i a b e
      cases h
      simp only [Prod.mk.injEq] at e
      exact ⟨a, b, e.1, e.2, rfl⟩
    · cases h
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    rfl

open transform_export in
/-- `shifted_side`: the axes of a grid shift are those of the geographic CRS, or, only when there is none, those of a derived one with
the step of its pole. -/
theorem n3_shifted_side (c : Crs α) (r : ShiftedSide α) :
    shifted_side c = some r ↔ (∃ g, extract_geographic c = some g ∧ r = { pole := none, axes := g.coordinate_system.axes }) ∨
      (extract_geographic c = none ∧ ∃ d b p, derived_geographic c = some (d, b) ∧ projstring.derived_pole_step d = some p ∧
        r = { pole := some p, axes := derived_axes d }) := by
  unfold shifted_side
  cases e : extract_geographic c with
  | some g => simp [eq_comm]; rfl
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, true_and, false_or]
    cases d : derived_geographic c with
    | none => simp
    | some q =>
      obtain ⟨q, b⟩ := q
      cases p : projstring.derived_pole_step q with
      | none => simp [p]
      | some p => simp [p, eq_comm]

end ProjModel.N3BuildText
