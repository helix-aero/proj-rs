import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt.s16

/-! # The state of the WKT writer: the root's code, the units, the base, the text -/

set_option linter.unusedVariables false

namespace ProjModel.S1Wkt

open ProjModel Gen.iso19111 Gen.iso19111.wkt

variable {α : Type} [Num α]

theorem s1_ite {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {a b : β} (h : P a) (k : P b) : P (if c then a else b) := by
  split <;> assumption

/-- `top_has_id` is about the root node alone: opening the root sets it, to true exactly when the root has a code or the writer
was already under one, and no node opened below changes it. -/
theorem s1_top_has_id (f : WktFormatter α) (keyword : String) (id' : NodeId) :
    (f.stack_has_id.size = 1 →
      top_has_id (WktFormatter.start_node f keyword id') = (decide (id' = .Present) || (f.stack_has_id.back?).getD false)) ∧
    (2 ≤ f.stack_has_id.size → top_has_id (WktFormatter.start_node f keyword id') = top_has_id f) ∧
    (∀ c, top_has_id (WktFormatter.create (α := α) c) = false) := by
  have e : (WktFormatter.start_node f keyword id').stack_has_id
      = f.stack_has_id.push (decide (id' = .Present) || (f.stack_has_id.back?).getD false) := by
    unfold WktFormatter.start_node WktFormatter.write_indent
    simp only [Id.run, pure]
    repeat' refine s1_ite (P := fun g : WktFormatter α => g.stack_has_id
      = f.stack_has_id.push (decide (id' = .Present) || (f.stack_has_id.back?).getD false)) ?_ ?_
    all_goals rfl
  refine ⟨fun h => ?_, fun h => ?_, fun c => rfl⟩
  · unfold top_has_id Rs.getO; rw [e]; simp [Array.getElem_push, h]
  · unfold top_has_id Rs.getO; rw [e]; rw [Array.getElem?_push_lt (show (1 : ℤ).toNat < f.stack_has_id.size from h)]; rw [Array.getElem?_eq_getElem (show (1 : ℤ).toNat < f.stack_has_id.size from h)]

/-- Whether the units are written is the last rule put on the stack; taking it off gives the rule before it; a new writer writes them,
and without a rule they are not written. -/
theorem s1_output_unit_now (f : WktFormatter α) (b : Bool) (c : WktConvention) :
    WktFormatter.output_unit_now { f with output_unit := f.output_unit.push b } = b ∧
    WktFormatter.output_unit_now { f with output_unit := (f.output_unit.push b).pop } = WktFormatter.output_unit_now f ∧
    WktFormatter.output_unit_now (WktFormatter.create (α := α) c) = true ∧
    WktFormatter.output_unit_now { f with output_unit := #[] } = false := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> simp [WktFormatter.output_unit_now]

/-- Giving the writer a database changes neither its text nor any other of its settings; the text of a new writer is empty. -/
theorem s1_to_wkt (f : WktFormatter α) (db : factory.DatabaseContext α) (c : WktConvention) :
    WktFormatter.with_database f db = { f with db := some db } ∧
    WktFormatter.to_wkt (WktFormatter.with_database f db) = WktFormatter.to_wkt f ∧ WktFormatter.to_wkt f = f.result ∧
    WktFormatter.to_wkt (WktFormatter.create (α := α) c) = "" := ⟨rfl, rfl, rfl, rfl⟩

/-- The frame of a base CRS, for every CRS and every writer: its datum when it has one; else its ensemble, as an ensemble in WKT2:2019
only and as a datum in the older texts; else nothing is written and nothing of the writer changes. -/
theorem s1_export_base_datum (crs : model.GeodeticCRS α) (f : WktFormatter α) :
    (∀ d, crs.datum = some d → export_base_datum crs f = export_geodetic_datum d f) ∧
    (∀ e, crs.datum = none → crs.datum_ensemble = some e →
      export_base_datum crs f = if f.wkt2 = true ∧ f.keywords_2019 = true then export_ensemble e f else export_ensemble_as_datum e f) ∧
    (crs.datum = none → crs.datum_ensemble = none → export_base_datum crs f = f) := by
  unfold export_base_datum export_geodetic_anchor
  refine ⟨fun d h => ?_, fun e h k => ?_, fun h k => ?_⟩
  · rw [h]; rfl
  · rw [h, k]
    dsimp only
    cases f.wkt2 <;> cases f.keywords_2019 <;> rfl
  · rw [h, k]; rfl

end ProjModel.S1Wkt
