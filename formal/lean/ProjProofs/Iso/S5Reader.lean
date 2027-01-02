import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt_import.niche.s02

/-! # The WKT reader: its nodes, its settings, its reports -/

namespace ProjModel.S5Reader

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

variable {α : Type} [Num α]

/-- A node gives back the keyword and the children it was made of, and is made of nothing else. -/
theorem s5_node (n : WktNode) (v : String) (c : Array WktNode) :
    WktNode.value' (α := α) ⟨v, c⟩ = v ∧ WktNode.children' (α := α) ⟨v, c⟩ = c ∧ (⟨WktNode.value' (α := α) n, WktNode.children' (α := α) n⟩ : WktNode) = n :=
  ⟨rfl, rfl, by cases n; rfl⟩

/-- An ensemble comes out of what was read exactly when it is the object itself, or the ensemble of a geographic, a geodetic (of the three kinds) or a
vertical CRS: never of a projected, a compound or a bound one, nor of a datum. -/
theorem s5_object_ensemble (o : WktObject α) (e : DatumEnsemble α) :
    o.ensemble = some e ↔ o = .Ensemble e ∨ (∃ g, o = .Crs (.Geographic g) ∧ g.ensemble = some e) ∨ (∃ g, o = .Crs (.Geodetic g) ∧ g.datum_ensemble = some e)
      ∨ ∃ v, o = .Crs (.Vertical v) ∧ v.ensemble = some e := by
  cases o
  case Crs c =>
    cases c <;> simp [WktObject.ensemble, GeographicCRS.datum_ensemble, VerticalCRS.datum_ensemble]
  all_goals simp [WktObject.ensemble]

/-- Without a database no name has an alias. With one, the answer is that of the database for the ESRI aliases of this table. -/
theorem s5_alias (p : WktParser α) (name table : String) (r : String × String × String) :
    p.alias name table = some r ↔ ∃ db, p.db = some db ∧ db.official_from_alias name table "ESRI" = some r := by
  unfold WktParser.alias
  cases p.db <;> simp

/-- A reader starts strict, without database, without anything read or reported, and the default one is the same. -/
theorem s5_parser_new :
    WktParser.default' (α := α) = WktParser.new ∧ (WktParser.new (α := α)).strict = true ∧ (WktParser.new (α := α)).id_conflict = .Unset
      ∧ (WktParser.new (α := α)).db.isNone ∧ (WktParser.new (α := α)).esri = false ∧ (WktParser.new (α := α)).maybe_esri = false
      ∧ (WktParser.new (α := α)).warnings' = #[] ∧ (WktParser.new (α := α)).grammar_errors' = #[] ∧ (WktParser.new (α := α)).grammar_error_bytes' = #[]
      ∧ (WktParser.new (α := α)).failure_bytes' = none ∧ (WktParser.new (α := α)).towgs84 = #[] ∧ (WktParser.new (α := α)).grids = ""
      ∧ (WktParser.new (α := α)).vertical_grids = "" ∧ (WktParser.new (α := α)).compound_geographic_name = none
      ∧ (WktParser.new (α := α)).compound_geographic.isNone :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each of the four reports of a reader gives back what was put in its own field. -/
theorem s5_parser_reports (p : WktParser α) (w g : Array String) (b : Array (Array Int)) (f : Option (Array Int)) :
    ({ p with warnings := w, grammar_errors := g, grammar_error_bytes := b, failure_bytes := f } : WktParser α).warnings' = w
      ∧ ({ p with warnings := w, grammar_errors := g, grammar_error_bytes := b, failure_bytes := f } : WktParser α).grammar_errors' = g
      ∧ ({ p with warnings := w, grammar_errors := g, grammar_error_bytes := b, failure_bytes := f } : WktParser α).grammar_error_bytes' = b
      ∧ ({ p with warnings := w, grammar_errors := g, grammar_error_bytes := b, failure_bytes := f } : WktParser α).failure_bytes' = f :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- After `keep_incompatible_identifiers` the reader keeps an identifier that disagrees, the reader lent for the next call is the same one, a second
call changes nothing, and all the rest is as before: put the old rule back and the reader is the old one. -/
theorem s5_keep_identifiers (p : WktParser α) :
    p.keep_incompatible_identifiers.1.id_conflict = .Keep ∧ p.keep_incompatible_identifiers.2 = p.keep_incompatible_identifiers.1
      ∧ p.keep_incompatible_identifiers.1.keep_incompatible_identifiers = p.keep_incompatible_identifiers
      ∧ ({ p.keep_incompatible_identifiers.1 with id_conflict := p.id_conflict } : WktParser α) = p := ⟨rfl, rfl, rfl, rfl⟩

/-- The refusals of the reader are `Invalid` with the message given; a missing node is named in it, and two keywords never give the same message. -/
theorem s5_refusals (m k k' : String) :
    wkt_import.invalid (α := α) m = .Invalid m ∧ niche.missing (α := α) k = .Invalid ("missing " ++ k ++ " node")
      ∧ (niche.missing (α := α) k = niche.missing (α := α) k' ↔ k = k') := by
  refine ⟨rfl, rfl, fun h => ?_, fun h => h ▸ rfl⟩
  have h := FactoryError.Invalid.inj h
  have h := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq, List.append_cancel_right_eq] at h
  exact String.toList_inj.mp h

end ProjModel.S5Reader
