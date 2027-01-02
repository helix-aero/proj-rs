import ProjProofs.Reals
import ProjProofs.Iso.TxWktNode
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s03
import ProjModel.Gen.iso19111.wkt.s16

/-! # Texts, names and codes of WKT -/

namespace ProjModel.M4Text

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import Gen.iso19111.wkt

variable {α : Type} [Num α]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Quotes and prefixes -/

theorem bytesOf_append (a b : List Char) : Rs.bytesOf (a ++ b) = Rs.bytesOf a + Rs.bytesOf b := by
  simp [Rs.bytesOf]

theorem slen_ofList (l : List Char) : Rs.slen (String.ofList l) = Rs.bytesOf l := by
  simp only [Rs.slen, Rs.bytesOf]
  congr 1
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [show String.ofList (c :: l) = String.ofList [c] ++ String.ofList l by rw [← String.ofList_append]; rfl,
      String.utf8ByteSize_append, ih]
    simp

/-- The text between quotes is read without them; quotes inside it stay. -/
theorem m4_strip_quotes (t : String) (n : WktNode) (h : n.value = "\"" ++ t ++ "\"") : strip_quotes (α := α) n = t := by
  have hv : n.value = String.ofList (['"'] ++ t.toList ++ ['"']) := by
    rw [h, String.ofList_append, String.ofList_append, String.ofList_toList]
  have hq : Rs.bytesOf ['"'] = 1 := by decide
  have hs : Rs.slen n.value = Rs.bytesOf t.toList + 2 := by
    rw [hv, slen_ofList, bytesOf_append, bytesOf_append, hq]; push_cast; ring
  have h1 : Rs.startsWith n.value (Rs.pChar '"') = true := by
    rw [hv, TxWktNode.startsWith_char]; simp
  have h2 : Rs.endsWith n.value (Rs.pChar '"') = true := by
    rw [hv]; exact TxWktNode.endsWith_quote _
  have h3 : Rs.slen n.value ≥ 2 := by rw [hs]; omega
  simp only [strip_quotes, h1, h2, h3, and_self, ite_true]
  have e : (Rs.slen n.value - 1).toNat = Rs.bytesOf (['"'] ++ t.toList) := by
    rw [hs, bytesOf_append, hq]; omega
  have t1 : Rs.takeBytes (['"'] ++ t.toList ++ ['"']) (Rs.bytesOf (['"'] ++ t.toList)) = some (['"'] ++ t.toList) :=
    TxWktNode.takeBytes_append _ _
  have t2 : Rs.takeBytes (['"'] ++ t.toList ++ ['"']) 1 = some ['"'] := by
    have := TxWktNode.takeBytes_append ['"'] (t.toList ++ ['"'])
    rw [hq] at this
    simpa using this
  have c : ¬ ((1 : Int) < 0 ∨ Rs.slen n.value - 1 < 1) := by rw [hs]; omega
  unfold Rs.sliceStr Rs.getStr
  rw [e, hv, String.toList_ofList, t1, show (1 : Int).toNat = 1 from rfl, t2]
  rw [← hv]
  have c' : (decide ((1 : Int) < 0) || decide (Rs.slen n.value - 1 < 1)) = false := by
    simpa [Bool.or_eq_false_iff] using c
  have c'' : ¬ Rs.slen n.value ≤ 1 := by omega
  simp [c', c'']

/-- A text that does not start with a quote is read as it is. -/
theorem m4_no_quotes (n : WktNode) (h : Rs.startsWith n.value (Rs.pChar '"') = false) :
    strip_quotes (α := α) n = n.value := by
  simp [strip_quotes, h]

/-- The name given to an inverted method starts with "Inverse of ", and reading that prefix back gives the name. -/
theorem m4_inverted_name (m : OperationMethod α) :
    Rs.stripPrefix (inverted_method (α := α) m).name (Rs.pStr "Inverse of ") = some m.name ∧
    (inverted_method (α := α) m).code = m.code := by
  refine ⟨?_, rfl⟩
  have : (inverted_method (α := α) m).name.toList = "Inverse of ".toList ++ m.name.toList := by
    simp only [inverted_method, String.toList_append]
  simp only [Rs.stripPrefix, Rs.pStr, this, List.isPrefixOf_iff_prefix, List.prefix_append, ite_true, Option.map_some,
    ← String.length_toList, List.drop_left, String.ofList_toList]

/-! ## Numbers and units -/

/-- Zero is written `0`, and `0.0` for ESRI. -/
theorem m4_zero (f : WktFormatter ℝ) :
    format_number (α := ℝ) 0 f = if f.esri = true then "0.0" else "0" := by
  have : Num.eq (0 : ℝ) (0.0 : ℝ) := by show (0 : ℝ) = 0.0; norm_num
  simp only [format_number, Id.run, pure, this, ite_true]

/-- A number without a decimal point is not shortened: the zeros of 1000 stay. -/
theorem m4_strip_fixed (t : String) (h : Rs.contains t (Rs.pChar '.') = false) : strip_fixed (α := α) t = t := by
  simp only [strip_fixed, Id.run, pure, h, Bool.false_eq_true, ite_false]

/-- Unit names change for ESRI only, and an ESRI name is kept when it is written again. -/
theorem m4_esri_unit (n : String) (f : WktFormatter α) :
    (f.esri = false → esri_unit_name (α := α) n f = n) ∧
    (f.esri = true → Rs.eqIgnoreCase n "metre" = true → Rs.eqIgnoreCase n "degree" = false →
      Rs.eqIgnoreCase n "grad" = false → esri_unit_name (α := α) n f = "Meter") ∧
    esri_unit_name (α := α) (esri_unit_name (α := α) n f) f = esri_unit_name (α := α) n f := by
  have a : Rs.eqIgnoreCase "Degree" "degree" = true := by decide
  have b : Rs.eqIgnoreCase "Grad" "degree" = false := by decide
  have c : Rs.eqIgnoreCase "Grad" "grad" = true := by decide
  have d : Rs.eqIgnoreCase "Meter" "degree" = false := by decide
  have e : Rs.eqIgnoreCase "Meter" "grad" = false := by decide
  have g : Rs.eqIgnoreCase "Meter" "metre" = false := by decide
  simp only [esri_unit_name, Id.run, pure]
  cases f.esri <;> cases h1 : Rs.eqIgnoreCase n "degree" <;> cases h2 : Rs.eqIgnoreCase n "grad" <;>
    cases h3 : Rs.eqIgnoreCase n "metre" <;> simp [a, b, c, d, e, g, h1, h2, h3]

/-! ## Identifiers -/

/-- A node is announced with an identifier exactly when the object has one. -/
theorem m4_node_from_ids (l : Array Identifier) : node_from_ids (α := α) l = .Present ↔ l ≠ #[] := by
  unfold node_from_ids
  by_cases h : l = #[] <;> simp [h]

/-- Without a database an authority is written as it is, with no version taken out of it. -/
theorem m4_split_authority (f : WktFormatter α) (h : f.db = none) (c : String) :
    WktFormatter.split_authority (α := α) f c = (c, none) := by
  simp only [WktFormatter.split_authority, Id.run, pure, h]

/-- An identifier removed because it does not fit leaves one warning, and the rest of the CRS as it was. -/
theorem m4_unset_id (p : WktParser α) (g : GeographicCRS α) :
    let r := WktParser.warn_unset_geographic_id (α := α) p g
    r.1.warnings.size = p.warnings.size + 1 ∧ r.2.identified.identifiers = #[] ∧
      r.2.identified.name = g.identified.name ∧ r.2.datum = g.datum ∧ r.2.coordinate_system = g.coordinate_system := by
  simp [WktParser.warn_unset_geographic_id, Id.run, pure]

/-! ## Methods -/

/-- A method of PROJ itself has one name in WKT 1. -/
theorem m4_proj_method (m : OperationMethod α) (h : Rs.startsWith m.name (Rs.pStr "PROJ ") = true) :
    wkt1_method_name (α := α) m = .ok "custom_proj4" := by
  unfold wkt1_method_name
  simp only [h, ite_true]
  rfl

/-- A method WKT 1 does not know at all is written under its own name, spaces as underscores. -/
theorem m4_unknown_method (m : OperationMethod α) (h : Rs.startsWith m.name (Rs.pStr "PROJ ") = false)
    (hs : m.name ≠ "Geostationary Satellite (Sweep X)") (hn : lookup_method (α := α) m = none) :
    wkt1_method_name (α := α) m = .ok (Rs.replace m.name (Rs.pChar ' ') "_") := by
  unfold wkt1_method_name
  simp only [h, hs, hn, Bool.false_eq_true, ite_false]
  rfl

/-- A method found in the table has the EPSG code of the method, or its name; the text of a code that is not a number
finds nothing by itself. -/
theorem m4_lookup_method (m : OperationMethod α) (r : parammap.MethodMap) (h : lookup_method (α := α) m = some r) :
    ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) m.code).toOption = some r.epsg_code ∧ r.epsg_code ≠ 0) ∨
      names_match (α := α) r.wkt2_name m.name = true := by
  unfold lookup_method at h
  have p := Array.find?_some h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at p
  rcases p with ⟨h0, h1⟩ | p
  · left
    rw [h1]
    refine ⟨?_, h0⟩
    cases hc : (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) m.code).toOption with
    | none => rw [hc] at h0; exact absurd rfl h0
    | some k => rfl
  · exact .inr p

/-! ## Heights of LAS files, and the parameters `TOWGS84` leaves -/

/-- A height of a LAS file is taken for NAVD88 only when it goes up in metres or in US survey feet, with the code of that
unit; any other one is left as it is. -/
theorem m4_las (p : WktParser α) (q : Props α) (a : Axis α) :
    (a.direction ≠ "up" → WktParser.apply_las_vertical (α := α) p q a = q) ∧
    (a.direction = "up" → a.unit.name = "metre" → (WktParser.apply_las_vertical (α := α) p q a).name = "NAVD88 height" ∧
      (WktParser.apply_las_vertical (α := α) p q a).identifiers = #[Identifier.new (α := α) "EPSG" "5703"]) ∧
    (a.direction = "up" → a.unit.name = "US survey foot" →
      (WktParser.apply_las_vertical (α := α) p q a).identifiers = #[Identifier.new (α := α) "EPSG" "6360"]) ∧
    (a.unit.name ≠ "metre" → a.unit.name ≠ "US survey foot" → WktParser.apply_las_vertical (α := α) p q a = q) := by
  refine ⟨fun h => ?_, fun h u => ?_, fun h u => ?_, fun h u => ?_⟩
  · simp [WktParser.apply_las_vertical, Id.run, pure, Axis.direction', h]
  · simp [WktParser.apply_las_vertical, Id.run, pure, Axis.direction', UnitOfMeasure.name', Axis.unit', h, u]
  · simp [WktParser.apply_las_vertical, Id.run, pure, Axis.direction', UnitOfMeasure.name', Axis.unit', h, u]
  · simp [WktParser.apply_las_vertical, Id.run, pure, Axis.direction', UnitOfMeasure.name', Axis.unit', h, u]

/-- The parameters of `TOWGS84` serve once: after the bound CRS is made, the reader has none, and no grid. -/
theorem m4_bind_towgs84 (p : WktParser α) (s : Crs α) : ∃ b q, WktParser.bind_towgs84 (α := α) p s = .ok (.Crs (.Bound b), q) ∧
    q.towgs84 = #[] ∧ WktParser.datum_grids (α := α) q = "" ∧ q.warnings = p.warnings := ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- A unit without a factor is refused, but for a unit of time; a unit without a name is always refused. -/
theorem m4_unit_refused (p : WktParser α) (n : WktNode) (k : UnitKind)
    (h : n.children.size = 0 ∨ n.children.size = 1 ∧ k ≠ .Time) :
    WktParser.build_unit (α := α) p n k = .error (invalid (α := α) ("not enough children in " ++ n.value ++ " node")) := by
  unfold WktParser.build_unit
  by_cases hk : (Int.ofNat n.children.size) < 2 ∧ k ≠ .Time
  · simp only [hk, ne_eq, not_false_eq_true, and_self, ite_true]; rfl
  · have h0 : n.children.isEmpty = true := by
      rcases h with h | ⟨h, h'⟩
      · simpa using h
      · exact absurd ⟨by simp [h], h'⟩ hk
    simp only [hk, h0, ite_false, ite_true]; rfl

end ProjModel.M4Text
