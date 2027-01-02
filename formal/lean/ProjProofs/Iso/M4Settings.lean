import ProjProofs.Reals
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt.s16
import ProjModel.Gen.iso19111.wkt.s19
import ProjModel.Gen.iso19111.wkt.niche.s01
import ProjModel.Gen.iso19111.wkt.niche.s03
import ProjModel.Gen.iso19111.wkt.niche.s05

/-! # The settings of the WKT writer, and what it takes from a CRS -/

namespace ProjModel.M4Settings

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt

variable {α : Type} [Num α]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## A new writer -/

/-- A new writer has written nothing and has no open node; it is strict; only the two WKT 1 forms are not WKT 2, only the
ESRI one writes on one line and takes `LINUNIT`. -/
theorem m4_create (c : WktConvention) :
    let f := WktFormatter.create (α := α) c
    f.result = "" ∧ f.indent_level = 0 ∧ f.strict = true ∧ WktFormatter.convention' (α := α) f = c ∧
    (f.wkt2 = false ↔ c = .Wkt1Gdal ∨ c = .Wkt1Esri) ∧ (f.esri = true ↔ c = .Wkt1Esri) ∧
    f.multi_line = !f.esri ∧ f.allow_linunit = f.esri ∧
    (f.keywords_2019 = true ↔ c = .Wkt2_2019 ∨ c = .Wkt2_2019Simplified) := by
  cases c <;> simp [WktFormatter.create, WktFormatter.convention']

/-- Identifiers are written by a new writer, but by the ESRI one, and no longer once they are hidden. -/
theorem m4_hide_new (c : WktConvention) :
    WktFormatter.output_id_now (α := α) (WktFormatter.create (α := α) c) = decide (c ≠ .Wkt1Esri) ∧
    ∃ f, WktFormatter.hide_identifiers (α := α) (WktFormatter.create (α := α) c) = .ok (f, f) ∧
      WktFormatter.output_id_now (α := α) f = false := by
  cases c <;> refine ⟨rfl, _, rfl, rfl⟩

/-- Identifiers cannot be hidden while a node is open. -/
theorem m4_hide_refused (f : WktFormatter α) (h : f.indent_level ≠ 0) :
    WktFormatter.hide_identifiers (α := α) f =
      .error (.Invalid "setOutputId() shall only be called when the stack state is empty") := by
  unfold WktFormatter.hide_identifiers
  simp only [h, ne_eq, not_false_eq_true, ite_true]
  rfl

/-- Marking the current node as having an identifier changes the last mark only, and clearing it undoes it when it was
not set. -/
theorem m4_mark_id (f : WktFormatter α) (s : Array Bool) (h : f.stack_has_id = s.push false) :
    (WktFormatter.simul_cur_node_has_id (α := α) f).1 = { f with stack_has_id := s.push true } ∧
    WktFormatter.simul_cur_node_has_id_cleared (α := α) (WktFormatter.simul_cur_node_has_id (α := α) f).1 = f := by
  have key : ∀ (b c : Bool) (g : WktFormatter α), g.stack_has_id = s.push b →
      Rs.setIdx g.stack_has_id (Int.ofNat g.stack_has_id.size - 1) c = s.push c ∧
      0 ≤ Int.ofNat g.stack_has_id.size - 1 ∧ Int.ofNat g.stack_has_id.size - 1 < Int.ofNat g.stack_has_id.size := by
    intro b c g hg
    rw [hg]
    refine ⟨?_, by simp, by simp⟩
    simp only [Rs.setIdx, Array.size_push, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      Int.toNat_natCast]
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.size_push] at h2
    by_cases e : i = s.size
    · subst e
      rw [Array.getElem_setIfInBounds_self]
      simp
    · rw [Array.getElem_setIfInBounds_ne (by simpa using h2) (Ne.symm e), Array.getElem_push_lt (by omega),
        Array.getElem_push_lt (by omega)]
  have e : (WktFormatter.simul_cur_node_has_id (α := α) f).1 = { f with stack_has_id := s.push true } := by
    obtain ⟨a, b⟩ := key false true f h
    simp only [WktFormatter.simul_cur_node_has_id, Id.run, pure, b, and_self, ite_true, a]
  refine ⟨e, ?_⟩
  rw [e]
  obtain ⟨a, b⟩ := key true false { f with stack_has_id := s.push true } rfl
  simp only [WktFormatter.simul_cur_node_has_id_cleared, Id.run, pure, b, and_self, ite_true, a, ← h]

/-! ## What only WKT 2 can say -/

/-- What only WKT 2 can say is refused exactly by the WKT 1 writers, and the message names it. -/
theorem m4_require_wkt2 (f : WktFormatter α) (w : String) :
    (niche.require_wkt2 (α := α) f w = .ok () ↔ f.wkt2 = true) ∧
    (f.wkt2 = false → niche.require_wkt2 (α := α) f w = .error (.Format (w ++ " can only be exported to WKT2"))) := by
  unfold niche.require_wkt2
  cases f.wkt2 <;> simp

/-- Each kind of derived CRS has its own refusal. -/
theorem m4_derived_refusal (a b : Gen.iso19111.niche.DerivedKind)
    (h : niche.derived_wkt_refusal (α := α) a = niche.derived_wkt_refusal (α := α) b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [niche.derived_wkt_refusal] at h)

/-! ## The two dimensions of a geographic CRS -/

/-- Without its height, a geographic CRS has its first two axes and the rest of its description; doing it twice is doing
it once. -/
theorem m4_without_height (g : GeographicCRS α) :
    let f := geographic_without_height (α := α) g
    f.coordinate_system.axes = g.coordinate_system.axes.extract 0 2 ∧ f.identified.name = g.identified.name ∧
      f.identified.identifiers = g.identified.identifiers ∧ f.datum = g.datum ∧ f.ensemble = g.ensemble ∧
      geographic_without_height (α := α) f = f := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [geographic_without_height, Id.run, pure, Rs.slice]
  simp

/-- Without a database, the horizontal part written for a compound CRS has the first two axes, no identifier, and the
name and the datum of the CRS. -/
theorem m4_horizontal_part (g : GeographicCRS α) (f : WktFormatter α) (h : f.db = none) :
    let r := horizontal_for_compound (α := α) g f
    r.coordinate_system.axes = g.coordinate_system.axes.extract 0 2 ∧ r.identified.identifiers = #[] ∧
      r.identified.name = g.identified.name ∧ r.datum = g.datum := by
  simp [horizontal_for_compound, Id.run, pure, h, Rs.slice]

/-- Without a database, a CRS written in WKT 1 without its height is the CRS demoted to two dimensions. -/
theorem m4_nonconformant_2d (g : GeographicCRS α) :
    nonconformant_geographic_2d (α := α) g none =
      geographic_without_height (α := α) (GeographicCRS.demote_to_2d (α := α) g none) := by
  simp only [nonconformant_geographic_2d, Id.run, pure]

/-! ## Units, meridians and names -/

/-- The angular unit of a base CRS is that of its first axis, and the degree when it has none. -/
theorem m4_base_unit (g : GeographicCRS α) :
    (g.coordinate_system.axes = #[] → base_angular_unit (α := α) (.Geographic g) = UnitOfMeasure.degree (α := α)) ∧
    ∀ a, Rs.getO g.coordinate_system.axes 0 = some a → base_angular_unit (α := α) (.Geographic g) = a.unit := by
  refine ⟨fun h => ?_, fun a h => ?_⟩
  · simp [base_angular_unit, EllipsoidalCS.axes', h, Rs.getO]
  · simp only [base_angular_unit, EllipsoidalCS.axes', h, Option.map_some, Option.getD_some]
    rfl

/-- The prime meridian is that of the datum when there is one, whatever the ensemble; with neither, there is none. -/
theorem m4_meridian (d : GeodeticReferenceFrame α) (e : Option (DatumEnsemble α)) :
    geodetic_meridian (α := α) (some d) e = some d.prime_meridian ∧ geodetic_meridian (α := α) none none = none := by
  constructor <;> rfl

/-- A parameter of a method that WKT 1 does not know keeps its own name. -/
theorem m4_wkt1_parameter (p : Parameter α) : wkt1_parameter_name (α := α) none p = some p.name := rfl

/-- Without a database there is no ESRI alias, and the ESRI name of a projected CRS is its name in ESRI letters. -/
theorem m4_esri_name (d : Identified α) (f : WktFormatter α) (h : f.db = none) :
    esri_projected_name (α := α) d f = ((esri_alias (α := α) d "projected_crs" f).getD
      (morph_name_to_esri (α := α) d.name)) := by
  simp only [esri_projected_name, esri_registered_name, h]
  cases esri_alias (α := α) d "projected_crs" f <;> rfl

/-- Two axes going east then north are always written in WKT 1. -/
theorem m4_east_north (a b : Axis α) (m : OperationMethod α) (ha : a.direction = "east") (hb : b.direction = "north") :
    writes_wkt1_axes (α := α) #[a, b] m = true := by
  simp [writes_wkt1_axes, Rs.idx, Axis.direction', ha, hb]

end ProjModel.M4Settings
