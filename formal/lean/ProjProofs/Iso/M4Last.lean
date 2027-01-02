import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s02
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.wkt.s16
import ProjModel.Gen.iso19111.wkt.niche.s03
import ProjModel.Gen.iso19111.wkt.niche.s06
import ProjModel.Gen.iso19111.wkt_import.s03

/-! # The dialect of a text, the directions of the axes, the names written -/

namespace ProjModel.M4Last

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

variable {α : Type} [Num α]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The directions of the standard. -/
def directions : List String := ["north", "northNorthEast", "northEast", "eastNorthEast", "east", "eastSouthEast",
  "southEast", "southSouthEast", "south", "southSouthWest", "southWest", "westSouthWest", "west", "westNorthWest",
  "northWest", "northNorthWest", "up", "down", "geocentricX", "geocentricY", "geocentricZ", "columnPositive",
  "columnNegative", "rowPositive", "rowNegative", "displayRight", "displayLeft", "displayUp", "displayDown", "forward",
  "aft", "port", "starboard", "clockwise", "counterClockwise", "towards", "awayFrom", "future", "past", "unspecified"]

/-- The direction read is always one of the standard. -/
theorem m4_direction_known (t d : String) (h : canonical_direction (α := α) t = some d) : d ∈ directions := by
  unfold canonical_direction at h
  simp only [Id.run, pure] at h
  split at h
  · rename_i e
    have m := Array.mem_of_find?_eq_some e
    simp only [Option.some.injEq] at h
    subst h
    simpa [directions] using m
  · repeat' split at h
    all_goals first
      | (cases h; done)
      | (simp only [Option.some.injEq] at h; subst h; simp [directions])

/-- Each direction of the standard is read as itself, so a direction written is read again. -/
theorem m4_direction_self : ∀ d ∈ directions, canonical_direction (α := ℝ) d = some d := by decide +kernel

/-- The capitals of WKT 1 are read. -/
theorem m4_direction_wkt1 : canonical_direction (α := ℝ) "NORTH" = some "north" ∧ canonical_direction (α := ℝ) "EAST" = some "east" ∧
    canonical_direction (α := ℝ) "UP" = some "up" ∧ canonical_direction (α := ℝ) "OTHER" = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A text that starts with `VERTCS`, after spaces, is one of ESRI. -/
theorem m4_dialect_vertcs (t : String)
    (h : ci_starts (α := α) (Rs.trimStartMatches t (Rs.pAny #[' ', '\t', '\r', '\n'])) "VERTCS" = true) :
    guess_dialect (α := α) t = .Wkt1Esri := by
  simp only [guess_dialect, Id.run, pure, h, ite_true]

/-- What the node says of an object goes to the object. -/
theorem m4_props_kept (q : Props α) :
    (Props.identified (α := α) q).name = q.name ∧ (Props.identified (α := α) q).identifiers = q.identifiers ∧
      (Props.identified (α := α) q).remarks = q.remarks ∧ (Props.identified (α := α) q).domains = q.domains ∧
      (Props.identified (α := α) q).deprecated = q.deprecated := by
  unfold Props.identified
  simp only [Id.run, pure]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An identifier alone, without a citation or an address, is the one `build_id` reads. -/
theorem m4_standalone_id (p : WktParser α) (n : WktNode)
    (h : ∀ c ∈ n.children, ci_eq (α := α) c.value "CITATION" = false ∧ ci_eq (α := α) c.value "URI" = false) :
    WktParser.build_standalone_id (α := α) p n = WktParser.build_id (α := α) p n n := by
  unfold WktParser.build_standalone_id
  simp only [bind, Except.bind]
  cases WktParser.build_id (α := α) p n n with
  | error e => rfl
  | ok r =>
    obtain ⟨i, q⟩ := r
    simp only [← Array.forIn_toList]
    have key : ∀ (l : List WktNode), (∀ c ∈ l, c ∈ n.children) → ∀ (f : WktNode → Identifier → Except FactoryError (ForInStep Identifier)),
        (∀ c ∈ n.children, ∀ j, f c j = .ok (.yield j)) → forIn l i f = .ok i := by
      intro l hl f hf
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.forIn_cons, hf a (hl a (by simp))]
        exact ih (fun c hc => hl c (by simp [hc]))
    rw [key _ (fun c hc => by simpa using hc) _ ?_]
    · rfl
    · intro c hc j
      simp only [h c hc, Bool.false_eq_true, ite_false]; rfl

/-- The two readings of the properties are the same one, with the name or without it, errors included. -/
theorem m4_properties (p : WktParser α) (n : WktNode) :
    WktParser.build_properties (α := α) p n = WktParser.properties (α := α) p n .Present ∧
    WktParser.build_properties_without_name (α := α) p n = WktParser.properties (α := α) p n .Absent := by
  constructor
  · unfold WktParser.build_properties
    dsimp only
    cases WktParser.properties (α := α) p n .Present <;> rfl
  · unfold WktParser.build_properties_without_name
    dsimp only
    cases WktParser.properties (α := α) p n .Absent <;> rfl

/-- A lenient reader warns, a strict one does not go on: the setting is the one `recover` looks at, and a database does not
change it. -/
theorem m4_reader_settings (p : WktParser α) (s : wkt.WktStrictness) (d : factory.DatabaseContext α) :
    ((WktParser.set_strictness (α := α) p s).1.strict = true ↔ s = .Strict) ∧
    (WktParser.attach_database (α := α) p d).1.strict = p.strict ∧ (WktParser.attach_database (α := α) p d).1.db = some d ∧
    (WktParser.set_strictness (α := α) p s).1.db = p.db := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [WktParser.set_strictness, Id.run, pure]

/-! ## The writer -/

/-- Without a database no alias of ESRI is found and no name is official. -/
theorem m4_no_alias (d : Identified α) (n t : String) (f : wkt.WktFormatter α) (h : f.db = none) :
    wkt.esri_alias (α := α) d t f = none ∧ wkt.esri_official_name (α := α) n t f = false := by
  constructor
  · simp only [wkt.esri_alias, h, bind, Option.bind]
  · simp [wkt.esri_official_name, h]

/-- The datum of WGS 84 has its own name for ESRI; for GDAL a datum without an identifier keeps its name when there is no
database, but for the long name of WGS 84. -/
theorem m4_datum_name (d : Identified α) (f : wkt.WktFormatter α) :
    (f.esri = true → d.name = "World Geodetic System 1984" → wkt.wkt1_datum_name (α := α) d f = "D_WGS_1984") ∧
    (f.esri = false → f.db = none → d.identifiers = #[] → d.name ≠ "World_Geodetic_System_1984" →
      wkt.wkt1_datum_name (α := α) d f = d.name) := by
  constructor
  · intro h k
    simp only [wkt.wkt1_datum_name, Id.run, pure, h, k, ite_true]
  · intro h k i w
    simp [wkt.wkt1_datum_name, Id.run, pure, h, k, i, w, Rs.getO]

/-- A spherical CRS and an engineering CRS are written in every edition: nothing refuses them. -/
theorem m4_always_written (i : Identified α) (d : Option (GeodeticReferenceFrame α)) (e : Option (DatumEnsemble α))
    (s : SphericalCS α) (c : EngineeringCRS α) (f : wkt.WktFormatter α) :
    (∃ g, wkt.export_spherical (α := α) i d e s f = .ok g) ∧ ∃ g, wkt.export_engineering (α := α) c f = .ok g := by
  constructor
  · unfold wkt.export_spherical
    simp only [pure, Except.pure]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  · unfold wkt.export_engineering
    simp only [pure, Except.pure]
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-- The mark of a deriving conversion is taken off after it. -/
theorem m4_deriving_mark (c : Conversion α) (f g : wkt.WktFormatter α)
    (h : wkt.niche.export_deriving_conversion (α := α) c f = .ok g) : g.use_deriving_conversion = false := by
  unfold wkt.niche.export_deriving_conversion at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  generalize wkt.export_conversion (α := α) c _ _ _ = r at h
  cases r with
  | error e => simp [Except.map] at h
  | ok r => simp only [Except.map, Except.ok.injEq] at h; subst h; rfl

/-- The vertical CRS seen in a derived one has its name and its identifiers, and its axis when it is vertical. -/
theorem m4_vertical_view (c : niche.DerivedCRS α) :
    (wkt.niche.vertical_view (α := α) c).identified = c.identified ∧
    ∀ v, c.coordinate_system = .Vertical v → (wkt.niche.vertical_view (α := α) c).coordinate_system.axis = v.axis := by
  unfold wkt.niche.vertical_view
  simp only [Id.run, pure, bind]
  constructor
  · repeat' split
    all_goals first | trivial | rfl
  · intro v h
    rw [h]
    repeat' split
    all_goals first | trivial | rfl

end ProjModel.M4Last
