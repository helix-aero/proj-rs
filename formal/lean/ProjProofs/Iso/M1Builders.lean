import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

/-! # `iso19111::model`: what the constructors and the `with_` methods keep -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.model

open LotC

/-- An identifier is added at the end when both its parts are written; otherwise nothing changes. -/
theorem m1_with_id (i : Identified ℝ) (space code : String) :
    (space ≠ "" ∧ code ≠ "" → i.with_id space code = { i with identifiers := i.identifiers.push (Identifier.new (α := ℝ) space code) }) ∧
    (space = "" ∨ code = "" → i.with_id space code = i) := by
  unfold Identified.with_id
  constructor
  · rintro ⟨h, k⟩
    simp [h, k]
  · rintro (rfl | rfl) <;> simp

/-- A fresh object has its name and nothing else: no identifier, alias, remark or domain, and it is not deprecated. -/
theorem m1_named (n : String) : (Identified.named (α := ℝ) n).name = n ∧ (Identified.named (α := ℝ) n).identifiers = #[] ∧
    (Identified.named (α := ℝ) n).aliases = #[] ∧ (Identified.named (α := ℝ) n).remarks = "" ∧ (Identified.named (α := ℝ) n).domains = #[] ∧
    (Identified.named (α := ℝ) n).deprecated = false ∧ (Identified.default' (α := ℝ)) = Identified.named "" := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An empty version is not recorded; any other is, and the rest of the identifier is kept. -/
theorem m1_identifier_version (i : Identifier) (v : String) :
    i.with_version (α := ℝ) "" = i ∧ (v ≠ "" → i.with_version (α := ℝ) v = { i with version := some v }) := by
  unfold Identifier.with_version
  constructor
  · simp
  · intro h; simp [h]

/-- The authority given is read back, and is the title of the citation; the code is kept. -/
theorem m1_identifier_authority (i : Identifier) (c : Gen.iso19111.metadata.Citation) :
    (i.with_authority (α := ℝ) c).authority (α := ℝ) = c.title.map (Gen.iso19111.metadata.Citation.new (α := ℝ)) ∧
    (i.with_authority (α := ℝ) c).code = i.code ∧ (i.with_authority (α := ℝ) c).code_space = i.code_space := ⟨rfl, rfl, rfl⟩

/-- The setters of an identifier commute and touch neither its code nor each other. -/
theorem m1_identifier_setters (i : Identifier) (s d : String) :
    (i.with_code_space (α := ℝ) s).with_description (α := ℝ) d = (i.with_description (α := ℝ) d).with_code_space (α := ℝ) s ∧
    ((i.with_code_space (α := ℝ) s).with_description (α := ℝ) d).code' (α := ℝ) = i.code ∧
    ((i.with_code_space (α := ℝ) s).with_description (α := ℝ) d).code_space' (α := ℝ) = s ∧
    ((i.with_code_space (α := ℝ) s).with_description (α := ℝ) d).description' (α := ℝ) = some d ∧
    (Identifier.create (α := ℝ) s).with_code_space (α := ℝ) d = Identifier.new (α := ℝ) d s := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An operation parameter gives back what it was given; its alias is the first one, or nothing written. -/
theorem m1_parameter_setters (p : OperationParameter ℝ) (n r a b : String) (i : Identifier) :
    (OperationParameter.create (α := ℝ) n).name = n ∧ (OperationParameter.create (α := ℝ) n).alias = "" ∧
    (OperationParameter.create (α := ℝ) n).is_deprecated = false ∧
    ((OperationParameter.create (α := ℝ) n).with_alias a).alias = a ∧
    (((OperationParameter.create (α := ℝ) n).with_alias a).with_alias b).alias = a ∧
    (p.with_alias a).aliases = p.aliases.push a ∧ (p.with_remarks r).remarks = r ∧ p.with_deprecated.is_deprecated = true ∧
    (p.with_identifier_object i).identifiers = p.identifiers.push i ∧
    ((p.with_remarks r).with_deprecated).name = p.name := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> rfl

/-- The identifier of a parameter with an empty part is dropped, not refused. -/
theorem m1_parameter_identifier (p : OperationParameter ℝ) (space code : String) :
    (space ≠ "" ∧ code ≠ "" → (p.with_identifier space code).identifiers = p.identifiers.push (Identifier.new (α := ℝ) space code)) ∧
    (space = "" ∨ code = "" → p.with_identifier space code = p) := by
  have := m1_with_id p.identified space code
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show (p.identified.with_id space code).identifiers = _
    rw [this.1 h]; rfl
  · show OperationParameter.mk (p.identified.with_id space code) = p
    rw [this.2 h]; cases p; rfl

/-- A method has an identifier exactly when it has a code. -/
theorem m1_method_identifiers (m : OperationMethod ℝ) (n space code : String) (p : Array (OperationParameter ℝ)) :
    (m.identifiers = #[] ↔ m.code = "") ∧ (OperationMethod.create n p).identifiers = #[] ∧
    (code ≠ "" → (m.with_identifier space code).identifiers = #[Identifier.new (α := ℝ) space code]) ∧
    (OperationMethod.create n p).with_identifier space code = { OperationMethod.named_code (α := ℝ) n space code with parameters := p } := by
  refine ⟨?_, rfl, fun h => ?_, rfl⟩
  · unfold OperationMethod.identifiers
    by_cases h : m.code = "" <;> simp [h]
  · simp [OperationMethod.identifiers, OperationMethod.with_identifier, h]

/-- The name of an inverted method can be read back: the parameters and the code are those of the method. -/
theorem m1_method_inverse_of (m : OperationMethod ℝ) : m.inverse_of.name = "Inverse of " ++ m.name ∧
    m.inverse_of.code_space = "INVERSE(" ++ m.code_space ++ ")" ∧ m.inverse_of.code = m.code ∧ m.inverse_of.parameters = m.parameters :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem strip_append (p t : String) : Rs.stripPrefix (p ++ t) (Rs.pStr p) = some t := by
  have : p.toList.isPrefixOf (p.toList ++ t.toList) = true := by simp
  simp [Rs.stripPrefix, Rs.pStr, this, ← String.length_toList, List.drop_left']

/-- The PROJ string put in a method is read back unchanged. -/
theorem m1_proj_based_round_trip (t : String) : (OperationMethod.proj_based (α := ℝ) t).proj_based_text = some t := by
  unfold OperationMethod.proj_based_text OperationMethod.proj_based OperationMethod.create
  simp only [strip_append]
  rfl

/-- A geoid model gives back its accuracy, identifiers and interpolation system, whatever the order they were given in. -/
theorem m1_geoid_model (n s c : String) (a : ℝ) (g : GeographicCRS ℝ) :
    let m := (((GeoidModel.create (α := ℝ) n).with_accuracy a).with_identifier s c).with_interpolation_crs g
    m.name' = n ∧ m.accuracy' = some a ∧ m.identifiers' = #[Identifier.new (α := ℝ) s c] ∧ m.interpolation_crs = some (.Geographic g) ∧
      m = (((GeoidModel.create (α := ℝ) n).with_interpolation_crs g).with_identifier s c).with_accuracy a := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A frame built then given its anchor, epoch and model keeps its ellipsoid and prime meridian, and gives each back. -/
theorem m1_geodetic_frame (n a m : String) (e : Ellipsoid ℝ) (p : PrimeMeridian ℝ) (t u : ℝ) :
    let f := (((GeodeticReferenceFrame.create n e p).with_anchor a).with_anchor_epoch t).with_frame_epoch u |>.with_deformation_model m
    f.name = n ∧ f.ellipsoid' = e ∧ f.prime_meridian' = p ∧ f.anchor = some a ∧ f.anchor_epoch = some t ∧
      f.frame_reference_epoch = some u ∧ f.deformation_model' = some m ∧ f.identifiers = #[] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The dynamic constructor makes the same frame, with its epoch always set; anchor and model are there exactly when given. -/
theorem m1_dynamic_frame (n : String) (e : Ellipsoid ℝ) (a m : Option String) (p : PrimeMeridian ℝ) (t : ℝ) :
    let f := GeodeticReferenceFrame.from_DynamicGeodeticReferenceFrame (DynamicGeodeticReferenceFrame.create n e a p t m)
    f.name = n ∧ f.ellipsoid' = e ∧ f.prime_meridian' = p ∧ f.frame_reference_epoch = some t ∧ f.anchor = a ∧ f.deformation_model' = m := by
  cases a <;> cases m <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same for a vertical frame, which also has a way of being realized. -/
theorem m1_vertical_datum (n a m s c : String) (t u : ℝ) (r : RealizationMethod) :
    let f := ((((((VerticalReferenceFrame.named (α := ℝ) n).with_anchor a).with_anchor_epoch t).with_frame_epoch u).with_deformation_model m).with_realization_method r).with_identifier s c
    f.name = n ∧ f.anchor = some a ∧ f.anchor_epoch = some t ∧ f.frame_reference_epoch = some u ∧ f.deformation_model' = some m ∧
      f.realization_method' = some r ∧ f.identifiers = #[Identifier.new (α := ℝ) s c] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An engineering datum gives back its anchor under both names of the method, and its name. -/
theorem m1_engineering_datum (n a : String) : ((EngineeringDatum.create (α := ℝ) n).with_anchor a).name = n ∧
    ((EngineeringDatum.create (α := ℝ) n).with_anchor a).anchor = some a ∧
    ((EngineeringDatum.create (α := ℝ) n).with_anchor a).anchor_definition = some a ∧ (EngineeringDatum.create (α := ℝ) n).anchor = none ∧
    (EngineeringDatum.create (α := ℝ) n).anchor_epoch = none ∧ (EngineeringDatum.create (α := ℝ) n).publication_date = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An axis given a meridian keeps all the rest. -/
theorem m1_axis (n a d : String) (u : UnitOfMeasure ℝ) (m : Meridian ℝ) :
    let x := (Axis.create n a d u).with_meridian m
    x.name' = n ∧ x.abbreviation' = a ∧ x.direction' = d ∧ x.unit' = u ∧ x.meridian' = some m ∧ x.minimum_value = none ∧
      x.maximum_value = none ∧ x.range_meaning' = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A box put in a domain comes back whole; the scope given after does not disturb it. -/
theorem m1_domain_box (b : BoundingBox ℝ) (s : String) : (ObjectDomain.from_bounding_box b).bounding_box = some b ∧
    ((ObjectDomain.from_bounding_box b).with_scope s).bounding_box = some b ∧ ((ObjectDomain.from_bounding_box b).with_scope s).scope' = some s ∧
    (ObjectDomain.from_bounding_box b).description = none := ⟨rfl, rfl, rfl, rfl⟩

/-- A domain has a box exactly when it has its four sides. -/
theorem m1_domain_box_iff (d : ObjectDomain ℝ) : d.bounding_box.isSome = true ↔
    d.west.isSome = true ∧ d.south.isSome = true ∧ d.east.isSome = true ∧ d.north.isSome = true := by
  unfold ObjectDomain.bounding_box
  cases d.west <;> cases d.south <;> cases d.east <;> cases d.north <;> simp

/-- The four sides are read under the names of ISO 19115. -/
theorem m1_domain_sides (d : ObjectDomain ℝ) (b : BoundingBox ℝ) (h : d.bounding_box = some b) :
    d.west_bound_longitude = some b.west_bound_longitude ∧ d.east_bound_longitude = some b.east_bound_longitude ∧
    d.south_bound_latitude = some b.south_bound_latitude ∧ d.north_bound_latitude = some b.north_bound_latitude := by
  unfold ObjectDomain.bounding_box at h
  unfold ObjectDomain.west_bound_longitude ObjectDomain.east_bound_longitude ObjectDomain.south_bound_latitude ObjectDomain.north_bound_latitude
  cases hw : d.west <;> cases hs : d.south <;> cases he : d.east <;> cases hn : d.north <;> simp [hw, hs, he, hn] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.model
