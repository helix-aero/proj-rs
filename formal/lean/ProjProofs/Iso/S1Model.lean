import ProjProofs.Iso.N8Property
import ProjModel.Gen.iso19111.model.s12
import ProjModel.Gen.iso19111.geodetic_ops.s00

/-! # The objects of ISO 19111: what is put in them comes back -/

set_option linter.unusedVariables false

namespace ProjModel.S1Model

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.buildop LotC

variable {α : Type} [Num α]

/-- An axis is made of its four parts, and has neither meridian, nor bounds, nor meaning of a range. -/
theorem s1_axis_new (name abbreviation direction : String) (unit : UnitOfMeasure α) :
    Axis.new name abbreviation direction unit = ⟨name, abbreviation, direction, unit, none, none, none, none⟩ := rfl

/-- The name given to an operation between two CRS is made of their two names, the source first. -/
theorem s1_transformation_name (s t : String) :
    geodetic_ops.transformation_name (α := α) s t = "Transformation from " ++ s ++ " to " ++ t ∧
    geodetic_ops.transformation_name (α := α) "WGS 84" "NAD83" = "Transformation from WGS 84 to NAD83" := ⟨rfl, rfl⟩

/-- A measure gives back its value and its unit, and is nothing more than these two. -/
theorem s1_measure (v : α) (u : UnitOfMeasure α) (m : Measure α) :
    (Measure.new v u).value' = v ∧ (Measure.new v u).unit' = u ∧ Measure.new m.value' m.unit' = m := ⟨rfl, rfl, rfl⟩

/-- A version that is not empty comes back, an empty one leaves the version that was there; neither the version nor the other setters touch the URI,
and a new identifier has neither. -/
theorem s1_identifier (i : Identifier) (space code text : String) (citation : metadata.Citation) :
    (Identifier.new (α := α) space code).version' (α := α) = none ∧ (Identifier.new (α := α) space code).uri' (α := α) = none ∧
    (i.with_version (α := α) text).version' (α := α) = (if text.isEmpty = true then i.version else some text) ∧
    (i.with_version (α := α) text).uri' (α := α) = i.uri ∧ (i.with_code_space (α := α) text).uri' (α := α) = i.uri ∧
    (i.with_description (α := α) text).uri' (α := α) = i.uri ∧ (i.with_authority (α := α) citation).uri' (α := α) = i.uri ∧
    (i.with_code_space (α := α) text).version' (α := α) = i.version ∧ (i.with_description (α := α) text).version' (α := α) = i.version := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold Identifier.with_version
    by_cases h : text.isEmpty = true
    · rw [ite_eq_right (not_not_intro h), ite_eq_left h]; rfl
    · rw [ite_eq_left h, ite_eq_right h]; rfl
  · unfold Identifier.with_version
    by_cases h : text.isEmpty = true
    · rw [ite_eq_right (not_not_intro h)]; rfl
    · rw [ite_eq_left h]; rfl

/-- The three parts of an area that are not its box come back as they were put; a domain made from a box has none of them, and a scope
added to a domain keeps them. -/
theorem s1_domain (d : ObjectDomain α) (area : Option String) (v : Option (VerticalExtent α)) (t : Option TemporalExtent) (b : BoundingBox α)
    (scope : String) :
    ({ d with area := area, vertical := v, temporal := t } : ObjectDomain α).area' = area ∧
    ({ d with area := area, vertical := v, temporal := t } : ObjectDomain α).vertical_extent = v ∧
    ({ d with area := area, vertical := v, temporal := t } : ObjectDomain α).temporal_extent = t ∧
    (ObjectDomain.from_bounding_box b).area' = none ∧ (ObjectDomain.from_bounding_box b).vertical_extent = none ∧
    (ObjectDomain.from_bounding_box b).temporal_extent = none ∧ (d.with_scope scope).area' = d.area ∧
    (d.with_scope scope).vertical_extent = d.vertical ∧ (d.with_scope scope).temporal_extent = d.temporal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A period gives back its two ends as they were written, and is nothing more than these two; they are not compared. -/
theorem s1_temporal (a b : String) (t : TemporalExtent) :
    TemporalExtent.start' (α := α) ⟨a, b⟩ = a ∧ TemporalExtent.stop' (α := α) ⟨a, b⟩ = b ∧
    (⟨t.start' (α := α), t.stop' (α := α)⟩ : TemporalExtent) = t := ⟨rfl, rfl, rfl⟩

/-- A method gives back its name and its parameters; its code is empty until one is given, and giving one changes neither. -/
theorem s1_method (name space code : String) (p : Array (OperationParameter α)) (m : OperationMethod α) :
    (OperationMethod.create name p).name' = name ∧ (OperationMethod.create name p).parameters' = p ∧
    (OperationMethod.create name p).code' = "" ∧ (OperationMethod.create name p).code_space' = "" ∧
    (m.with_identifier space code).code' = code ∧ (m.with_identifier space code).code_space' = space ∧
    (m.with_identifier space code).name' = m.name ∧ (m.with_identifier space code).parameters' = m.parameters :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A parameter made from properties: its name is the one of the `name` property, and empty without it; its identifiers, aliases, remarks and
deprecation come from their own property, and are empty, or false, without it; it has nothing else, and any other property is not looked at. -/
theorem s1_parameter_from_properties (m : property.PropertyMap) (p : OperationParameter α)
    (h : OperationParameter.create_from_properties m = .ok p) :
    N8Property.Read (α := α) m (property.NAME_KEY (α := α)) "" p.identified.name (fun v x => v = .Text x) ∧
    N8Property.Read (α := α) m (property.IDENTIFIERS_KEY (α := α)) #[] p.identified.identifiers
      (fun v x => (∃ y, v = .Identifier y ∧ x = #[y]) ∨ v = .Array (x.map .Identifier)) ∧
    N8Property.Read (α := α) m (property.ALIAS_KEY (α := α)) #[] p.identified.aliases
      (fun v x => (∃ y, v = .Text y ∧ x = #[y]) ∨ v = .Array (x.map .Text)) ∧
    N8Property.Read (α := α) m (property.REMARKS_KEY (α := α)) "" p.identified.remarks (fun v x => v = .Text x) ∧
    N8Property.Read (α := α) m (property.DEPRECATED_KEY (α := α)) false p.identified.deprecated (fun v x => v = .Bool x) ∧
    p.identified = { (Identified.named "" : Identified α) with
      name := p.identified.name, identifiers := p.identified.identifiers, aliases := p.identified.aliases,
      remarks := p.identified.remarks, deprecated := p.identified.deprecated } := by
  unfold OperationParameter.create_from_properties at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases h
  exact N8Property.n8_set_identified_properties _ _ _ hr

/-- The parameter is refused exactly when one of the five properties is, with the same refusal. -/
theorem s1_parameter_refused (m : property.PropertyMap) (e : property.InvalidValueTypeError) :
    OperationParameter.create_from_properties (α := α) m = .error e
      ↔ property.set_identified_properties (Identified.named (α := α) "") m = .error e := by
  unfold OperationParameter.create_from_properties
  cases h : property.set_identified_properties (Identified.named (α := α) "") m with
  | error e' => simp only [h, except_bind_error, Except.error.injEq]
  | ok r => simp only [h, except_bind_ok, except_pure, reduceCtorEq]

/-- The axes of an ordinal and of a spherical system are those given, whatever their number, read from the system itself or through the general type. -/
theorem s1_axes (a : Array (Axis α)) (i : Identified α) :
    (OrdinalCS.create a).axes' = a ∧ CoordinateSystem.axes (.Ordinal (OrdinalCS.create a)) = a ∧ (OrdinalCS.create a).identified = Identified.named "" ∧
    SphericalCS.axes' ⟨i, a⟩ = a ∧ CoordinateSystem.axes (.Spherical ⟨i, a⟩) = a := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The name and the codes of a coordinate system are those of the system it holds, for the eight kinds. -/
theorem s1_system_identified (e : EllipsoidalCS α) (c a : CartesianCS α) (v : VerticalCS α) (s : SphericalCS α) (o : OrdinalCS α)
    (t : niche.TemporalCS α) (p : niche.ParametricCS α) :
    CoordinateSystem.identified (.Ellipsoidal e) = e.identified ∧ CoordinateSystem.identified (.Cartesian c) = c.identified ∧
    CoordinateSystem.identified (.Vertical v) = v.identified ∧ CoordinateSystem.identified (.Spherical s) = s.identified ∧
    CoordinateSystem.identified (.Ordinal o) = o.identified ∧ CoordinateSystem.identified (.Affine a) = a.identified ∧
    CoordinateSystem.identified (.Temporal t) = t.identified ∧ CoordinateSystem.identified (.Parametric p) = p.identified :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The areas of a CRS: none in a CRS just made; for a geographic one, those put by `with_domains`, all and in their order; an identifier added
changes none of them. -/
theorem s1_crs_domains (g : GeographicCRS α) (v : VerticalCRS α) (c : CompoundCRS α) (d : Array (ObjectDomain α)) (space code name : String)
    (frame : VerticalReferenceFrame α) (cs : VerticalCS α) :
    (g.with_domains d).domains = d ∧ (g.with_identifier space code).domains = g.domains ∧ (VerticalCRS.create name frame cs).domains = #[] ∧
    (v.with_identifier space code).domains = v.domains ∧ (c.with_identifier space code).domains = c.domains ∧
    (∀ parts r, CompoundCRS.create name parts = .ok r → CompoundCRS.domains (α := α) r = #[]) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun parts r h => ?_⟩
  unfold CompoundCRS.create at h
  by_cases h1 : (Int.ofNat parts.size) < 2
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  dsimp only at h
  by_cases h2 : Int.ofNat (parts.filter (fun crs => Crs.is_horizontal crs)).size > 1
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  split at h
  · cases h
  · cases h; rfl

/-- The areas and the date of a datum: none in a datum just made, and an identifier or an anchor added leaves them. -/
theorem s1_datum_domains (name space code anchor : String) (v : VerticalReferenceFrame α) (e : EngineeringDatum α) :
    (VerticalReferenceFrame.named (α := α) name).domains = #[] ∧ (VerticalReferenceFrame.named (α := α) name).publication_date = none ∧
    (v.with_identifier space code).domains = v.domains ∧ (v.with_identifier space code).publication_date = v.publication_date ∧
    (EngineeringDatum.create (α := α) name).domains = #[] ∧ (e.with_anchor anchor).domains = e.domains ∧
    v.domains = v.identified.domains ∧ v.publication_date = v.identified.publication_date ∧ e.domains = e.identified.domains :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An ensemble that is accepted has at least two members; it gives back its name, its members in their order and its accuracy as they were given,
and has no code and no area. -/
theorem s1_ensemble (name : String) (members : Array (Datum α)) (accuracy : α) (e : DatumEnsemble α)
    (h : DatumEnsemble.create name members accuracy = .ok e) :
    2 ≤ members.size ∧ e.name = name ∧ e.members' = members ∧ e.positional_accuracy = accuracy ∧ e.identifiers = #[] ∧ e.domains = #[] := by
  unfold DatumEnsemble.create at h
  by_cases two : Int.ofNat members.size < 2
  · rw [ite_eq_left two] at h; cases h
  rw [ite_eq_right two] at h
  dsimp only at h
  refine ⟨by simp at two; omega, ?_⟩
  split at h
  · cases h
  · split at h
    · obtain ⟨u, _, h⟩ := bind_eq_ok h
      cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The identifiers an operation gets from its properties: one when the code space and the code are both given and not empty, else none. -/
def s1_ids (p : OpProps) : Array Identifier :=
  match p.code_space, p.code with
  | some space, some code => if space.isEmpty = false ∧ code.isEmpty = false then #[Identifier.new (α := α) space code] else #[]
  | _, _ => #[]

theorem s1_identified_from (p : OpProps) (default_name : String) :
    (identified_from (α := α) p default_name).name = p.name.getD default_name ∧
    (identified_from (α := α) p default_name).identifiers = s1_ids (α := α) p := by
  unfold identified_from s1_ids
  obtain ⟨n, s, c, r⟩ := p
  rcases s with _ | s <;> rcases c with _ | c <;> try exact ⟨rfl, rfl⟩
  unfold Identified.with_id
  cases h : s.isEmpty <;> cases k : c.isEmpty <;> simp [h, k, Id.run, Identified.named, pure]

/-- A conversion is accepted exactly when it has as many values as parameters; its name is the one given, else empty, and its identifier the one given. -/
theorem s1_conversion (p : OpProps) (method : String) (ps : Array (OperationParameter α)) (vs : Array (ParameterValue α)) :
    ((∃ c, Conversion.create p method ps vs = .ok c) ↔ ps.size = vs.size) ∧
    (∀ c, Conversion.create p method ps vs = .ok c → c.name = p.name.getD "" ∧ c.identifiers = s1_ids (α := α) p) := by
  unfold Conversion.create
  by_cases h : ps.size = vs.size
  · rw [ite_eq_right (by simpa using h)]
    refine ⟨iff_of_true ⟨_, rfl⟩ h, fun c hc => ?_⟩
    cases hc
    exact s1_identified_from p ""
  · rw [ite_eq_left (by simpa using h)]
    exact ⟨iff_of_false (fun ⟨c, hc⟩ => by cases hc) h, fun c hc => by cases hc⟩

/-- The same for a transformation, whose method may also be given whole. -/
theorem s1_transformation (p : OpProps) (s t : Crs α) (i : Option (Crs α)) (method : String) (ps : Array (OperationParameter α))
    (vs : Array (ParameterValue α)) (a : Option α) :
    ((∃ c, Transformation.create p s t i method ps vs a = .ok c) ↔ ps.size = vs.size) ∧
    (∀ c, Transformation.create p s t i method ps vs a = .ok c → c.name = p.name.getD "" ∧ c.identifiers = s1_ids (α := α) p) := by
  unfold Transformation.create Transformation.create_shared
  by_cases h : ps.size = vs.size
  · rw [ite_eq_right (by simpa using h)]
    refine ⟨iff_of_true ⟨_, rfl⟩ h, fun c hc => ?_⟩
    cases hc
    exact s1_identified_from p ""
  · rw [ite_eq_left (by simpa using h)]
    exact ⟨iff_of_false (fun ⟨c, hc⟩ => by cases hc) h, fun c hc => by cases hc⟩

/-- A chain of operations that is accepted has at least two steps, and gives back: the steps, in their order and none reversed; the source of the
first and the target of the last; the accuracy given; its name, or the names of the steps joined with ` + ` when it is missing or empty; the
identifier given; the interpolation CRS its steps agree on; and no version. -/
theorem s1_concatenated (p : OpProps) (steps : Array (CoordinateOperation α)) (a : Option α) (c : ConcatenatedOperation α)
    (h : ConcatenatedOperation.create p steps a = .ok c) :
    2 ≤ steps.size ∧ c.steps' = steps.map (fun s => ⟨s, false⟩) ∧ c.source_crs = steps[0]?.bind CoordinateOperation.source_crs ∧
    c.target_crs = steps.back?.bind CoordinateOperation.target_crs ∧ c.accuracy' = a ∧
    c.name = (match p.name with
      | some n => if n.isEmpty = true then Rs.join (steps.map CoordinateOperation.name) " + " else n
      | none => Rs.join (steps.map CoordinateOperation.name) " + ") ∧
    c.identifiers = s1_ids (α := α) p ∧ c.interpolation_crs = concatenation_interpolation steps ∧ c.version' = none := by
  unfold ConcatenatedOperation.create at h
  by_cases two : Int.ofNat steps.size < 2
  · rw [ite_eq_left two] at h; cases h
  rw [ite_eq_right two] at h
  obtain ⟨u, _, h⟩ := bind_eq_ok h
  have ids := s1_identified_from (α := α) p (Rs.join (steps.map CoordinateOperation.name) " + ")
  dsimp only at h
  have none_of (o : Option String) : p.name = o → c.name = (match o with
      | some n => if n.isEmpty = true then Rs.join (steps.map CoordinateOperation.name) " + " else n
      | none => Rs.join (steps.map CoordinateOperation.name) " + ") := by
    intro k
    rcases o with _ | n
    · rw [k] at h
      cases h; rfl
    · by_cases e : n.isEmpty = true
      · rw [k, ite_eq_left (by simpa using e)] at h
        cases h
        exact (ite_eq_left e).symm
      · rw [k, ite_eq_right (by simpa using e)] at h
        cases h
        refine Eq.trans ?_ (ite_eq_right e).symm
        exact ids.1.trans (by rw [k]; rfl)
  have rest : c.steps' = steps.map (fun s => ⟨s, false⟩) ∧ c.source_crs = steps[0]?.bind CoordinateOperation.source_crs ∧
      c.target_crs = steps.back?.bind CoordinateOperation.target_crs ∧ c.accuracy' = a ∧ c.identifiers = s1_ids (α := α) p ∧
      c.interpolation_crs = concatenation_interpolation steps ∧ c.version' = none := by
    split at h <;> cases h <;>
      exact ⟨rfl, Option.map_id' .., Option.map_id' .., rfl, ids.2, Option.map_id' .., rfl⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rest
  exact ⟨by simp at two; omega, r1, r2, r3, r4, none_of _ rfl, r5, r6, r7⟩

end ProjModel.S1Model
