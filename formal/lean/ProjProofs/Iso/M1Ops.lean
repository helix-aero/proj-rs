import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s05

/-! # `iso19111::model`: the constructors of systems and operations give back what they are given -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.model

open LotC

/-- A transformation is built exactly when there are as many values as parameters. -/
theorem m1_transformation_accepts (p : buildop.OpProps) (a b : Crs ℝ) (i : Option (Crs ℝ)) (m : String) (q : Array (OperationParameter ℝ))
    (v : Array (ParameterValue ℝ)) (x : Option ℝ) : (∃ t, Transformation.create p a b i m q v x = .ok t) ↔ q.size = v.size := by
  unfold Transformation.create Transformation.create_shared
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  by_cases h : q.size = v.size
  · rw [if_neg (by simp [h])]; exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · rw [if_pos (by simp only [Int.ofNat_eq_natCast]; omega)]
    exact ⟨fun ⟨_, k⟩ => by (cases k), fun k => absurd k h⟩

/-- It then has the two systems, interpolation, accuracy and method name it was given, one parameter for each value, and moves no point in time. -/
theorem m1_transformation_fields (p : buildop.OpProps) (a b : Crs ℝ) (i : Option (Crs ℝ)) (m : String) (q : Array (OperationParameter ℝ))
    (v : Array (ParameterValue ℝ)) (x : Option ℝ) (t : Transformation ℝ) (h : Transformation.create p a b i m q v x = .ok t) :
    t.source_crs = some a ∧ t.target_crs = some b ∧ t.interpolation_crs = i ∧ t.accuracy' = x ∧ t.method'.name' = m ∧
      t.parameters'.size = v.size ∧ t.is_point_motion = false ∧ t.version' = none := by
  have hs := (m1_transformation_accepts p a b i m q v x).mp ⟨t, h⟩
  unfold Transformation.create Transformation.create_shared at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  rw [if_neg (by simp [hs])] at h
  cases h
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
  · cases i <;> rfl
  · simp [Transformation.parameters', hs]

/-- Each parameter keeps the name of its definition and its value, in order. -/
theorem m1_transformation_parameters (p : buildop.OpProps) (a b : Crs ℝ) (i : Option (Crs ℝ)) (m : String) (q : Array (OperationParameter ℝ))
    (v : Array (ParameterValue ℝ)) (x : Option ℝ) (t : Transformation ℝ) (h : Transformation.create p a b i m q v x = .ok t)
    (k : ℕ) (hq : k < q.size) (hv : k < v.size) (ht : k < t.parameters'.size) :
    t.parameters'[k].name' = q[k].name ∧ t.parameters'[k].value' = v[k] := by
  have hs := (m1_transformation_accepts p a b i m q v x).mp ⟨t, h⟩
  unfold Transformation.create Transformation.create_shared at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  rw [if_neg (by simp [hs])] at h
  cases h
  simp only [Transformation.parameters', Array.getElem_map, Array.getElem_zip]
  exact ⟨rfl, rfl⟩

/-- A conversion is built under the same condition; it has no system until it is given its two ends. -/
theorem m1_conversion (p : buildop.OpProps) (m : String) (q : Array (OperationParameter ℝ)) (v : Array (ParameterValue ℝ)) :
    ((∃ c, Conversion.create p m q v = .ok c) ↔ q.size = v.size) ∧
    ∀ c, Conversion.create p m q v = .ok c → c.source_crs = none ∧ c.target_crs = none ∧ c.interpolation_crs = none ∧ c.version' = none ∧
      c.method'.name' = m ∧ c.method'.parameters' = q ∧ c.parameters'.size = v.size := by
  unfold Conversion.create
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  by_cases h : q.size = v.size
  · rw [if_neg (by simp [h])]
    refine ⟨⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩, fun c k => ?_⟩
    cases k
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [Conversion.parameters', h]⟩
  · rw [if_pos (by simp only [Int.ofNat_eq_natCast]; omega)]
    exact ⟨⟨fun ⟨_, k⟩ => by (cases k), fun k => absurd k h⟩, fun c k => by cases k⟩

/-- The two ends given to a conversion are there, and its name, method and parameters are kept. -/
theorem m1_with_endpoints (c : Conversion ℝ) (a b : Crs ℝ) : (c.with_endpoints a b).source_crs = some a.share ∧ (c.with_endpoints a b).target_crs = some b.share ∧
    (c.with_endpoints a b).name = c.name ∧ (c.with_endpoints a b).method' = c.method' ∧ (c.with_endpoints a b).parameters' = c.parameters' ∧
    (c.with_endpoints a b).identifiers = c.identifiers := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A step played backwards gives the inverse operation, a step played forwards the operation itself. -/
theorem m1_oriented (s : ConcatenatedStep ℝ) : (s.is_reverse = true → s.oriented_operation = s.operation'.inverse) ∧
    (s.is_reverse = false → s.oriented_operation = s.operation') := by
  unfold ConcatenatedStep.oriented_operation ConcatenatedStep.is_reverse
  exact ⟨fun h => by rw [if_pos h]; rfl, fun h => by rw [if_neg (by rw [h]; decide)]; rfl⟩

/-- The accuracy of a chain is written as in its source when it has a text, from its number otherwise, and not at all without either. -/
theorem m1_concatenated_accuracy (k : ConcatenatedOperation ℝ) (s : String) (x : ℝ) :
    (k.accuracy_text = some s → k.accuracy_text' = some s) ∧
    (k.accuracy_text = none → k.accuracy = some x → k.accuracy_text' = some (wkt.format_g x 15)) ∧
    (k.accuracy_text = none → k.accuracy = none → k.accuracy_text' = none) := by
  unfold ConcatenatedOperation.accuracy_text'
  refine ⟨fun h => ?_, fun h j => ?_, fun h j => ?_⟩ <;> simp [h] <;> simp [j]

/-- A bound system takes the name of its source, and keeps its source, target and transformation. -/
theorem m1_bound_create (a b : Crs ℝ) (t : CoordinateOperation ℝ) : (BoundCRS.create a b t).name = a.name ∧ (BoundCRS.create a b t).source_crs = a ∧
    (BoundCRS.create a b t).target_crs = b ∧ (BoundCRS.create a b t).transformation' = t := ⟨rfl, rfl, rfl, rfl⟩

/-- A projected system keeps its base, conversion and axes, and starts without identifier nor domain. -/
theorem m1_projected_create (n : String) (g : GeodeticCRS ℝ) (c : Conversion ℝ) (s : CartesianCS ℝ) :
    (ProjectedCRS.create n g c s).name = n ∧ (ProjectedCRS.create n g c s).base_crs = g ∧ (ProjectedCRS.create n g c s).deriving_conversion = c ∧
    (ProjectedCRS.create n g c s).coordinate_system' = s ∧ (ProjectedCRS.create n g c s).identifiers = #[] ∧ (ProjectedCRS.create n g c s).domains = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same for a system derived from a projected one, where the base is that projected system. -/
theorem m1_derived_projected_create (n : String) (p : ProjectedCRS ℝ) (c : Conversion ℝ) (s : CoordinateSystem ℝ) :
    (DerivedProjectedCRS.create n p c s).name = n ∧ (DerivedProjectedCRS.create n p c s).base_crs = p ∧
    (DerivedProjectedCRS.create n p c s).deriving_conversion = c ∧ (DerivedProjectedCRS.create n p c s).coordinate_system' = s := ⟨rfl, rfl, rfl, rfl⟩

/-- A vertical system on one datum has that datum, no ensemble and no geoid model. -/
theorem m1_vertical_create (n : String) (f : VerticalReferenceFrame ℝ) (s : VerticalCS ℝ) :
    (VerticalCRS.create n f s).name = n ∧ (VerticalCRS.create n f s).datum' = some f ∧ (VerticalCRS.create n f s).datum_ensemble = none ∧
    (VerticalCRS.create n f s).coordinate_system' = s ∧ (VerticalCRS.create n f s).geoid_models' = #[] ∧ (VerticalCRS.create n f s).identifiers = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An engineering system keeps its datum and its axes, of any kind. -/
theorem m1_engineering_create (n : String) (d : EngineeringDatum ℝ) (s : CoordinateSystem ℝ) :
    (EngineeringCRS.create n d s).name = n ∧ (EngineeringCRS.create n d s).datum' = d ∧ (EngineeringCRS.create n d s).coordinate_system' = s ∧
    (EngineeringCRS.create n d s).identifiers = #[] ∧ (EngineeringCRS.create n d s).domains = #[] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A compound system that is accepted has the components given, at least two, and their names joined by ` + ` when it is given none. -/
theorem m1_compound_create (n : String) (l : Array (Crs ℝ)) (c : CompoundCRS ℝ) (h : CompoundCRS.create n l = .ok c) :
    c.components' = l ∧ 2 ≤ l.size ∧ (n ≠ "" → c.name = n) ∧ (n = "" → c.name = Rs.join (l.map Crs.name) " + ") ∧ c.identifiers = #[] := by
  unfold CompoundCRS.create at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  split at h
  · cases h
  cases h
  refine ⟨rfl, by simp only [Int.ofNat_eq_natCast] at h2; omega, fun k => ?_, fun k => ?_, rfl⟩
  · show (if n.isEmpty = true then _ else n) = n
    rw [if_neg (by simpa using k)]
  · subst k; rfl

/-- The parameter of an operation and its value are given back. -/
theorem m1_parameter_value_pair (p : OperationParameter ℝ) (v : ParameterValue ℝ) (n s c : String) :
    (OperationParameterValue.create p v).parameter' = p ∧ (OperationParameterValue.create p v).value' = v ∧
    (Parameter.mk n s c v).name' = n ∧ (Parameter.mk n s c v).code_space' = s ∧ (Parameter.mk n s c v).code' = c := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The four sides of a box are read as they were given, in the order west, south, east, north. -/
theorem m1_bounding_box (w s e n : ℝ) : (BoundingBox.new w s e n).west_bound_longitude = w ∧ (BoundingBox.new w s e n).south_bound_latitude = s ∧
    (BoundingBox.new w s e n).east_bound_longitude = e ∧ (BoundingBox.new w s e n).north_bound_latitude = n := ⟨rfl, rfl, rfl, rfl⟩

/-- The kind of a coordinate system as WKT2 writes it tells the kinds apart, but for the three temporal ones. -/
theorem m1_wkt2_type (a b : CoordinateSystem ℝ) (h : a.wkt2_type = b.wkt2_type) : a.ctorIdx = b.ctorIdx := by
  cases a <;> cases b <;> try rfl
  all_goals
    exfalso
    revert h
    simp only [CoordinateSystem.wkt2_type]
    first | decide | (split <;> decide)

/-- The axes of a coordinate system are those of its kind; a vertical one has one. -/
theorem m1_cs_axes (e : EllipsoidalCS ℝ) (c : CartesianCS ℝ) (v : VerticalCS ℝ) : (CoordinateSystem.Ellipsoidal e).axes = e.axes' ∧
    (CoordinateSystem.Cartesian c).axes = c.axes' ∧ (CoordinateSystem.Vertical v).axes = #[v.axis'] := ⟨rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.model
