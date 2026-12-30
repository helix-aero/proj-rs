import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s12
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.bound.s03

/-! # `iso19111::buildop`: comparison of parameters, creation with free parameters, lookup of values -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.model
open LotC ProjModel.Gen.iso19111.buildop ProjModel.Gen.iso19111.equiv

variable {α : Type} [Num α]

/-- Two values are equivalent only when they are of the same kind: a file name is never a text, a flag never a number. Texts, files,
integers and flags are compared exactly, whatever the criterion; measures by their unit and value. -/
theorem m5_value_equivalence (s t : String) (i j : Int) (b c : Bool) (m n : Measure α) (e : Equivalence) :
    ((ParameterValue.String s : ParameterValue α).is_equivalent_to_with (.String t) e = decide (s = t)) ∧
    ((ParameterValue.Filename s : ParameterValue α).is_equivalent_to_with (.Filename t) e = decide (s = t)) ∧
    ((ParameterValue.Integer i : ParameterValue α).is_equivalent_to_with (.Integer j) e = decide (i = j)) ∧
    ((ParameterValue.Boolean b : ParameterValue α).is_equivalent_to_with (.Boolean c) e = decide (b = c)) ∧
    ((ParameterValue.Measure m).is_equivalent_to_with (.Measure n) e = measures_equivalent m n e) ∧
    ((ParameterValue.String s : ParameterValue α).is_equivalent_to_with (.Filename t) e = false) ∧
    ((ParameterValue.Integer i : ParameterValue α).is_equivalent_to_with (.Measure n) e = false) ∧
    ((ParameterValue.Boolean b : ParameterValue α).is_equivalent_to_with (.Integer j) e = false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A parameter with its value is equivalent to another when the names match and the values are equivalent, both. -/
theorem m5_parameter_value_equivalence (p q : OperationParameterValue α) (e : Equivalence) :
    p.is_equivalent_to_with q e = true ↔
      identified_names_match (α := α) p.parameter.name q.parameter.name e = true ∧ p.value.is_equivalent_to_with q.value e = true := by
  unfold OperationParameterValue.is_equivalent_to_with OperationParameter.is_equivalent_to_with
  exact Bool.and_eq_true_iff

/-- The comparison without criterion is the strict one, for a value, a parameter, both together and a method. -/
theorem m5_strict_by_default (v w : ParameterValue α) (p q : OperationParameter α) (a b : OperationParameterValue α) (m n : OperationMethod α) :
    v.is_equivalent_to w = v.is_equivalent_to_with w .Strict ∧ p.is_equivalent_to q = p.is_equivalent_to_with q .Strict ∧
    a.is_equivalent_to b = a.is_equivalent_to_with b .Strict ∧ m.is_equivalent_to n = m.is_equivalent_to_with n .Strict :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The inverse of a method has its code and its parameters; its name gains the prefix, or loses it when it was there. -/
theorem m5_method_inverse (m : OperationMethod α) :
    m.inverse.code = m.code ∧ m.inverse.parameters = m.parameters ∧
    m.inverse.name = (match Rs.stripPrefix m.name (Rs.pStr "Inverse of ") with | some r => r | none => "Inverse of " ++ m.name) ∧
    (m.code_space.isEmpty = true → m.inverse.code_space = m.code_space) := by
  unfold OperationMethod.inverse
  simp only [Id.run, pure, bind]
  by_cases h : m.code_space.isEmpty = true
  all_goals
    simp only [h, not_true, not_false_iff, ite_true, ite_false, Bool.false_eq_true, true_and, false_implies, implies_true, and_true]
    cases Rs.stripPrefix m.name (Rs.pStr "Inverse of ") <;> simp

/-- A value found by code comes from a parameter of the conversion, by its own code or by its name. -/
theorem m5_measure_of_code (c : Conversion α) (k : Int) (m : Measure α) (h : c.measure_of_code k = some m) :
    ∃ p ∈ c.parameters, measure_ref p.value = some m ∧
      ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption = some k ∨ epsg_code_of_parameter_name (α := α) p.name = some k) := by
  have found : ∀ (g : Parameter α → Prop) [DecidablePred g] (o : Option (Measure α)),
      c.parameters.findSome? (fun p => if g p then measure_ref p.value else none) = some m →
      ∃ p ∈ c.parameters, measure_ref p.value = some m ∧ g p := by
    intro g _ _ h
    obtain ⟨l, p, r, e, h1, _⟩ := Array.findSome?_eq_some_iff.mp h
    refine ⟨p, by rw [e]; simp, ?_⟩
    split_ifs at h1 with q
    exact ⟨h1, q⟩
  unfold Conversion.measure_of_code at h
  simp only [Id.run, pure, bind] at h
  split_ifs at h with q
  · obtain ⟨p, a, b, d⟩ := found (fun p => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption = some k) none h
    exact ⟨p, a, b, .inl d⟩
  · obtain ⟨p, a, b, d⟩ := found (fun p => epsg_code_of_parameter_name (α := α) p.name = some k) none h
    exact ⟨p, a, b, .inr d⟩

/-- A value that the conversion does not have counts as 0, in SI units and in degrees; one that it has is converted. -/
theorem m5_numeric (c : Conversion ℝ) (k : Int) :
    (c.measure_of_code k = none → c.numeric_si k = 0 ∧ c.numeric_degrees k = 0) ∧
    (∀ m, c.measure_of_code k = some m → c.numeric_si k = m.si_value ∧ c.numeric_degrees k = m.convert_to UnitOfMeasure.degree) := by
  unfold Conversion.numeric_si Conversion.numeric_degrees
  exact ⟨fun h => by rw [h]; exact ⟨zero_lit, zero_lit⟩, fun m h => by rw [h]; exact ⟨rfl, rfl⟩⟩

/-- A conversion with free parameters is refused when the numbers of names and values differ; else it has the values given, in order. -/
theorem m5_create (p : OpProps) (n : String) (ps : Array (OperationParameter α)) (vs : Array (ParameterValue α)) :
    (ps.size ≠ vs.size → Conversion.create p n ps vs = .error (.Invalid "Inconsistent number of parameters and parameter values")) ∧
    (ps.size = vs.size → ∃ c, Conversion.create p n ps vs = .ok c ∧ c.parameters.map (·.value) = vs ∧ c.parameters.map (·.name) = ps.map (·.name)) := by
  unfold Conversion.create
  constructor
  · intro h
    have h' : ¬ Int.ofNat ps.size = Int.ofNat vs.size := fun e => h (Int.ofNat_inj.mp e)
    simp only [h', ne_eq, not_false_iff, ite_true]; rfl
  · intro h
    simp only [h, ne_eq, not_true, ite_false]
    refine ⟨_, rfl, ?_, ?_⟩
    · apply Array.ext <;> simp [h]
    · apply Array.ext <;> simp [h]

/-- The same for a transformation, which also keeps its two ends and its accuracy. -/
theorem m5_create_shared (p : OpProps) (s t : Crs α) (i : Option (Crs α)) (n : String) (ps : Array (OperationParameter α))
    (vs : Array (ParameterValue α)) (a : Option α) :
    (ps.size ≠ vs.size → Transformation.create_shared p s t i n ps vs a = .error (.Invalid "Inconsistent number of parameters and parameter values")) ∧
    (ps.size = vs.size → ∃ r, Transformation.create_shared p s t i n ps vs a = .ok r ∧ r.source = some s ∧ r.target = some t ∧
      r.interpolation = i ∧ r.accuracy = a ∧ r.parameters.map (·.value) = vs) := by
  unfold Transformation.create_shared
  constructor
  · intro h
    have h' : ¬ Int.ofNat ps.size = Int.ofNat vs.size := fun e => h (Int.ofNat_inj.mp e)
    simp only [h', ne_eq, not_false_iff, ite_true]; rfl
  · intro h
    simp only [h, ne_eq, not_true, ite_false]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    apply Array.ext <;> simp [h]

/-- Made from a method, a transformation has this very method, its code included. -/
theorem m5_create_with_method (p : OpProps) (s t : Crs α) (i : Option (Crs α)) (m : OperationMethod α) (vs : Array (ParameterValue α))
    (a : Option α) (r : Transformation α) (h : Transformation.create_with_operation_method p s t i m vs a = .ok r) : r.method = m := by
  unfold Transformation.create_with_operation_method at h
  cases e : Transformation.create p s t i m.name m.parameters vs a with
  | error x => rw [e] at h; cases h
  | ok x => rw [e] at h; cases h; rfl

/-- A chain needs two operations at least. -/
theorem m5_chain_size (p : OpProps) (o : CoordinateOperation α) (a : Option α) :
    ConcatenatedOperation.create p #[] a = .error (.Invalid "ConcatenatedOperation must have at least 2 operations") ∧
    ConcatenatedOperation.create p #[o] a = .error (.Invalid "ConcatenatedOperation must have at least 2 operations") := ⟨rfl, rfl⟩

/-- A chain made of exported strings needs its string and its two ends. -/
theorem m5_is_proj_based (c : ConcatenatedOperation α) :
    c.is_proj_based = true ↔ c.proj_based ≠ none ∧ c.source ≠ none ∧ c.target ≠ none := by
  unfold ConcatenatedOperation.is_proj_based
  cases c.proj_based <;> cases c.source <;> cases c.target <;> simp

/-- The check of the parameters is the same for a conversion and for a transformation; a method out of the tables is the only message. -/
theorem m5_validate (c : Conversion α) (t : Transformation α) :
    (find_for_validate c.method = none → c.validate_parameters = #["Unknown method " ++ c.method.name]) ∧
    (t.method = c.method → t.parameters = c.parameters → t.validate_parameters = c.validate_parameters) := by
  constructor
  · intro h
    unfold Conversion.validate_parameters validate_method_parameters
    rw [h]; rfl
  · intro h k
    unfold Conversion.validate_parameters Transformation.validate_parameters
    rw [h, k]

/-- A grid file of a horizontal shift is read only for NTv2 (9615), NADCON (9613) and the GeoTIFF method of PROJ. -/
theorem m5_nadgrids_file (t : Transformation α) (h : bound.epsg_method_code t ≠ 9615) (h' : bound.epsg_method_code t ≠ 9613)
    (k : Rs.eqIgnoreCase t.method.name "HORIZONTAL_SHIFT_GTIFF" = false) : t.nadgrids_filename = none := by
  have a : ¬ bound.epsg_method_code t = bound.METHOD_NTV2 (α := α) := h
  have b : ¬ bound.epsg_method_code t = bound.METHOD_NADCON (α := α) := h'
  unfold Transformation.nadgrids_filename
  have k' : Rs.eqIgnoreCase (t.method').name' "HORIZONTAL_SHIFT_GTIFF" = false := by
    unfold Transformation.method' OperationMethod.name'; exact k
  simp only [Id.run, pure, bind, a, b, bound.HORIZONTAL_SHIFT_GTIFF, k', false_and, Bool.false_eq_true, ite_false]

end ProjModel.Gen.iso19111.model

namespace ProjModel.Gen.iso19111.buildop
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- Two names are other spellings of one parameter in both directions, and a name is never another spelling of itself. -/
theorem m5_equivalent_parameters (a b : String) :
    are_equivalent_parameters (α := α) a b = are_equivalent_parameters (α := α) b a ∧ are_equivalent_parameters (α := α) a a = false := by
  have swap : ∀ (x y : String) (l : Array (Array String)) (c : String → String),
      (decide (x ≠ y) && l.any fun g => (g.any fun e => decide (c e = x)) && (g.any fun e => decide (c e = y))) =
      (decide (y ≠ x) && l.any fun g => (g.any fun e => decide (c e = y)) && (g.any fun e => decide (c e = x))) := by
    intro x y l c
    rw [decide_eq_decide.mpr (ne_comm (a := x) (b := y))]
    congr 2
    funext g
    exact Bool.and_comm _ _
  have self : ∀ (x : String) (r : Bool), (decide (x ≠ x) && r) = false := by intro x r; simp
  exact ⟨swap _ _ _ _, self _ _⟩

/-- Without an EPSG code that can be read a method is looked for by its name alone. -/
theorem m5_lookup_by_name (m : OperationMethod α) (h : (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) m.code).toOption = none) :
    lookup_method m = parammap.method_by_name (α := α) m.name := by
  unfold lookup_method
  rw [h]
  simp [Id.run]

/-- A blank definition, or `+proj=noop`, is exported as `+proj=noop` in both directions. -/
theorem m5_export_blank (s : String) (d : ProjBasedDirection)
    (h : Rs.join (Rs.words s) " " = "" ∨ Rs.join (Rs.words s) " " = "+proj=noop") :
    export_proj_based_definition (α := α) s d = .ok "+proj=noop" := by
  unfold export_proj_based_definition
  rcases h with h | h <;> rw [h] <;> rfl

/-- Forward, the definition is exported with single spaces and is not changed otherwise. -/
theorem m5_export_forward (s : String) (h : Rs.join (Rs.words s) " " ≠ "") :
    export_proj_based_definition (α := α) s .Forward = .ok (Rs.join (Rs.words s) " ") := by
  unfold export_proj_based_definition
  have e : (Rs.join (Rs.words s) " ").isEmpty = false := by
    cases k : (Rs.join (Rs.words s) " ").isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp k) h
  by_cases n : Rs.join (Rs.words s) " " = "+proj=noop"
  · simp only [e, n, or_true, ite_true]; rfl
  · simp only [e, n, Bool.false_eq_true, or_self, ite_false]; rfl

end ProjModel.Gen.iso19111.buildop

namespace ProjModel.Gen.iso19111.bound
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- The convention of a seven-parameter shift by its EPSG code: 9607 and 1032 are coordinate frame whatever the name; 9606 and 1033 are
position vector, and 9603 and 1031 translations, on operations that do not have seven parameters under another name. -/
theorem m5_helmert_code (t : Transformation α) :
    (epsg_method_code t = 9607 ∨ epsg_method_code t = 1032 → helmert_kind t = some .CoordinateFrame) ∧
    (epsg_method_code t = 9606 ∨ epsg_method_code t = 1033 → contains_ci (α := α) t.method.name "Coordinate Frame" = false →
      helmert_kind t = some .PositionVector) ∧
    (epsg_method_code t = 9603 ∨ epsg_method_code t = 1031 → t.parameters.size = 3 → helmert_kind t = some .Translation) := by
  unfold helmert_kind
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h) <;> simp [h]
  · intro h k
    have k' : contains_ci (α := α) (t.method').name' "Coordinate Frame" = false := k
    rcases h with h | h <;> simp [h, k']
  · intro h k
    have k' : (t.parameters').size = 3 := k
    rcases h with h | h <;> simp [h, k']

end ProjModel.Gen.iso19111.bound
