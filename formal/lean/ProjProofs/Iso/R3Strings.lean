import ProjProofs.Reals
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.ctor.s02

/-! # Conversions written as PROJ strings without a table of methods, and their constructors -/

set_option maxRecDepth 100000

namespace ProjModel.R3Strings

open ProjModel Gen.iso19111 Gen.iso19111.model

/-! ## `PROJ <name>` and `PROJ ob_tran o_proj=<name>` -/

private theorem r3_collect {β : Type} (g : β → Option String) (l : List β) (s : Array String) (r : Array String) :
    (forIn l s (fun p s => (g p).bind (fun w => some (ForInStep.yield (s.push w))) : β → Array String → Option (ForInStep (Array String))))
      = some r ↔ ∃ ws : List String, l.map g = ws.map some ∧ r = s ++ ws.toArray := by
  induction l generalizing s with
  | nil =>
    simp only [List.forIn_nil, List.map_nil]
    constructor
    · intro h; exact ⟨[], rfl, by simpa using (Option.some.inj h).symm⟩
    · rintro ⟨ws, h, rfl⟩
      cases ws with
      | nil => simp
      | cons w ws => simp at h
  | cons p l ih =>
    rw [List.forIn_cons]
    cases e : g p with
    | none =>
      constructor
      · intro h; simp at h
      · rintro ⟨ws, h, -⟩
        cases ws <;> simp [e] at h
    | some w =>
      change (forIn l (s.push w) _) = some r ↔ _
      rw [ih]
      constructor
      · rintro ⟨ws, h, rfl⟩
        exact ⟨w :: ws, by simp [e, h], by simp⟩
      · rintro ⟨ws, h, rfl⟩
        cases ws with
        | nil => simp at h
        | cons v ws =>
          simp only [List.map_cons, e, List.cons.injEq, Option.some.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ⟨ws, h, by simp⟩

/-- The words between the spaces of a text. -/
def r3_words (s : String) : List String := (Rs.split s (Rs.pChar ' ')).toList.filter (fun w => !w.isEmpty)

private theorem r3_head_tail (s : String) :
    Rs.getO ((Rs.split s (Rs.pChar ' ')).filter (fun w => !w.isEmpty)) 0 = (r3_words s).head?
      ∧ Rs.slice ((Rs.split s (Rs.pChar ' ')).filter (fun w => !w.isEmpty)) 1
          (Int.ofNat ((Rs.split s (Rs.pChar ' ')).filter (fun w => !w.isEmpty)).size) = (r3_words s).tail.toArray := by
  have : (Rs.split s (Rs.pChar ' ')).filter (fun w => !w.isEmpty) = (r3_words s).toArray := by
    apply Array.toList_inj.1; simp [r3_words]
  rw [this]
  cases r3_words s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ws =>
    refine ⟨rfl, Array.toList_inj.1 ?_⟩
    simp [Rs.slice, List.extract_eq_take_drop]

private theorem r3_body (c : Conversion ℝ) (s : String) (first : String) (val : Measure ℝ → ℝ) (t : String) :
    ((Rs.getO ((Rs.split s (Rs.pChar ' ')).filter (fun w => !w.isEmpty)) 0).bind fun p =>
      ((forIn c.parameters (#[first ++ p] ++ (Rs.slice ((Rs.split s (Rs.pChar ' ')).filter (fun w => !w.isEmpty)) 1
          (Int.ofNat ((Rs.split s (Rs.pChar ' ')).filter (fun w => !w.isEmpty)).size)).map (fun w => "+" ++ w))
        (fun q s => (buildop.measure_ref q.value).bind fun m => (pure (ForInStep.yield (buildop.push_number s q.name (val m))) : Option _)) :
          Option (Array String)).bind fun s => some (Rs.join s " "))) = some t ↔
    ∃ p ws vs, r3_words s = p :: ws
      ∧ c.parameters.toList.map (fun q => (buildop.measure_ref q.value).map fun m => "+" ++ q.name ++ "=" ++ pipeline.proj_number (val m))
          = vs.map some
      ∧ t = " ".intercalate ((first ++ p) :: (ws.map ("+" ++ ·) ++ vs)) := by
  obtain ⟨h1, h2⟩ := r3_head_tail s
  rw [h1, h2]
  have body : (fun (q : Parameter ℝ) (s : Array String) => (buildop.measure_ref q.value).bind fun m =>
        (pure (ForInStep.yield (buildop.push_number s q.name (val m))) : Option _))
      = fun q s => ((buildop.measure_ref q.value).map fun m => "+" ++ q.name ++ "=" ++ pipeline.proj_number (val m)).bind
          fun w => some (ForInStep.yield (s.push w)) := by
    funext q s
    cases buildop.measure_ref q.value <;> rfl
  cases r3_words s with
  | nil => simp
  | cons p ws =>
    simp only [List.head?_cons, List.tail_cons, Option.bind_some, body, ← Array.forIn_toList]
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r, h, e⟩
      obtain ⟨vs, h3, rfl⟩ := (r3_collect _ _ _ _).1 h
      refine ⟨p, ws, vs, rfl, h3, ?_⟩
      rw [← Option.some.inj e]
      simp [Rs.join]
    · rintro ⟨p', ws', vs, e, h3, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      refine ⟨_, (r3_collect _ _ _ _).2 ⟨vs, h3, rfl⟩, ?_⟩
      simp [Rs.join]

/-- A conversion whose method is `PROJ <name> <flags>` is written `+proj=<name>`, each flag, then each parameter with its value
as it is stored, in their order; there is no string exactly when the method is not of this form or a parameter has no number. -/
theorem r3_proj_based_string (c : Conversion ℝ) (t : String) : c.proj_based_string = some t ↔
    ∃ rest p ws vs, Rs.stripPrefix c.method.name (Rs.pStr "PROJ ") = some rest ∧ r3_words rest = p :: ws
      ∧ c.parameters.toList.map (fun q => (buildop.measure_ref q.value).map fun m => "+" ++ q.name ++ "=" ++ pipeline.proj_number m.value)
          = vs.map some
      ∧ t = " ".intercalate (("+proj=" ++ p) :: (ws.map ("+" ++ ·) ++ vs)) := by
  unfold Conversion.proj_based_string OperationMethod.name'
  cases h : Rs.stripPrefix c.method.name (Rs.pStr "PROJ ") with
  | none => simp
  | some rest =>
    have := r3_body c rest "+proj=" (fun m => m.value) t
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    refine Iff.trans this ?_
    simp

/-- The same with `PROJ ob_tran o_proj=<name>`: the parameters are all written in degrees. -/
theorem r3_proj_ob_tran_string (c : Conversion ℝ) (t : String) : c.proj_ob_tran_string = some t ↔
    ∃ rest p ws vs, Rs.stripPrefix c.method.name (Rs.pStr "PROJ ob_tran o_proj=") = some rest ∧ r3_words rest = p :: ws
      ∧ c.parameters.toList.map (fun q => (buildop.measure_ref q.value).map fun m =>
            "+" ++ q.name ++ "=" ++ pipeline.proj_number (m.convert_to UnitOfMeasure.degree)) = vs.map some
      ∧ t = " ".intercalate (("+proj=ob_tran +o_proj=" ++ p) :: (ws.map ("+" ++ ·) ++ vs)) := by
  unfold Conversion.proj_ob_tran_string OperationMethod.name'
  cases h : Rs.stripPrefix c.method.name (Rs.pStr "PROJ ob_tran o_proj=") with
  | none => simp
  | some rest =>
    have := r3_body c rest "+proj=ob_tran +o_proj=" (fun m => m.convert_to UnitOfMeasure.degree) t
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    refine Iff.trans this ?_
    simp

/-! ## The Adams square -/

private theorem r3_find (l : List (Parameter ℝ)) (f g : Parameter ℝ → Bool) (h : ∀ p ∈ l, f p = g p)
    (m : ∀ p ∈ l, ∃ v, p.value = .Measure v) :
    l.findSome? (fun p => if f p = true then buildop.measure_ref p.value else none)
      = (l.find? g).bind (fun p => buildop.measure_ref p.value) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨v, hv⟩ := m p (by simp)
    have := ih (fun q hq => h q (by simp [hq])) (fun q hq => m q (by simp [hq]))
    rw [List.findSome?_cons, List.find?_cons, ← h p (by simp), this]
    cases f p <;> simp [hv, buildop.measure_ref]

/-- The names of the Adams square of ESRI. -/
def r3_adams : List String := ["Latitude_Of_Center", "Longitude_Of_Center", "Azimuth", "Scale_Factor", "XY_Plane_Rotation",
  "False_Easting", "False_Northing"]

private theorem r3_adams_measure (c : Conversion ℝ) (n : String)
    (h : ∀ p ∈ c.parameters.toList, (equiv.equivalent_name (α := ℝ) p.name n || equiv.are_equivalent_parameters (α := ℝ) p.name n)
      = Rs.eqIgnoreCase p.name n)
    (m : ∀ p ∈ c.parameters.toList, ∃ v, p.value = .Measure v) :
    buildop.adams_measure c n = (c.parameters.find? (fun p => Rs.eqIgnoreCase p.name n)).bind (fun p => buildop.measure_ref p.value) := by
  rw [← Array.find?_toList, ← r3_find _ _ _ h m]
  unfold buildop.adams_measure
  rw [← Array.findSome?_toList]
  congr 1
  funext p
  cases e : (equiv.equivalent_name (α := ℝ) p.name n || equiv.are_equivalent_parameters (α := ℝ) p.name n)
  · simp [Id.run, pure]
  · simp only [not_true, ite_false, ite_true, buildop.measure_ref]
    cases p.value <;> rfl

/-- The two writers of the Adams square give the same string, as soon as every parameter has a number and the parameters that
are found with the loose comparison of names are those found without regard to case only. -/
theorem r3_adams_square (c : Conversion ℝ)
    (h : ∀ n ∈ r3_adams, ∀ p ∈ c.parameters.toList,
      (equiv.equivalent_name (α := ℝ) p.name n || equiv.are_equivalent_parameters (α := ℝ) p.name n) = Rs.eqIgnoreCase p.name n)
    (m : ∀ p ∈ c.parameters.toList, ∃ v, p.value = .Measure v) :
    buildop.adams_square_ii_proj c = c.adams_square_ii_proj_string := by
  have e := fun n hn => r3_adams_measure c n (h n hn) m
  have metre : ∀ v : Measure ℝ, v.convert_to UnitOfMeasure.metre = v.si_value := by
    intro v; norm_num [Measure.convert_to, UnitOfMeasure.metre, Id.run, pure]
  have one : ∀ v : Measure ℝ, v.convert_to (UnitOfMeasure.new "unity" 1.0 UnitKind.Scale) = v.si_value := by
    intro v; norm_num [Measure.convert_to, UnitOfMeasure.new, Id.run, pure]
  unfold buildop.adams_square_ii_proj Conversion.adams_square_ii_proj_string buildop.adams_degrees buildop.adams_metres
  rw [e _ (by simp [r3_adams]), e _ (by simp [r3_adams]), e _ (by simp [r3_adams]), e _ (by simp [r3_adams]),
    e _ (by simp [r3_adams]), e _ (by simp [r3_adams]), e _ (by simp [r3_adams])]
  have scale : (if (c.parameters.any fun p => Rs.eqIgnoreCase p.name "Scale_Factor") = true then
      (((c.parameters.find? (fun p => Rs.eqIgnoreCase p.name "Scale_Factor")).bind fun p => buildop.measure_ref p.value).map
        Measure.si_value).getD (0.0 : ℝ) else (1.0 : ℝ))
      = (((c.parameters.find? (fun p => Rs.eqIgnoreCase p.name "Scale_Factor")).bind fun p => buildop.measure_ref p.value).map
        Measure.si_value).getD (1.0 : ℝ) := by
    cases f : c.parameters.find? (fun p => Rs.eqIgnoreCase p.name "Scale_Factor") with
    | none =>
      rw [ite_eq_right]
      · rfl
      · rw [Array.find?_eq_none] at f
        rw [Array.any_eq_true']
        rintro ⟨p, hp, g⟩
        exact f p hp g
    | some p =>
      have hp := Array.mem_of_find?_eq_some f
      obtain ⟨v, hv⟩ := m p (Array.mem_toList_iff.2 hp)
      rw [ite_eq_left (Array.any_eq_true'.2 ⟨p, hp, Array.find?_some f⟩)]
      simp [hv, buildop.measure_ref]
  simp only [metre, one, scale]

/-! ## Constructors -/

/-- The change of vertical unit without a factor is the method EPSG:1104, with no parameter, whatever the properties given. -/
theorem r3_change_vertical_unit (p : buildop.OpProps) : ∃ c : Conversion ℝ,
    Conversion.create_change_vertical_unit_no_conv_factor p = .ok c ∧ c.method.code = "1104" ∧ c.method.code_space = "EPSG"
      ∧ c.method.name = "Change of Vertical Unit" ∧ c.parameters = #[] ∧ c.inverted = false := by
  have : ∃ m, parammap.method_by_code (α := ℝ) 1104 = some m ∧ m.wkt2_name = "Change of Vertical Unit" ∧ m.epsg_code = 1104 ∧ m.params = #[] :=
    ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨m, h1, h2, h3, h4⟩ := this
  unfold Conversion.create_change_vertical_unit_no_conv_factor Conversion.from_code
  rw [h1]
  refine ⟨_, by simp [Rs.okOr, bind, Except.bind, Conversion.from_mapped, buildop.mapped_method, h4, pure, Except.pure]; rfl, ?_⟩
  simp [OperationMethod.named_code, h2, h3]
  decide

/-- The list of a custom method: as many parameters as values, and at each place the name and the value of the same item. -/
theorem r3_parameters_of (l : Array (ctor.ParameterSpec ℝ)) :
    (ctor.parameters_of l).1.size = l.size ∧ (ctor.parameters_of l).2.size = l.size
      ∧ ∀ i (h : i < l.size), (ctor.parameters_of l).1[i]? = some (OperationParameter.create l[i].name)
          ∧ (ctor.parameters_of l).2[i]? = some l[i].value := by
  refine ⟨by simp [ctor.parameters_of], by simp [ctor.parameters_of], fun i h => ?_⟩
  simp [ctor.parameters_of, h]

/-- The method shown for an operation is never the one shown for its inverse: the inverse says so in its name. -/
theorem r3_exposed_method (c : Conversion ℝ) :
    ({ c with inverted := !c.inverted } : Conversion ℝ).exposed_method.name ≠ c.exposed_method.name
      ∧ ({ c with inverted := !c.inverted } : Conversion ℝ).exposed_method.code = c.exposed_method.code
      ∧ ({ c with inverted := !c.inverted } : Conversion ℝ).exposed_method.parameters = c.exposed_method.parameters := by
  have k : ∀ s : String, "Inverse of " ++ s ≠ s := by
    intro s h
    have := congrArg String.length h
    rw [String.length_append] at this
    have : "Inverse of ".length = 11 := by decide
    omega
  unfold Conversion.exposed_method OperationMethod.inverse_of
  cases c.inverted
  · exact ⟨k _, rfl, rfl⟩
  · exact ⟨(k _).symm, rfl, rfl⟩

end ProjModel.R3Strings
