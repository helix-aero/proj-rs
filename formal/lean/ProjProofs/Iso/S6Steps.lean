import ProjProofs.Iso.R3Concat
import ProjModel.Gen.iso19111.projstring.s16

/-! # Which operations read the time of a point, and the CRS of a PROJ string -/

set_option linter.unusedVariables false

namespace ProjModel.S6Steps

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.buildop

variable {α : Type} [Num α]

/-- The functions of the same recursive group, one level down. -/
local notation "sub" => Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()

/-! ### Chains -/

/-- The interpolation CRS of the steps is that of their operations, whichever way each step goes: the CRS that they share, or for two
steps between vertical CRS that share none, the geographic CRS where the first arrives. -/
theorem s6_steps_interpolation (steps : Array (ConcatenatedStep α)) (c : Crs α) :
    (R3Concat.Shared (steps.toList.map (·.operation)) c → concatenation_interpolation_of_steps steps = some c) ∧
      (concatenation_interpolation_of_steps steps = some c → R3Concat.Shared (steps.toList.map (·.operation)) c ∨
        ∃ x y u v g, steps.toList.map (·.operation) = [x, y] ∧ x.source_crs = some (.Vertical u) ∧ y.target_crs = some (.Vertical v) ∧
          x.target_crs = some c ∧ y.source_crs = some g ∧ (factory.geographic_of c).isSome = true ∧
          c.is_equivalent_to_with g equiv.Equivalence.Equivalent = true) ∧
      ∀ turned : Array (ConcatenatedStep α), turned.map (·.operation) = steps.map (·.operation) →
        concatenation_interpolation_of_steps turned = concatenation_interpolation_of_steps steps := by
  have e : ∀ s : Array (ConcatenatedStep α), concatenation_interpolation_of_steps s = concatenation_interpolation (s.map (·.operation)) := by
    intro s
    unfold concatenation_interpolation_of_steps
    dsimp only
    cases concatenation_interpolation (s.map fun step => step.operation) <;> rfl
  have r := R3Concat.r3_concatenation_interpolation (steps.map (·.operation)) c
  rw [Array.toList_map] at r
  rw [← e] at r
  exact ⟨r.1, r.2, fun t h => by rw [e, e, h]⟩

/-! ### Time -/

/-- A conversion reads the time of a point only when its method is a PROJ string, and then when this string does, each word that has no
`+` given one. A transformation does by its method. A chain that is a PROJ string does when its export is given and does; any other chain
does exactly when one of its steps needs the time of each point. -/
theorem s6_reads_input_time :
    (∀ c : Conversion α, (CoordinateOperation.Conversion c).reads_input_time = true ↔
        ∃ text, c.method'.proj_based_text = some text ∧ pipeline_requires_input_time (α := α)
          (Rs.join ((Rs.words text).map fun word => if Rs.startsWith word (Rs.pChar '+') = true then word else "+" ++ word) " ") = true) ∧
      (∀ t : Transformation α, (CoordinateOperation.Transformation t).reads_input_time = t.requires_per_coordinate_input_time) ∧
      (∀ o : ConcatenatedOperation α, o.proj_based.isSome = true → ((CoordinateOperation.Concatenated o).reads_input_time = true ↔
        ∃ text, (sub).part2.iso19111_model_ConcatenatedOperation_export_to_proj_string o .Single = .ok text ∧
          pipeline_requires_input_time (α := α) text = true)) ∧
      ∀ o : ConcatenatedOperation α, o.proj_based = none → ((CoordinateOperation.Concatenated o).reads_input_time = true ↔
        ∃ s ∈ o.steps, (sub).part2.iso19111_model_CoordinateOperation_requires_per_coordinate_input_time s.operation = true) := by
  refine ⟨fun c => ?_, fun t => rfl, fun o h => ?_, fun o h => ?_⟩
  · unfold CoordinateOperation.reads_input_time CoordinateOperation.reads_input_time.once
    dsimp only
    cases c.method'.proj_based_text with
    | none => simp
    | some t => simp
  · unfold CoordinateOperation.reads_input_time CoordinateOperation.reads_input_time.once
    dsimp only
    rw [ite_eq_left h]
    cases (sub).part2.iso19111_model_ConcatenatedOperation_export_to_proj_string o .Single with
    | error e => simp [Except.toOption]
    | ok t => simp [Except.toOption]
  · unfold CoordinateOperation.reads_input_time CoordinateOperation.reads_input_time.once
    dsimp only
    rw [ite_eq_right (by simp [h])]
    simp only [Array.any_eq_true']

/-! ### Reading a PROJ string -/

private theorem s6_id_loop {ι σ : Type} (l : List ι) (f : ι → σ → Id (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → I (ForInStep.value (f i s))) : I (forIn (m := Id) l s f) := by
  induction l generalizing s with
  | nil => exact h0
  | cons i l ih =>
    rw [List.forIn_cons]
    have k := step i List.mem_cons_self s h0
    change I (match (f i s : ForInStep σ) with | .done b => b | .yield b => (forIn (m := Id) l b f : σ))
    generalize f i s = r at k
    cases r with
    | done b => exact k
    | yield b => exact ih b k fun i hi => step i (List.mem_cons_of_mem _ hi)

private theorem s6_ite {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {a b : β} (ha : P a) (hb : P b) : P (if c then a else b) := by
  split
  · exact ha
  · exact hb

private theorem s6_keys (r : Unit → Gen.crs.ignf_definition.Cycle α) (d : String) (t : Array (String × String)) :
    ∀ x ∈ projstring.keys_read_by_proj.once r d t, x ∈ t := by
  unfold projstring.keys_read_by_proj.once
  simp only [Id.run]
  split
  · exact fun x h => h
  split
  · split
    · exact fun x h => h
    · simp only [ite_true]
      rw [← Array.forIn_toList]
      refine s6_id_loop _ _ (fun s : Array String × Array (String × String) => ∀ x ∈ s.2, x ∈ t) _ (by simp) ?_
      intro i hi s hs
      have hp : ∀ x ∈ s.2.push i, x ∈ t := by
        intro x hx
        rcases Array.mem_push.1 hx with hx | rfl
        · exact hs x hx
        · exact Array.mem_toList_iff.1 hi
      refine s6_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) hp ?_
      refine s6_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) ?_ ?_
      · exact s6_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) hp hs
      · exact s6_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) hp hs
  · exact fun x h => h

private theorem s6_no_token (t : Array (String × String)) (k : String) (h : ∀ x ∈ t, x.1 ≠ k) : projstring.token (α := α) t k = "" := by
  unfold projstring.token
  have : t.find? (fun ((name, _) : (String × String)) => decide (name = k)) = none := by
    rw [Array.find?_eq_none]
    intro x hx
    simpa using h x hx
  rw [this]
  rfl

private theorem s6_bind (t : Array (String × String)) (c : Crs α) (db : factory.DatabaseContext α)
    (h : projstring.token (α := α) t "towgs84" = "") :
    bound_import.bind_if_needed t c (some db) = bound_import.bind_if_needed t c none := by
  unfold bound_import.bind_if_needed
  have e : (¬ (projstring.token (α := α) t "towgs84").isEmpty = true) = False := by rw [h]; simp
  dsimp only
  simp only [e, ite_false]

private theorem s6_read_vertical (r : Unit → Gen.crs.ignf_definition.Cycle α) (d : String) (db : Option (factory.DatabaseContext α)) :
    (∀ v, bound_import.vertical_from_units (projstring.proj_tokens (α := α) d) = .ok (some v) →
        projstring.crs_from_proj_string.once r d db = .ok v) ∧
      ∀ e, bound_import.vertical_from_units (α := α) (projstring.proj_tokens (α := α) d) = .error e →
        projstring.crs_from_proj_string.once r d db = .error e := by
  refine ⟨fun v h => ?_, fun e h => ?_⟩ <;> unfold projstring.crs_from_proj_string.once <;> dsimp only <;> rw [h]
  · rfl
  · rfl

private theorem s6_read_database (r : Unit → Gen.crs.ignf_definition.Cycle α) (d : String) (db : factory.DatabaseContext α)
    (h : projstring.token (α := α) ((r ()).part2.iso19111_projstring_keys_read_by_proj d (projstring.proj_tokens (α := α) d)) "towgs84" = "") :
    projstring.crs_from_proj_string.once r d (some db) = projstring.crs_from_proj_string.once r d none := by
  unfold projstring.crs_from_proj_string.once
  simp only [s6_bind _ _ _ h]

private theorem s6_down (d : String) (db : factory.DatabaseContext α) :
    ∃ n, projstring.create_crs_from_proj_string (α := α) d
        = projstring.crs_from_proj_string.once (Gen.crs.ignf_definition.deep (n + 1)) d none ∧
      projstring.create_crs_from_proj_string_with_database d db
        = projstring.crs_from_proj_string.once (Gen.crs.ignf_definition.deep (n + 1)) d (some db) :=
  ⟨999998, rfl, rfl⟩

/-- A PROJ string with vertical units and no projection is a vertical CRS, or an error of its unit, with a database or without. For any
other one the database only serves to correct a `+towgs84`: without this parameter, the answer, or the refusal, is the same. -/
theorem s6_create_crs (d : String) (db : factory.DatabaseContext α) :
    (∀ v, bound_import.vertical_from_units (projstring.proj_tokens (α := α) d) = .ok (some v) →
        projstring.create_crs_from_proj_string d = .ok v ∧ projstring.create_crs_from_proj_string_with_database d db = .ok v) ∧
      (∀ e, bound_import.vertical_from_units (α := α) (projstring.proj_tokens (α := α) d) = .error e →
        projstring.create_crs_from_proj_string (α := α) d = .error e ∧
          projstring.create_crs_from_proj_string_with_database d db = .error e) ∧
      ((∀ x ∈ projstring.proj_tokens (α := α) d, x.1 ≠ "towgs84") →
        projstring.create_crs_from_proj_string_with_database d db = projstring.create_crs_from_proj_string d) := by
  obtain ⟨n, h1, h2⟩ := s6_down d db
  rw [h1, h2]
  refine ⟨fun v h => ⟨(s6_read_vertical _ d _).1 v h, (s6_read_vertical _ d _).1 v h⟩,
    fun e h => ⟨(s6_read_vertical _ d _).2 e h, (s6_read_vertical _ d _).2 e h⟩, fun h => ?_⟩
  exact s6_read_database _ d db (s6_no_token _ _ fun x hx => h x (s6_keys _ d _ x hx))

end ProjModel.S6Steps
