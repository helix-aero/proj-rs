import ProjProofs.LemmasC
import ProjProofs.Iso.M2Database
import ProjProofs.Iso.M2Steps
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the operations of the registry other than Helmert -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Steps

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

/-- What is known of the value of a computation when it does not fail. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

theorem Ok.bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Ok P (k v)) : Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

theorem Ok.pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

theorem Ok.ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Ok P x) (h2 : ¬ c → Ok P y) :
    Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

/-- A loop that keeps `P` and never stops early. -/
def Stays {σ : Type} (P : σ → Prop) (t : ForInStep σ) : Prop := ∃ s, t = .yield s ∧ P s

theorem Ok.loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Ok (Stays P) (f x s)) : Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  obtain ⟨s', rfl, h⟩ := step _ (Array.getElem_mem hi) s hs t ht
  exact h

theorem Ok.next {ε σ : Type} {P : σ → Prop} {s : σ} (h : P s) : Ok (Stays P) (Pure.pure (ForInStep.yield s) : Except ε _) :=
  Ok.pure ⟨s, rfl, h⟩

variable {α : Type} [Num α]

theorem mapError_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- An identification that carries a name, and as its only identifier the authority and the code asked for when neither is empty. -/
def Wears (i : Identified α) (f : AuthorityFactory α) (code name : String) (deprecated : Cell α) : Prop :=
  i.name = name ∧ i.deprecated = deprecated.flag ∧ (f.authority ≠ "" → code ≠ "" → i.identifiers = #[Identifier.new (α := α) f.authority code])

theorem wears {f : AuthorityFactory α} {code name remarks table : String} {deprecated : Cell α} {i : Identified α}
    (h : f.properties code name deprecated remarks table = .ok i) : Wears i f code name deprecated := by
  obtain ⟨a, b, _, _, c⟩ := M2.properties_spec f code name remarks table deprecated i h
  exact ⟨a, b, c⟩

/-- The CRS that a pair of cells names, or none when there is no authority. -/
def Names (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (auth code : String) (c : Option (Crs α)) : Prop :=
  (auth = "" ∧ c = none) ∨ (auth ≠ "" ∧ ∃ crs, c = some crs ∧ (r ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (f.child auth) code = .ok crs)

/-- A transformation of the registry: its name, the code asked for, the source and the target its row names, and the parameters read. -/
def TransformationOf (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code name : String) (deprecated : Cell α)
    (source target : String × String) (parameters : Array (Parameter α)) (t : Transformation α) : Prop :=
  Wears t.identified f code name deprecated ∧ Names r f source.1 source.2 t.source ∧ Names r f target.1 target.2 t.target
    ∧ t.parameters = parameters ∧ t.inverted = false

theorem finish_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α)
    (code table name description method_auth method_code method_name source_auth source_code target_auth target_code : String)
    (accuracy : Cell α) (version : String) (deprecated : Cell α) (parameters : Array (Parameter α)) (interpolation : Option (Crs α))
    (motion : PointMotion) :
    Ok (fun t => TransformationOf r f code name deprecated (source_auth, source_code) (target_auth, target_code) parameters t
        ∧ t.interpolation = interpolation ∧ t.accuracy = accuracy_of accuracy)
      (AuthorityFactory.finish_transformation.once r f code table name description method_auth method_code method_name source_auth source_code
        target_auth target_code accuracy version deprecated parameters interpolation motion) := by
  unfold AuthorityFactory.finish_transformation.once
  dsimp only
  refine Ok.ite (fun a => ?_) (fun a => Ok.bind (fun s hs => ?_)) <;> refine Ok.ite (fun b => ?_) (fun b => Ok.bind (fun t ht => ?_))
    <;> refine Ok.bind (fun i hi => Ok.pure ⟨⟨wears hi, ?_, ?_, rfl, rfl⟩, rfl, rfl⟩)
  all_goals first
    | exact Or.inl ⟨by simpa using a, rfl⟩
    | exact Or.inl ⟨by simpa using b, rfl⟩
    | exact Or.inr ⟨by simpa using a, _, rfl, hs⟩
    | exact Or.inr ⟨by simpa using b, _, rfl, ht⟩

/-- The kind of the operation under a table is the one of the table. -/
theorem n1_create_coordinate_operation_typed (f : AuthorityFactory α) (code : String) (steps : ConcatenatedSteps) (grids : AlternativeGridNames)
    (table : String) (known : table ≠ "") :
    Ok (fun o => (table = "conversion" ∧ ∃ c, o = .Conversion c)
        ∨ ((table = "helmert_transformation" ∨ table = "grid_transformation") ∧ ∃ t, o = .Transformation t)
        ∨ table = "other_transformation"
        ∨ (table = "concatenated_operation" ∧ steps = .Allow ∧ ∃ c, o = .Concatenated c)) (f.create_coordinate_operation_typed code steps grids table) := by
  unfold AuthorityFactory.create_coordinate_operation_typed AuthorityFactory.create_coordinate_operation_typed.once
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  have map_ok : ∀ {β γ : Type} (x : Except FactoryError β) (g : β → γ) v, Except.map g x = .ok v → ∃ b, v = g b := by
    intro β γ x g v h; cases x <;> cases h; exact ⟨_, rfl⟩
  dsimp only
  refine Ok.ite (fun e => absurd (String.isEmpty_iff.mp e) known) (fun _ => ?_)
  split
  · exact Ok.bind (fun c _ => Ok.pure (Or.inl ⟨rfl, c, rfl⟩))
  · intro v hv; exact Or.inr (Or.inl ⟨Or.inl rfl, map_ok _ _ _ hv⟩)
  · intro v hv
    refine Or.inr (Or.inl ⟨Or.inr rfl, ?_⟩)
    refine (?_ : Ok (fun v => ∃ t, v = CoordinateOperation.Transformation t) (AuthorityFactory.with_proj_grid_names f grids _)) v hv
    unfold AuthorityFactory.with_proj_grid_names
    refine Ok.ite (fun _ v hv => map_ok _ _ _ hv) (fun _ => Ok.bind (fun o ho => ?_))
    obtain ⟨t, rfl⟩ := map_ok _ _ _ ho
    refine Ok.bind (fun x _ => ?_)
    cases x with
    | some y => exact Ok.pure ⟨y, rfl⟩
    | none => exact Ok.pure ⟨t, rfl⟩
  · intro v hv; exact Or.inr (Or.inr (Or.inl rfl))
  · refine Ok.ite (fun e => ?_) (fun _ v hv => by cases hv)
    intro v hv; exact Or.inr (Or.inr (Or.inr ⟨rfl, e, map_ok _ _ _ hv⟩))
  · intro v hv; cases hv

/-- Grid names of PROJ: a transformation is built with its official names, then given the names of PROJ as a whole, or kept as it is; any other
choice of names is given to the builder as it is. -/
theorem n1_with_proj_grid_names (f : AuthorityFactory α) (grids : AlternativeGridNames)
    (build : AlternativeGridNames → Except FactoryError (CoordinateOperation α)) :
    (grids ≠ .Proj → f.with_proj_grid_names grids build = build grids)
      ∧ ∀ t, grids = .Proj → build .Official = .ok (.Transformation t) → f.with_proj_grid_names grids build
        = (proj_grid_substitution.substitute_proj_alternative_grid_names t f.db).map fun x => .Transformation (x.getD t) := by
  constructor
  · intro h
    unfold AuthorityFactory.with_proj_grid_names
    simp only [h, ne_eq, not_false_eq_true, ite_true]
  · rintro t rfl h
    unfold AuthorityFactory.with_proj_grid_names
    simp only [ne_eq, not_true_eq_false, ite_false, h, LotC.except_bind_ok]
    cases proj_grid_substitution.substitute_proj_alternative_grid_names t f.db with
    | error e => rfl
    | ok x => cases x <;> rfl

/-- The parameter that the six cells from `base` on say: authority, code, name, value and unit. -/
def ParameterAt (f : AuthorityFactory α) (row : Array (Cell α)) (base : Int) (p : Parameter α) : Prop :=
  p.code_space = (Rs.idx row base).text ∧ p.code = (Rs.idx row (base + 1)).text ∧ p.name = (Rs.idx row (base + 2)).text
    ∧ ∃ value unit_code unit, normalize_measure (Rs.idx row (base + 5)).text (Rs.idx row (base + 3)).text = .ok (value, unit_code)
      ∧ (f.child (Rs.idx row (base + 4)).text).create_unit_of_measure unit_code = .ok unit ∧ p.value = .Measure ⟨value, unit⟩

/-- The parameters of a row are read six cells at a time up to the first block whose authority is empty, or up to the last block: none is left
out, moved or made up. -/
theorem n1_parameter_block (f : AuthorityFactory α) (row : Array (Cell α)) (start count : Int) (h : 0 ≤ count) :
    Ok (fun l : Array (Parameter α) => (l.size : Int) ≤ count
      ∧ (∀ i : Nat, ∀ hi : i < l.size, (Rs.idx row (start + i * 6)).empty = false ∧ ParameterAt f row (start + i * 6) l[i])
      ∧ ((l.size : Int) < count → (Rs.idx row (start + l.size * 6)).empty = true)) (f.parameter_block row start count) := by
  unfold AuthorityFactory.parameter_block
  refine Ok.bind (fun l hl => Ok.pure ?_)
  refine LotC.range_inv_e 0 count h (#[] : Array (Parameter α)) l _ (fun k (l : Array (Parameter α)) => (l.size : Int) = k
      ∧ ∀ i : Nat, ∀ hi : i < l.size, (Rs.idx row (start + i * 6)).empty = false ∧ ParameterAt f row (start + i * 6) l[i])
    (fun l => (l.size : Int) ≤ count
      ∧ (∀ i : Nat, ∀ hi : i < l.size, (Rs.idx row (start + i * 6)).empty = false ∧ ParameterAt f row (start + i * 6) l[i])
      ∧ ((l.size : Int) < count → (Rs.idx row (start + l.size * 6)).empty = true)) ⟨rfl, fun i hi => absurd (show i < 0 from hi) (Nat.not_lt_zero i)⟩
    (fun l h => ⟨by omega, h.2, fun k => by omega⟩) ?_ hl
  intro k k0 k1 l t hs ht
  obtain ⟨sz, hs⟩ := hs
  dsimp only at ht
  split at ht
  · rename_i e
    cases ht
    exact ⟨by omega, hs, fun _ => by rw [sz]; exact e⟩
  · rename_i e
    obtain ⟨⟨value, unit_code⟩, hv, ht⟩ := LotC.bind_eq_ok ht
    obtain ⟨unit, hu, ht⟩ := LotC.bind_eq_ok ht
    cases ht
    refine ⟨by simp [sz], fun i hi => ?_⟩
    rw [Array.size_push] at hi
    rw [Array.getElem_push]
    split
    · rename_i lt; exact hs i lt
    · have : (i : Int) = k := by omega
      rw [this]
      exact ⟨by simpa using e, rfl, rfl, rfl, value, unit_code, unit, hv, hu, rfl⟩

/-- A conversion of the registry carries its name (or the word unnamed), the code asked for, the method of the row and its parameters; it has no
ends of its own. Without a row, only an operation of the other table that is a conversion is given back, and nothing else. -/
theorem n1_create_conversion (f : AuthorityFactory α) (code : String) :
    Ok (fun c : Conversion α => ∃ sql rows, f.db.query sql #[f.authority, code] = .ok rows ∧
      ((rows = #[] ∧ AuthorityFactory.create_coordinate_operation_typed.once (Gen.crs.ignf_definition.deep 999999) f code .Forbid .Official "other_transformation"
          = .ok (.Conversion c))
      ∨ (rows ≠ #[] ∧ Wears c.identified f code (if (Rs.idx (Rs.idx rows 0) 0).text = "" then "unnamed" else (Rs.idx (Rs.idx rows 0) 0).text) (Rs.idx (Rs.idx rows 0) 47)
        ∧ c.method.name = (Rs.idx (Rs.idx rows 0) 4).text ∧ c.method.code_space = (Rs.idx (Rs.idx rows 0) 2).text ∧ c.method.code = (Rs.idx (Rs.idx rows 0) 3).text
        ∧ f.parameter_block (Rs.idx rows 0) 5 7 = .ok c.parameters ∧ c.source = none ∧ c.target = none))) (f.create_conversion code) := by
  change Ok _ (AuthorityFactory.create_conversion.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code)
  unfold AuthorityFactory.create_conversion.once
  refine Ok.bind (fun rows hq => ?_)
  dsimp only
  split
  · rename_i row e
    have ne : rows ≠ #[] := by rintro rfl; cases e
    have at0 : Rs.idx rows 0 = row := by
      unfold Rs.getO at e
      obtain ⟨hi, e⟩ := Array.getElem?_eq_some_iff.mp e
      rw [LotC.idx_eq _ _ hi, e]
    refine Ok.bind (fun ps hp => Ok.bind (fun i hi => ?_))
    have w := wears hi
    refine Ok.ite (fun n => Ok.pure ?_) (fun n => Ok.pure ?_)
    · have z : (Rs.idx row 0).text = "" := by rw [← w.1]; exact String.isEmpty_iff.mp n
      exact ⟨_, rows, hq, Or.inr ⟨ne, by rw [at0]; exact ⟨by rw [ite_eq_left z], w.2⟩, by rw [at0], by rw [at0], by rw [at0], by rw [at0]; exact hp, rfl, rfl⟩⟩
    · have z : (Rs.idx row 0).text ≠ "" := by rw [← w.1]; exact fun k => n (String.isEmpty_iff.mpr k)
      exact ⟨_, rows, hq, Or.inr ⟨ne, by rw [at0]; exact ⟨by rw [ite_eq_right z]; exact w.1, w.2⟩, by rw [at0], by rw [at0], by rw [at0], by rw [at0]; exact hp, rfl, rfl⟩⟩
  · rename_i e
    have z : rows = #[] := by
      by_contra n
      have : 0 < rows.size := Array.size_pos_iff.mpr n
      exact e rows[0] (by unfold Rs.getO; simp [this])
    split
    · rename_i c hc
      exact Ok.pure ⟨_, rows, hq, Or.inl ⟨z, hc⟩⟩
    · intro v hv; cases hv

/-- A grid transformation of the registry goes from the source its row names to the target its row names, and its first parameter is the grid of
the row, followed by the second one when the row has it, then by the numbers of the row. -/
theorem n1_grid_transformation (f : AuthorityFactory α) (code : String) (grids : AlternativeGridNames) :
    Ok (fun t => ∃ sql row, f.one sql code = .ok row ∧ TransformationOf (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 0).text (Rs.idx row 21)
        ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) t.parameters t
      ∧ ∃ grid second numbers, f.grid_parameter (Rs.idx row 10).text (Rs.idx row 11).text (Rs.idx row 12).text (Rs.idx row 13).text grids = .ok grid
        ∧ ((Rs.idx row 17).empty = true ∧ second = #[] ∨ (Rs.idx row 17).empty = false ∧ ∃ g, second = #[g]
          ∧ f.grid_parameter (Rs.idx row 14).text (Rs.idx row 15).text (Rs.idx row 16).text (Rs.idx row 17).text grids = .ok g)
        ∧ f.parameter_block row 22 2 = .ok numbers ∧ t.parameters = #[grid] ++ second ++ numbers)
      (f.grid_transformation code grids) := by
  change Ok _ (AuthorityFactory.grid_transformation.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code grids)
  unfold AuthorityFactory.grid_transformation.once
  refine Ok.bind (fun row hr => Ok.bind (fun grid hg => ?_))
  have fin : ∀ second numbers interpolation motion a b c d e, ((Rs.idx row 17).empty = true ∧ second = #[] ∨ (Rs.idx row 17).empty = false ∧ ∃ g, second = #[g]
          ∧ f.grid_parameter (Rs.idx row 14).text (Rs.idx row 15).text (Rs.idx row 16).text (Rs.idx row 17).text grids = .ok g)
      → f.parameter_block row 22 2 = .ok numbers →
      Ok (fun t => ∃ sql row, f.one sql code = .ok row ∧ TransformationOf (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 0).text (Rs.idx row 21)
        ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) t.parameters t
      ∧ ∃ grid second numbers, f.grid_parameter (Rs.idx row 10).text (Rs.idx row 11).text (Rs.idx row 12).text (Rs.idx row 13).text grids = .ok grid
        ∧ ((Rs.idx row 17).empty = true ∧ second = #[] ∨ (Rs.idx row 17).empty = false ∧ ∃ g, second = #[g]
          ∧ f.grid_parameter (Rs.idx row 14).text (Rs.idx row 15).text (Rs.idx row 16).text (Rs.idx row 17).text grids = .ok g)
        ∧ f.parameter_block row 22 2 = .ok numbers ∧ t.parameters = #[grid] ++ second ++ numbers)
      (AuthorityFactory.finish_transformation.once (Gen.crs.ignf_definition.deep 999999) f code "grid_transformation" (Rs.idx row 0).text a b c d
        (Rs.idx row 5).text (Rs.idx row 6).text (Rs.idx row 7).text (Rs.idx row 8).text (Rs.idx row 9) e (Rs.idx row 21) (#[grid] ++ second ++ numbers)
        interpolation motion) := by
    intro second numbers interpolation motion a b c d e hs hn t ht
    have := (finish_once _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ht).1
    exact ⟨_, row, hr, ⟨this.1, this.2.1, this.2.2.1, rfl, this.2.2.2.2⟩, grid, second, numbers, hg, hs, hn, this.2.2.2.1⟩
  dsimp only
  refine Ok.ite (fun n => Ok.bind (fun g h2 => ?_)) (fun n => ?_)
  · refine Ok.bind (fun numbers hn => ?_)
    refine Ok.ite (fun _ => ?_) (fun _ => Ok.bind (fun c _ => ?_))
    · exact fin #[g] numbers _ _ _ _ _ _ _ (Or.inr ⟨by simpa using n, g, rfl, h2⟩) hn
    · exact fin #[g] numbers _ _ _ _ _ _ _ (Or.inr ⟨by simpa using n, g, rfl, h2⟩) hn
  · refine Ok.bind (fun numbers hn => ?_)
    refine Ok.ite (fun _ => ?_) (fun _ => Ok.bind (fun c _ => ?_))
    · exact fin #[] numbers _ _ _ _ _ _ _ (Or.inl ⟨by simpa using n, rfl⟩) hn
    · exact fin #[] numbers _ _ _ _ _ _ _ (Or.inl ⟨by simpa using n, rfl⟩) hn

/-- The operation that a WKT text of the registry says goes between the two CRSs that its row names, whatever the ends in the text. -/
theorem n1_proj_method_operation (f : AuthorityFactory α) (row : Array (Cell α)) :
    Ok (fun o => ∃ source target, step_endpoints ⟨o, false⟩ = (some source, some target)
      ∧ AuthorityFactory.create_coordinate_reference_system.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 5).text) (Rs.idx row 6).text = .ok source
      ∧ AuthorityFactory.create_coordinate_reference_system.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 7).text) (Rs.idx row 8).text = .ok target)
      (f.proj_method_operation row) := by
  change Ok _ (AuthorityFactory.proj_method_operation.once (Gen.crs.ignf_definition.deep (999999 + 1)) f row)
  unfold AuthorityFactory.proj_method_operation.once
  refine Ok.bind (fun s hs => Ok.bind (fun t ht => Ok.bind (fun p _ => ?_)))
  obtain ⟨a, b⟩ := p
  dsimp only
  have done : ∀ o : CoordinateOperation α, ∃ source target, step_endpoints ⟨with_endpoints_of o s t, false⟩ = (some source, some target)
      ∧ AuthorityFactory.create_coordinate_reference_system.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 5).text) (Rs.idx row 6).text = .ok source
      ∧ AuthorityFactory.create_coordinate_reference_system.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 7).text) (Rs.idx row 8).text = .ok target := by
    intro o
    refine ⟨s, t, ?_, hs, ht⟩
    cases o <;> rfl
  split <;> first
    | exact Ok.pure (done _)
    | (intro v hv; cases hv)

/-- The point motions of a CRS: every operation given back is one that a row of the registry names, and it is a point motion. -/
theorem n1_get_point_motion_operations_for (f : AuthorityFactory α) (crs : GeodeticCRS α) (grids : AlternativeGridNames) :
    Ok (fun l : Array (Transformation α) => ∀ t ∈ l, t.is_point_motion = true ∧ ∃ sql params rows, f.db.query sql params = .ok rows
      ∧ ∃ row ∈ rows, AuthorityFactory.create_coordinate_operation.once (Gen.crs.ignf_definition.deep 999999) (AuthorityFactory.create f.db (Rs.idx row 0).text)
        (Rs.idx row 1).text grids = .ok (.Transformation t)) (f.get_point_motion_operations_for crs grids) := by
  change Ok _ (AuthorityFactory.get_point_motion_operations_for.once (Gen.crs.ignf_definition.deep (999999 + 1)) f crs grids)
  unfold AuthorityFactory.get_point_motion_operations_for.once
  extract_lets datum_id by_name t0 clauses0 operations0 last rest
  have last_ok : ∀ u params sql, Ok (fun l : Array (Transformation α) => ∀ t ∈ l, t.is_point_motion = true ∧ ∃ sql params rows, f.db.query sql params = .ok rows
      ∧ ∃ row ∈ rows, AuthorityFactory.create_coordinate_operation.once (Gen.crs.ignf_definition.deep 999999) (AuthorityFactory.create f.db (Rs.idx row 0).text)
        (Rs.idx row 1).text grids = .ok (.Transformation t)) (last u params sql) := by
    intro u params sql
    dsimp -zeta only [last]
    refine Ok.bind (fun rows hq => Ok.bind (fun l hl => Ok.pure ?_))
    refine Ok.loop (P := fun l : Array (Transformation α) => ∀ t ∈ l, t.is_point_motion = true ∧ ∃ sql params rows, f.db.query sql params = .ok rows
      ∧ ∃ row ∈ rows, AuthorityFactory.create_coordinate_operation.once (Gen.crs.ignf_definition.deep 999999) (AuthorityFactory.create f.db (Rs.idx row 0).text)
        (Rs.idx row 1).text grids = .ok (.Transformation t)) _ _ _ (fun o ho => absurd ho (Array.not_mem_empty o)) ?_ l hl
    intro row hr s hs
    refine Ok.bind (fun o ho => ?_)
    split
    · rename_i t
      refine Ok.ite (fun m => Ok.next ?_) (fun _ => Ok.next hs)
      intro x hx
      rcases Array.mem_push.mp hx with hx | rfl
      · exact hs x hx
      · exact ⟨m, sql, params, rows, hq, row, hr, ho⟩
    · exact Ok.next hs
  have none' : ∀ t ∈ (#[] : Array (Transformation α)), t.is_point_motion = true ∧ ∃ sql params rows, f.db.query sql params = .ok rows
      ∧ ∃ row ∈ rows, AuthorityFactory.create_coordinate_operation.once (Gen.crs.ignf_definition.deep 999999) (AuthorityFactory.create f.db (Rs.idx row 0).text)
        (Rs.idx row 1).text grids = .ok (.Transformation t) := fun o ho => absurd ho (Array.not_mem_empty o)
  have rest_ok : ∀ u t, Ok (fun l : Array (Transformation α) => ∀ t ∈ l, t.is_point_motion = true ∧ ∃ sql params rows, f.db.query sql params = .ok rows
      ∧ ∃ row ∈ rows, AuthorityFactory.create_coordinate_operation.once (Gen.crs.ignf_definition.deep 999999) (AuthorityFactory.create f.db (Rs.idx row 0).text)
        (Rs.idx row 1).text grids = .ok (.Transformation t)) (rest u t) := by
    intro u t
    clear_value last
    dsimp -zeta only [rest]
    refine Ok.bind (fun _ _ => Ok.bind (fun q _ => Ok.ite (fun _ => Ok.pure none') (fun _ => ?_)))
    exact Ok.ite (fun _ => last_ok () _ _) (fun _ => last_ok () _ _)
  clear_value rest
  split
  · exact rest_ok () _
  · exact rest_ok () _
  · exact Ok.pure none'

private theorem end_of (o : Option (Crs α)) (d : Crs α) :
    (match o with
      | some f => if ¬ (same_registered_crs f d = true) then f else (match o with | _ => d)
      | _ => (match o with | _ => d)) = d ∨
    o = some (match o with
      | some f => if ¬ (same_registered_crs f d = true) then f else (match o with | _ => d)
      | _ => (match o with | _ => d)) := by
  cases o with
  | none => exact .inl rfl
  | some f =>
    by_cases h : same_registered_crs f d = true
    · left; simp [h]
    · right; simp [h]

/-- The steps of a concatenated operation of the registry are chained from the first of the two CRSs its row names to the second: a chain with
a hole is refused, never given back. The operation goes from the CRS its first step starts from to the one its last step leads to, or, where a
step names none, between those of the row. -/
theorem n1_concatenated (f : AuthorityFactory α) (code : String) (grids : AlternativeGridNames) :
    Ok (fun c : ConcatenatedOperation α => ∃ sql row source target, f.one sql code = .ok row
      ∧ Wears c.identified f code (Rs.idx row 0).text (Rs.idx row 8)
      ∧ (∃ s, c.source = some s ∧ (s = source ∨ ((Rs.getO c.steps 0).bind fun p => (effective_endpoints p).1) = some s))
      ∧ (∃ t, c.target = some t ∧ (t = target ∨ (c.steps.back?.bind fun p => (effective_endpoints p).2) = some t))
      ∧ AuthorityFactory.create_shared_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 2).text) (Rs.idx row 3).text = .ok source
      ∧ AuthorityFactory.create_shared_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 4).text) (Rs.idx row 5).text = .ok target
      ∧ wkt_import.check_steps_chaining c.steps source target = .ok ()) (f.concatenated code grids) := by
  change Ok _ (AuthorityFactory.concatenated.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code grids)
  unfold AuthorityFactory.concatenated.once
  refine Ok.bind (fun row hr => Ok.bind (fun rows _ => Ok.bind (fun s _ => ?_)))
  dsimp only
  refine Ok.ite (fun _ v hv => by cases hv) (fun _ => Ok.bind (fun source hs => Ok.bind (fun target ht => ?_)))
  refine Ok.ite (fun _ => Ok.bind (fun steps _ => ?_)) (fun _ => ?_)
  · exact Ok.bind (fun u hu => Ok.bind (fun i hi => Ok.pure ⟨_, row, source, target, hr, wears hi, ⟨_, rfl, end_of _ _⟩, ⟨_, rfl, end_of _ _⟩, hs, ht, hu⟩))
  · exact Ok.bind (fun u hu => Ok.bind (fun i hi => Ok.pure ⟨_, row, source, target, hr, wears hi, ⟨_, rfl, end_of _ _⟩, ⟨_, rfl, end_of _ _⟩, hs, ht, hu⟩))

/-- An operation of the third table, when it is not a WKT text, goes between the two CRSs its row names, under the code asked for. It is a
conversion exactly for the five methods of EPSG that change a height into a depth, a unit or the order of the axes. -/
theorem n1_other_transformation (f : AuthorityFactory α) (code : String) (grids : AlternativeGridNames) :
    Ok (fun o => ∃ sql row, f.one sql code = .ok row ∧ (¬ ((Rs.idx row 2).text = "PROJ" ∧ (Rs.idx row 3).text = "WKT") →
      ∃ t, TransformationOf (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 0).text (Rs.idx row 17)
          ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) t.parameters t
        ∧ ((o = .Transformation t ∧ ¬ (t.method.code_space = "EPSG" ∧ t.method.code ∈ ["9843", "9844", "1068", "1069", "1104"]))
          ∨ (∃ c, o = .Conversion c ∧ c.identified = t.identified ∧ c.source = t.source ∧ c.target = t.target ∧ c.method = t.method
            ∧ c.parameters = t.parameters ∧ t.method.code_space = "EPSG" ∧ t.method.code ∈ ["9843", "9844", "1068", "1069", "1104"]))))
      (f.other_transformation code grids) := by
  change Ok _ (AuthorityFactory.other_transformation.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code grids)
  unfold AuthorityFactory.other_transformation.once
  refine Ok.bind (fun row hr => ?_)
  dsimp only
  refine Ok.ite (fun e => fun o ho => ⟨_, row, hr, fun n => absurd e n⟩) (fun _ => ?_)
  have tail : ∀ t, (TransformationOf (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 0).text (Rs.idx row 17)
          ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) t.parameters t) →
      ∀ b : Bool, (b = true ↔ t.method.code ∈ ["9843", "9844", "1068", "1069", "1104"]) → Ok (fun o => ∃ sql row, f.one sql code = .ok row ∧ (¬ ((Rs.idx row 2).text = "PROJ" ∧ (Rs.idx row 3).text = "WKT") →
      ∃ t, TransformationOf (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 0).text (Rs.idx row 17)
          ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) t.parameters t
        ∧ ((o = .Transformation t ∧ ¬ (t.method.code_space = "EPSG" ∧ t.method.code ∈ ["9843", "9844", "1068", "1069", "1104"]))
          ∨ (∃ c, o = .Conversion c ∧ c.identified = t.identified ∧ c.source = t.source ∧ c.target = t.target ∧ c.method = t.method
            ∧ c.parameters = t.parameters ∧ t.method.code_space = "EPSG" ∧ t.method.code ∈ ["9843", "9844", "1068", "1069", "1104"]))))
      (if t.method.code_space = "EPSG" ∧ b = true then Pure.pure (CoordinateOperation.Conversion ({ source_epoch := none, target_epoch := none, identified := t.identified, method := t.method, parameters := t.parameters, source := t.source, target := t.target, version := t.version, inverted := false, interpolation := none } : Conversion α))
        else Pure.pure (CoordinateOperation.Transformation t) : Except FactoryError _) := by
    intro t ht b hb
    refine Ok.ite (fun e => Ok.pure ⟨_, row, hr, fun _ => ⟨t, ht, Or.inr ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, e.1, hb.mp e.2⟩⟩⟩)
      (fun e => Ok.pure ⟨_, row, hr, fun _ => ⟨t, ht, Or.inl ⟨rfl, fun k => e ⟨k.1, hb.mpr k.2⟩⟩⟩⟩)
  have five : ∀ c : String, (match c with | "9843" | "9844" | "1068" | "1069" | "1104" => true | _ => false) = true
      ↔ c ∈ ["9843", "9844", "1068", "1069", "1104"] := by
    intro c
    split <;> simp_all
  have fin : ∀ {x : Except FactoryError (Transformation α)} {ps i} , Ok (fun t => TransformationOf (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 0).text (Rs.idx row 17)
          ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) ps t ∧ t.interpolation = i ∧ t.accuracy = accuracy_of (Rs.idx row 16)) x →
      Ok (fun t => TransformationOf (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 0).text (Rs.idx row 17)
          ((Rs.idx row 5).text, (Rs.idx row 6).text) ((Rs.idx row 7).text, (Rs.idx row 8).text) t.parameters t) x := by
    intro x ps i h t ht
    have := (h t ht).1
    exact ⟨this.1, this.2.1, this.2.2.1, rfl, this.2.2.2.2⟩
  refine Ok.bind (fun ps _ => Ok.ite (fun _ => Ok.bind (fun g _ => ?_)) (fun _ => ?_))
  · refine Ok.ite (fun _ => Ok.bind (fun t ht => ?_)) (fun _ => Ok.bind (fun c _ => Ok.bind (fun t ht => ?_)))
    · exact tail t (fin (finish_once _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) t ht) _ (five _)
    · exact tail t (fin (finish_once _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) t ht) _ (five _)
  · refine Ok.ite (fun _ => Ok.bind (fun t ht => ?_)) (fun _ => Ok.bind (fun c _ => Ok.bind (fun t ht => ?_)))
    · exact tail t (fin (finish_once _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) t ht) _ (five _)
    · exact tail t (fin (finish_once _ f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) t ht) _ (five _)

end ProjModel.N1Steps
