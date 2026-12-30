import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.projections.models.json
import ProjModel.Gen.iso19111.json.s06

/-! # Values, codes, axes and conversions read by `json.rs`, and the accessors of the two JSON values -/

namespace ProjModel.M3JsonMisc

open ProjModel Gen.iso19111.json Gen.iso19111.model

local notation "Obj" => Gen.crs_text.Object
local notation "Val" => Gen.crs_text.Value
local notation "Js" => Gen.projections.models.json.Value

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem okOr_ok {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some y => cases h; rfl

/-! ### Accessors -/

theorem m3_as_str (v : Val α) (s : String) : v.as_str = some s ↔ v = .String s := by
  unfold Gen.crs_text.Value.as_str
  cases v <;> simp

theorem m3_as_array (v : Val α) (a : Array (Val α)) : v.as_array = some a ↔ v = .Array a := by
  unfold Gen.crs_text.Value.as_array
  cases v <;> simp

theorem m3_as_object (v : Val α) (o : Obj α) : v.as_object = some o ↔ v = .Object o := by
  unfold Gen.crs_text.Value.as_object
  cases v <;> simp

/-- A number, or a string that holds one: nothing else has a value. -/
theorem m3_as_f64 (v : Val α) (x : α) (h : v.as_f64 = some x) :
    v = .Number x ∨ ∃ s, v = .String s ∧ (Rs.parseF s : Except Unit α).toOption = some x := by
  unfold Gen.crs_text.Value.as_f64 at h
  split at h
  · cases h; exact .inl rfl
  · exact .inr ⟨_, rfl, h⟩
  · cases h

theorem m3_model_as_f64 (v : Js α) (x : α) : v.as_f64 = some x ↔ v = .Number x := by
  unfold Gen.projections.models.json.Value.as_f64
  cases v <;> simp

theorem m3_model_as_str (v : Js α) (s : String) : v.as_str = some s ↔ v = .String s := by
  unfold Gen.projections.models.json.Value.as_str
  cases v <;> simp

theorem m3_model_as_array (v : Js α) (a : Array (Js α)) : v.as_array = some a ↔ v = .Array a := by
  unfold Gen.projections.models.json.Value.as_array
  cases v <;> simp

theorem m3_model_as_object (v : Js α) (a : Array (String × Js α)) : v.as_object = some a ↔ v = .Object a := by
  unfold Gen.projections.models.json.Value.as_object
  cases v <;> simp

/-- `eat` takes exactly the byte expected, after the blanks. -/
theorem m3_json_eat (p q : Gen.crs_text.JsonParser) (b : ℤ) : Gen.crs_text.JsonParser.eat (α := α) p b = .ok q ↔
    Rs.getO (Gen.crs_text.JsonParser.skip (α := α) p).bytes (Gen.crs_text.JsonParser.skip (α := α) p).index = some b ∧
    q = { Gen.crs_text.JsonParser.skip (α := α) p with index := (Gen.crs_text.JsonParser.skip (α := α) p).index + 1 } := by
  unfold Gen.crs_text.JsonParser.eat Gen.crs_text.JsonParser.peek
  simp only [Id.run, pure, Except.pure]
  split
  · next h =>
    constructor
    · intro k; cases k; exact ⟨h, rfl⟩
    · rintro ⟨-, rfl⟩; rfl
  · next h =>
    constructor
    · intro k; cases k
    · rintro ⟨k, -⟩; exact absurd k h

/-! ### Codes and versions -/

/-- A code written as text is kept as written. -/
theorem m3_json_code_text (s : String) : json_code (α := α) (.String s) = .ok s := rfl

/-- A whole number is printed without decimals. -/
theorem m3_json_code_number (x : α) (h : Num.eq (x - Num.trunc x) (0.0 : α)) :
    json_code (α := α) (.Number x) = .ok (Num.fixed 0 x) := by
  unfold json_code Gen.crs_text.Value.as_str Gen.crs_text.Value.as_f64
  simp [Rs.okOr, bind, Except.bind, pure, Except.pure, h]

/-- A code is a text or a number. -/
theorem m3_json_code_refuses (b : Bool) (a : Array (Val α)) (o : Obj α) :
    (∃ e, json_code (α := α) .Null = .error e) ∧ (∃ e, json_code (α := α) (.Bool b) = .error e) ∧
    (∃ e, json_code (.Array a) = .error e) ∧ ∃ e, json_code (.Object o) = .error e :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem m3_json_version_text (s : String) : json_version (α := α) (.String s) = some s := rfl

/-- The name is the one written, `unnamed` when there is none. -/
theorem m3_optional_name (o : Obj α) (s : String) (h : o.get "name" = some (.String s)) : optional_name o = s := by
  unfold optional_name
  rw [h]
  rfl

theorem m3_optional_name_absent (o : Obj α) (h : o.get "name" = none) : optional_name o = "unnamed" := by
  unfold optional_name
  rw [h]
  rfl

/-- An operation has an id exactly when it has an identifier. -/
theorem m3_operation_ident (o : CoordinateOperation α) : operation_ident o = Ident.Has ↔ o.identifiers.size ≠ 0 := by
  unfold operation_ident ident
  simp [Array.isEmpty]

/-! ### Units and axes -/

/-- A unit is a name or an object. -/
theorem m3_read_unit_value (v : Val α) (u : UnitOfMeasure α) (h : read_unit_value v = .ok u) :
    (∃ s, v = .String s ∧ named_unit s none = .ok u) ∨ ∃ o, v = .Object o ∧ read_unit o = .ok u := by
  unfold read_unit_value at h
  split at h
  · exact .inl ⟨_, rfl, h⟩
  · exact .inr ⟨_, rfl, h⟩
  all_goals cases h

/-- An axis with a direction and without a unit takes the unit of its system. -/
theorem m3_read_axis_default (o : Obj α) (u : UnitOfMeasure α) (h : o.get "unit" = none) (d : String)
    (hd : (o.get "direction").bind (Gen.crs_text.Value.as_str (α := α)) = some d) :
    ∃ a, read_axis o u = .ok a ∧ a.unit = u := by
  unfold read_axis
  rw [h, hd]
  exact ⟨_, rfl, rfl⟩

/-- An axis with a unit has that one, whatever the unit of its system. -/
theorem m3_read_axis_unit (o : Obj α) (d : UnitOfMeasure α) (v : Val α) (a : Axis α) (h : o.get "unit" = some v)
    (k : read_axis o d = .ok a) : read_unit_value v = .ok a.unit := by
  unfold read_axis at k
  rw [h] at k
  obtain ⟨_, -, k⟩ := bind_ok k
  obtain ⟨u, hu, k⟩ := bind_ok k
  cases k
  exact hu

/-- The direction written is kept. -/
theorem m3_read_json_axis (o : Obj α) (s : String) (a : Axis α) (h : o.get "direction" = some (.String s))
    (k : read_json_axis o = .ok a) : a.direction = s := by
  unfold read_json_axis at k
  rw [h] at k
  dsimp only at k
  split at k
  · obtain ⟨u, hu, k⟩ := bind_ok k
    cases k
    rfl
  · cases k
    rfl

theorem loop_size {β σ ε : Type} (l : Array β) (a b : Array σ) (f : β → Array σ → Except ε (ForInStep (Array σ)))
    (h : forIn l a f = .ok b) (hf : ∀ x s r, f x s = .ok r → ∃ t, r = ForInStep.yield (s.push t)) :
    b.size = a.size + l.size := by
  rw [← Array.forIn_toList] at h
  rw [← Array.length_toList (xs := l)]
  generalize l.toList = l at h
  induction l generalizing a with
  | nil => rw [List.forIn_nil] at h; cases h; rfl
  | cons c l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := bind_ok h
    obtain ⟨t, rfl⟩ := hf c a r h1
    have k := ih (a.push t) h2
    rw [k, Array.size_push, List.length_cons]
    omega

/-- One axis per item of the array: none is dropped. -/
theorem m3_read_axes (o : Obj α) (p : Array (Axis α)) (h : read_axes o = .ok p) :
    ∃ l, o.get "axis" = some (.Array l) ∧ p.size = l.size := by
  unfold read_axes at h
  split at h
  · next l e =>
    obtain ⟨s, hs, h⟩ := bind_ok h
    cases h
    have k := loop_size _ _ _ _ hs (by
      intro x s r hr
      split at hr
      · obtain ⟨a, -, hr⟩ := bind_ok hr
        cases hr
        exact ⟨_, rfl⟩
      · cases hr)
    refine ⟨l, ?_, by simpa using k⟩
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.mp e
    rw [hv, (m3_as_array v l).mp e]
  · cases h

/-! ### Conversions, projected CRSs, ensembles -/

/-- A conversion has the method of its object, read by `read_method`. -/
theorem m3_read_conversion (o : Obj α) (db : Db) (c : Conversion α) (h : read_conversion o db = .ok c) :
    ∃ m q, (o.get "method").bind Gen.crs_text.Value.as_object = some m ∧ read_method m db = .ok (c.method, q) := by
  unfold read_conversion at h
  obtain ⟨m, hm, h⟩ := bind_ok h
  obtain ⟨⟨a, q⟩, ha, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨p, -, h⟩ := bind_ok h
  obtain ⟨i, -, h⟩ := bind_ok h
  split at h <;> cases h <;> exact ⟨m, q, okOr_ok hm, ha⟩

/-- A projected CRS has the geographic base and the conversion of its object. -/
theorem m3_read_projected (o : Obj α) (db : Db) (c : Crs α) (h : read_projected o db = .ok c) :
    ∃ b v g x p, (o.get "base_crs").bind Gen.crs_text.Value.as_object = some b ∧ read_geographic b db = .ok g ∧
      (o.get "conversion").bind Gen.crs_text.Value.as_object = some v ∧ read_conversion v db = .ok x ∧
      c = .Projected p ∧ p.base = .Geographic g ∧ p.conversion = x := by
  unfold read_projected at h
  obtain ⟨b, hb, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨g, hg, h⟩ := bind_ok h
  obtain ⟨v, hv, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨s, -, h⟩ := bind_ok h
  obtain ⟨i, -, h⟩ := bind_ok h
  split at h <;> cases h <;> exact ⟨b, v, g, x, _, okOr_ok hb, hg, okOr_ok hv, hx, rfl, rfl, rfl⟩

/-- Only a JSON object of type `ProjectedCRS` is read. -/
theorem m3_lenient_projected_json (t : String) (db : Db) (c : Crs α) (h : lenient_projected_json t db = .ok c) :
    ∃ o, Gen.crs_text.parse_json (α := α) t = .ok (.Object o) ∧ required_str o "type" = .ok "ProjectedCRS" ∧
      read_projected o db = .ok c := by
  unfold lenient_projected_json at h
  obtain ⟨v, hv, h1⟩ := bind_ok h
  obtain ⟨o, ho, h2⟩ := bind_ok h1
  obtain ⟨s, hs, h3⟩ := bind_ok h2
  clear h h1 h2
  dsimp only at h3
  split at h3
  · cases h3
  next k =>
  rw [(m3_as_object v o).mp (okOr_ok ho)] at hv
  refine ⟨o, ?_, by rw [hs]; simpa using k, h3⟩
  cases e : Gen.crs_text.parse_json (α := α) t with
  | error x => rw [e] at hv; cases hv
  | ok w => rw [e] at hv; cases hv; rfl

/-- What the database holds is a user object, except an extent and a unit. -/
theorem m3_user_object_of (x : Gen.iso19111.factory.AuthorityObject α) : (∃ u, user_object_of x = .ok u) ↔
    (∀ e, x ≠ .Extent e) ∧ ∀ u, x ≠ .Unit u := by
  unfold user_object_of
  cases x with
  | Datum d => cases d <;> simp [pure, Except.pure]
  | _ => simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- `AUTO:42001` takes a longitude from -180 included to 180 excluded. -/
theorem m3_auto_conversion_utm (x y : ℝ) (c : Conversion ℝ) (h : auto_conversion (α := ℝ) 42001 x y = .ok c) :
    -180 ≤ x ∧ x < 180 := by
  by_contra n
  have k : ¬ (x ≥ (-180.0 : ℝ) ∧ x < (180.0 : ℝ)) := by
    intro k
    apply n
    constructor
    · have := k.1; norm_num at this; linarith
    · have := k.2; norm_num at this; linarith
  unfold auto_conversion at h
  split at h
  · simp only [ite_eq_left k] at h
    cases h
  all_goals simp_all

/-- The `AUTO` projections are 42001 to 42005. -/
theorem m3_auto_conversion_method (m : ℤ) (x y : α) (c : Conversion α) (h : auto_conversion m x y = .ok c) :
    42001 ≤ m ∧ m ≤ 42005 := by
  unfold auto_conversion at h
  dsimp only at h
  split at h
  all_goals try (constructor <;> norm_num; done)
  cases h

end ProjModel.M3JsonMisc
