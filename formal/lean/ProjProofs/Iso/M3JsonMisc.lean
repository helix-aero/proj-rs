import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.crs_text
import ProjModel.Gen.projections.models.json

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

/-- An operation has an id exactly when it has an identifier. -/
theorem m3_operation_ident (o : CoordinateOperation α) : operation_ident o = Ident.Has ↔ o.identifiers.size ≠ 0 := by
  unfold operation_ident ident
  simp [Array.isEmpty]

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

/-! ### Conversions, projected CRSs, ensembles -/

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
