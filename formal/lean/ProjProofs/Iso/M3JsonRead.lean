import ProjProofs.Reals
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s03

/-! # The strict PROJJSON reader: what each member may be, and what is refused -/

namespace ProjModel.M3JsonRead

open ProjModel Gen.iso19111.json_read Gen.iso19111.model

variable {α : Type} [Num α]

local notation "Obj" => Gen.crs_text.Object
local notation "Val" => Gen.crs_text.Value

theorem m3_contains_iff (o : Obj α) (k : String) : contains o k = true ↔ ∃ v, o.get k = some v := by
  unfold contains; exact Option.isSome_iff_exists

theorem m3_get_value_ok (o : Obj α) (k : String) (v : Val α) : get_value o k = .ok v ↔ o.get k = some v := by
  unfold get_value invalid
  cases o.get k <;> simp

/-- A missing key is told by its name. -/
theorem m3_get_value_missing (o : Obj α) (k : String) (h : o.get k = none) :
    get_value o k = .error (.Invalid ("Missing \"" ++ k ++ "\" key")) := by
  unfold get_value invalid; simp [h]

theorem m3_get_value_cases (o : Obj α) (k : String) :
    (o.get k = none ∧ ∃ e, get_value o k = .error e) ∨ ∃ v, o.get k = some v ∧ get_value o k = .ok v := by
  cases h : o.get k with
  | none => exact .inl ⟨rfl, _, m3_get_value_missing o k h⟩
  | some v => exact .inr ⟨v, rfl, (m3_get_value_ok o k v).2 h⟩

/-- A number is read only from a JSON number: neither a text that looks like one nor `null`. -/
theorem m3_get_number_ok (o : Obj α) (k : String) (x : α) : get_number o k = .ok x ↔ o.get k = some (.Number x) := by
  unfold get_number
  rcases m3_get_value_cases o k with ⟨h, e, h'⟩ | ⟨v, h, h'⟩
  · simp [h, h', bind, Except.bind]
  · cases v <;> simp [h, h', bind, Except.bind, pure, Except.pure, invalid]

theorem m3_get_string_ok (o : Obj α) (k : String) (x : String) : get_string o k = .ok x ↔ o.get k = some (.String x) := by
  unfold get_string
  rcases m3_get_value_cases o k with ⟨h, e, h'⟩ | ⟨v, h, h'⟩
  · simp [h, h', bind, Except.bind]
  · cases v <;> simp [h, h', bind, Except.bind, pure, Except.pure, invalid]

theorem m3_get_object_ok (o : Obj α) (k : String) (x : Obj α) : get_object o k = .ok x ↔ o.get k = some (.Object x) := by
  unfold get_object
  rcases m3_get_value_cases o k with ⟨h, e, h'⟩ | ⟨v, h, h'⟩
  · simp [h, h', bind, Except.bind]
  · cases v <;> simp [h, h', bind, Except.bind, pure, Except.pure, invalid]

theorem m3_get_array_ok (o : Obj α) (k : String) (x : Array (Val α)) :
    get_array o k = .ok x ↔ o.get k = some (.Array x) := by
  unfold get_array
  rcases m3_get_value_cases o k with ⟨h, e, h'⟩ | ⟨v, h, h'⟩
  · simp [h, h', bind, Except.bind]
  · cases v <;> simp [h, h', bind, Except.bind, pure, Except.pure, invalid]

/-- An optional number that is absent is `none`; one that is there must be a number, it is never dropped. -/
theorem m3_get_optional_number_none (o : Obj α) (k : String) : get_optional_number o k = .ok none ↔ o.get k = none := by
  unfold get_optional_number contains
  cases h : o.get k with
  | none => simp
  | some v => cases h2 : get_number o k <;> simp [Except.map]

theorem m3_get_optional_number_some (o : Obj α) (k : String) (x : α) :
    get_optional_number o k = .ok (some x) ↔ o.get k = some (.Number x) := by
  rw [← m3_get_number_ok]
  unfold get_optional_number contains
  cases h : o.get k with
  | none => simp [show get_number o k ≠ .ok x from by rw [Ne, m3_get_number_ok, h]; simp]
  | some v => cases h2 : get_number o k <;> simp [Except.map]

theorem m3_anchor_epoch_none (o : Obj α) : Reader.anchor_epoch o = .ok none ↔ o.get "anchor_epoch" = none :=
  m3_get_optional_number_none o _

theorem m3_anchor_epoch_some (o : Obj α) (x : α) :
    Reader.anchor_epoch o = .ok (some x) ↔ o.get "anchor_epoch" = some (.Number x) :=
  m3_get_optional_number_some o _ x

theorem m3_anchor_none (o : Obj α) : Reader.anchor o = .ok none ↔ o.get "anchor" = none := by
  unfold Reader.anchor contains
  cases h : o.get "anchor" with
  | none => simp [pure, Except.pure]
  | some v => cases h2 : get_string o "anchor" <;> simp [bind, Except.bind, pure, Except.pure]

theorem m3_anchor_some (o : Obj α) (x : String) :
    Reader.anchor o = .ok (some x) ↔ o.get "anchor" = some (.String x) := by
  rw [← m3_get_string_ok]
  unfold Reader.anchor contains
  cases h : o.get "anchor" with
  | none =>
    simp [pure, Except.pure, show get_string o "anchor" ≠ .ok x from by rw [Ne, m3_get_string_ok, h]; simp]
  | some v => cases h2 : get_string o "anchor" <;> simp [bind, Except.bind, pure, Except.pure]

/-- The code of an `id` is a text, kept as it is, or a whole number, written without a decimal point. -/
theorem m3_code_text_ok (v : Val α) (s : String) : code_text v = .ok s ↔
    v = .String s ∨ ∃ x, v = .Number x ∧ is_integral x = true ∧ s = Num.fixed 0 x := by
  unfold code_text invalid
  cases v with
  | Number x =>
    by_cases h : is_integral x = true
    · simp [h, @eq_comm _ s]
    · simp [h]
  | _ => simp

/-- Over the reals, `is_integral` is: an integer that an `i32` holds. -/
theorem m3_is_integral_iff (x : ℝ) :
    is_integral x = true ↔ ∃ n : ℤ, x = n ∧ -2147483648 ≤ n ∧ n ≤ 2147483647 := by
  unfold is_integral
  simp only [Bool.and_eq_true, decide_eq_true_eq, num_eq, num_ofInt]
  constructor
  · rintro ⟨⟨h, h1⟩, h2⟩
    have h : x = Num.trunc x := by norm_num at h; linarith
    have : ∃ n : ℤ, x = n := by
      change x = Real'.trunc x at h
      unfold Real'.trunc at h
      split at h <;> exact ⟨_, h⟩
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨n, rfl, h1, h2⟩
    have : (Num.trunc (n : ℝ) : ℝ) = n := by
      change Real'.trunc (n : ℝ) = n
      unfold Real'.trunc
      split <;> simp
    refine ⟨⟨by rw [this]; norm_num, ?_⟩, ?_⟩ <;> norm_num <;> exact_mod_cast ‹_›

/-- A `code` with a fraction, or out of the range of an `i32`, is refused. -/
theorem m3_code_text_refuses (x : ℝ) (h : ¬ ∃ n : ℤ, x = n ∧ -2147483648 ≤ n ∧ n ≤ 2147483647) :
    ∃ e, code_text (α := ℝ) (.Number x) = .error e := by
  rw [← m3_is_integral_iff] at h
  unfold code_text invalid
  simp [h]

theorem m3_get_integer_refuses (o : Obj ℝ) (k : String) (x : ℝ) (hk : o.get k = some (.Number x))
    (h : ¬ ∃ n : ℤ, x = n ∧ -2147483648 ≤ n ∧ n ≤ 2147483647) :
    get_integer o k = .error (.Invalid ("The value of \"" ++ k ++ "\" should be an integer")) := by
  rw [← m3_is_integral_iff] at h
  unfold get_integer invalid
  simp [(m3_get_value_ok o k _).2 hk, h, bind, Except.bind]

/-- A measure needs both its value, a number, and its unit. -/
theorem m3_get_measure_ok (o : Obj α) (m : Measure α) : get_measure o = .ok m ↔
    o.get "value" = some (.Number m.value) ∧ get_unit o "unit" = .ok m.unit := by
  rw [← m3_get_number_ok]
  unfold get_measure
  obtain ⟨v, u⟩ := m
  cases h : get_number o "value" <;> cases h2 : get_unit o "unit" <;>
    simp [bind, Except.bind, pure, Except.pure]

/-- A length written as a bare number is in metres; otherwise it is an object with a value and a unit. -/
theorem m3_get_length_ok (o : Obj α) (k : String) (m : Measure α) : get_length o k = .ok m ↔
    (∃ x, o.get k = some (.Number x) ∧ m = ⟨x, UnitOfMeasure.metre⟩)
      ∨ ∃ i, o.get k = some (.Object i) ∧ get_measure i = .ok m := by
  unfold get_length
  rcases m3_get_value_cases o k with ⟨h, e, h'⟩ | ⟨v, h, h'⟩
  · simp [h, h', bind, Except.bind]
  · cases v <;> simp [h, h', bind, Except.bind, pure, Except.pure, invalid, eq_comm]

/-- The longitude of a meridian written as a bare number is in degrees; otherwise it is an object with a unit. -/
theorem m3_build_meridian_ok (o : Obj α) (m : Measure α) : Reader.build_meridian o = .ok ⟨m⟩ ↔
    (∃ x, o.get "longitude" = some (.Number x) ∧ m = ⟨x, UnitOfMeasure.degree⟩)
      ∨ ∃ i, o.get "longitude" = some (.Object i) ∧ get_measure i = .ok m := by
  unfold Reader.build_meridian
  rcases m3_get_value_cases o "longitude" with ⟨h, e, h'⟩ | ⟨v, h, h'⟩
  · simp [h, h', bind, Except.bind]
  · cases v with
    | Object i =>
      cases h2 : get_measure i <;> simp [h, h', h2, bind, Except.bind, pure, Except.pure]
    | _ => simp [h, h', bind, Except.bind, pure, Except.pure, invalid, eq_comm]

/-- Without the key the accuracy is unknown; with it, its text is kept even if it is not a number. -/
theorem m3_accuracy_of_ok (o : Obj α) (a : Option α) (t : Option String) : accuracy_of o = .ok (a, t) ↔
    (o.get "accuracy" = none ∧ a = none ∧ t = none)
      ∨ ∃ s, o.get "accuracy" = some (.String s) ∧ t = some s ∧ a = (Rs.parseF s : Except Unit α).toOption := by
  unfold accuracy_of contains
  cases h : o.get "accuracy" with
  | none => simp [pure, Except.pure, eq_comm]
  | some v =>
    cases h2 : get_string o "accuracy" with
    | error e =>
      have : ∀ s, v ≠ .String s := by
        rintro s rfl
        rw [(m3_get_string_ok o _ s).2 h] at h2; cases h2
      simp [this, bind, Except.bind]
    | ok s =>
      have : v = .String s := by
        have := (m3_get_string_ok o _ s).1 h2
        rw [h] at this; exact Option.some.inj this
      subst this
      simp [bind, Except.bind, pure, Except.pure, eq_comm, and_comm]

/-- Setting the names and codes of a geodetic CRS keeps its kind, and what the kinds say of it otherwise. -/
theorem m3_set_geodetic_identified (c : GeodeticCRS α) (i j : Identified α) :
    set_geodetic_identified (set_geodetic_identified c i) j = set_geodetic_identified c j := by
  unfold set_geodetic_identified
  cases c <;> rfl

end ProjModel.M3JsonRead
