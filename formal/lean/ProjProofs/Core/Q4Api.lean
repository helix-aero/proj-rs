import ProjProofs.LemmasC
import ProjModel.Gen.api.context.s05
import ProjModel.Gen.api.transformer

/-! # The public API: errors, areas, the numbers of the database -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Api

open LotC

section any
variable {α : Type} [Num α]

/-- What fails on a point is told as a failure of a point: never as an input, a CRS, a search, an export or a database. The text of a missing grid is kept. -/
theorem q4_from_alternative (e : Gen.iso19111.alternatives.AlternativeError) (t : String) :
    Gen.api.error.Error.from_AlternativeError (α := α) e ≠ .InvalidInput t ∧ Gen.api.error.Error.from_AlternativeError (α := α) e ≠ .Crs t ∧
      Gen.api.error.Error.from_AlternativeError (α := α) e ≠ .NoOperation t ∧ Gen.api.error.Error.from_AlternativeError (α := α) e ≠ .Export t ∧
      Gen.api.error.Error.from_AlternativeError (α := α) e ≠ .Database t ∧
      (Gen.api.error.Error.from_AlternativeError (α := α) e = .MissingGrid t ↔ e = .MissingGrid t) ∧
      (Gen.api.error.Error.from_AlternativeError (α := α) e = .NoOperationForPoint ↔ e = .NoOperation) := by
  unfold Gen.api.error.Error.from_AlternativeError Gen.api.error.Error.from_TransformError
  cases e with
  | Fallback k => cases k <;> simp
  | _ => simp

theorem q4_parse_range (lo hi : Int) (s : String) (n : Int) (h : Rs.parseInt lo hi s = .ok n) : lo ≤ n ∧ n ≤ hi := by
  unfold Rs.parseInt at h
  dsimp only at h
  split at h
  · split at h
    · next q => cases h; exact q
    · cases h
  · cases h

/-- Reading the versions of the database: a database that does not open is an error of the database, and when a layout version is told both its numbers
are written in the table, as numbers of 32 bits. -/
theorem q4_database_metadata (c : Gen.api.context.Context α) :
    (∀ e, c.database_metadata = .error e → ∃ t, e = .Database t) ∧
      (∀ m a b, c.database_metadata = .ok m → m.layout_version = some (a, b) → (0 ≤ a ∧ a < 2 ^ 32) ∧ (0 ≤ b ∧ b < 2 ^ 32)) := by
  have me : ∀ {β ε : Type} {x : Except ε β} {f : ε → String} {e : Gen.api.error.Error},
      Except.mapError (fun x => Gen.api.catalog.database_error (α := α) (f x)) x = .error e → ∃ t, e = .Database t := by
    intro β ε x f e h
    cases x with
    | error q => cases h; exact ⟨_, rfl⟩
    | ok _ => cases h
  have be : ∀ {β γ : Type} {x : Except Gen.api.error.Error β} {k : β → Except Gen.api.error.Error γ} {e : Gen.api.error.Error},
      (x >>= k) = .error e → x = .error e ∨ ∃ a, x = .ok a ∧ k a = .error e := by
    intro β γ x k e h
    cases x with
    | error q => cases h; exact .inl rfl
    | ok a => exact .inr ⟨a, rfl, h⟩
  constructor
  · intro e h
    unfold Gen.api.context.Context.database_metadata at h
    rcases be h with h | ⟨db, _, h⟩
    · exact me h
    rcases be h with h | ⟨_, _, h⟩
    · rcases be h with h | ⟨_, _, h⟩
      · exact me h
      · cases h
    rcases be h with h | ⟨_, _, h⟩
    · rcases be h with h | ⟨_, _, h⟩
      · exact me h
      · cases h
    rcases be h with h | ⟨_, _, h⟩
    · exact me h
    rcases be h with h | ⟨_, _, h⟩
    · exact me h
    rcases be h with h | ⟨_, _, h⟩
    · exact me h
    cases h
  · intro m a b h hl
    unfold Gen.api.context.Context.database_metadata at h
    obtain ⟨db, _, h⟩ := bind_eq_ok h
    obtain ⟨u, h1, h⟩ := bind_eq_ok h
    obtain ⟨v, h2, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases h
    obtain ⟨t1, _, h1⟩ := bind_eq_ok h1
    obtain ⟨t2, _, h2⟩ := bind_eq_ok h2
    cases h1; cases h2
    have num : ∀ (t : Option String) (x : Int), (t.bind fun text : String => (Rs.parseInt 0 (2 ^ 32 - 1) text).toOption) = some x → 0 ≤ x ∧ x < 2 ^ 32 := by
      intro t x hx
      cases t with
      | none => cases hx
      | some s =>
        simp only [Option.bind_some] at hx
        cases hp : Rs.parseInt 0 (2 ^ 32 - 1) s with
        | error _ => rw [hp] at hx; cases hx
        | ok y => rw [hp] at hx; cases hx; have := q4_parse_range _ _ _ _ hp; omega
    dsimp only at hl
    rw [Option.bind_eq_some_iff] at hl
    obtain ⟨x, hx, hl⟩ := hl
    rw [Option.map_eq_some_iff] at hl
    obtain ⟨y, hy, hl⟩ := hl
    cases hl
    exact ⟨num _ _ hx, num _ _ hy⟩

end any

/-! ## Areas -/

theorem q4_up (x : ℝ) : x ≤ Gen.compat.next_up x := by
  have l0 : (0.0 : ℝ) = 0 := by norm_num
  have tiny : (0 : ℝ) ≤ Num.ofBits (1 : Int) := by
    show (0 : ℝ) ≤ Real'.ofBits 52 1023 1
    unfold Real'.ofBits; norm_num
  unfold Gen.compat.next_up
  simp only [num_isNan, num_eq, num_ofScientific, l0, Bool.false_eq_true, false_or, id_run, id_pure, num_add, num_mul, num_abs]
  split_ifs with h1 h2
  · exact le_refl _
  · rw [h2]; exact tiny
  · have : 0 ≤ |x| * (1.1102230246251568e-16 : ℝ) := by positivity
    linarith

theorem q4_down (x : ℝ) : Gen.compat.next_down x ≤ x := by
  have := q4_up (-x)
  show -(Gen.compat.next_up (-x)) ≤ x
  linarith

/-- An area of interest is refused exactly when its south is over its north. One that is accepted is never cut: the box searched holds it, and is a
little wider when the area has no width or no height. -/
theorem q4_domain_of (a : Gen.api.crs.BBox ℝ) : ((∃ d, Gen.api.transformer.domain_of a = .ok d) ↔ a.south ≤ a.north) ∧
    (∀ d, Gen.api.transformer.domain_of a = .ok d → ∃ w s e n, d.west = some w ∧ d.south = some s ∧ d.east = some e ∧ d.north = some n ∧
      w ≤ a.west ∧ a.east ≤ e ∧ s ≤ a.south ∧ a.north ≤ n) := by
  have key : a.south ≤ a.north → ∃ b, Gen.iso19111.model.BoundingBox.create a.west a.south a.east a.north = .ok b ∧
      b.west ≤ a.west ∧ a.east ≤ b.east ∧ b.south ≤ a.south ∧ a.north ≤ b.north := by
    intro h
    have u := q4_up; have d := q4_down
    unfold Gen.iso19111.model.BoundingBox.create
    simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, num_gt, not_lt.2 h]
    split_ifs <;> exact ⟨_, rfl, by first | exact le_refl _ | exact d _, by first | exact le_refl _ | exact u _,
      by first | exact le_refl _ | exact d _, by first | exact le_refl _ | exact u _⟩
  have bad : ¬ a.south ≤ a.north → ∃ t, Gen.api.transformer.domain_of a = .error t := by
    intro h
    unfold Gen.api.transformer.domain_of Gen.iso19111.model.BoundingBox.create
    simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, num_gt, not_le.1 h, ite_true]
    exact ⟨_, rfl⟩
  constructor
  · constructor
    · rintro ⟨d, hd⟩
      by_contra h
      obtain ⟨t, ht⟩ := bad h
      rw [ht] at hd; cases hd
    · intro h
      obtain ⟨b, hb, _⟩ := key h
      unfold Gen.api.transformer.domain_of; rw [hb]; exact ⟨_, rfl⟩
  · intro d hd
    by_cases h : a.south ≤ a.north
    · obtain ⟨b, hb, q⟩ := key h
      unfold Gen.api.transformer.domain_of at hd; rw [hb] at hd; cases hd
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, q⟩
    · obtain ⟨t, ht⟩ := bad h
      rw [ht] at hd; cases hd

end ProjModel.Q4Api
