import ProjProofs.LemmasC
import ProjModel.Gen.crs.s01

/-! # `crs`: what is read from the rows of the database

The answers of the database itself are not in the model: a statement here holds for every answer. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6CrsRows

open Gen.crs LotC

variable {α : Type} [Num α]

theorem ok_bind' {ε β γ : Type} (a : β) (k : β → Except ε γ) : ((Except.ok a : Except ε β) >>= k) = k a := rfl
theorem pure_ok {ε β : Type} (a : β) : (pure a : Except ε β) = .ok a := rfl
theorem throw_error {ε β : Type} (e : ε) : (throw e : Except ε β) = .error e := rfl

/-- A cell with nothing in it, or with bytes that are no text, has no value, whatever is asked for; asked for as
compulsory it is an error. -/
theorem m6_column_null (row : Gen.outside.Row α) (i : Int) (b : Array Int)
    (h : Gen.outside.Row.get_ref (α := α) row i = .ok .Null ∨ Gen.outside.Row.get_ref (α := α) row i = .ok (.Blob b)) :
    column_text_opt row i = .ok none ∧ column_f64_opt row i = .ok none ∧ column_i64_opt row i = .ok none ∧
      (∃ e, column_text row i = .error e) ∧ (∃ e, column_f64 row i = .error e) ∧ (∃ e, column_i64 row i = .error e) := by
  have h1 : column_text_opt row i = .ok none := by unfold column_text_opt; rcases h with h | h <;> rw [h] <;> rfl
  have h2 : column_f64_opt row i = .ok none := by unfold column_f64_opt; rcases h with h | h <;> rw [h] <;> rfl
  have h3 : column_i64_opt row i = .ok none := by unfold column_i64_opt; rcases h with h | h <;> rw [h] <;> rfl
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · unfold column_text; rw [h1]; exact ⟨_, rfl⟩
  · unfold column_f64; rw [h2]; exact ⟨_, rfl⟩
  · unfold column_i64; rw [h3]; exact ⟨_, rfl⟩

/-- A whole number is read as it is, as a whole number and as a text; a real one is read as it is, as a real. -/
theorem m6_column_exact (row : Gen.outside.Row α) (i n : Int) (x : α) :
    (Gen.outside.Row.get_ref (α := α) row i = .ok (.Integer n) → column_i64 row i = .ok n ∧ column_text row i = .ok (toString n)) ∧
    (Gen.outside.Row.get_ref (α := α) row i = .ok (.Real x) → column_f64 row i = .ok x) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · unfold column_i64 column_i64_opt; rw [h]; rfl
    · unfold column_text column_text_opt; rw [h]; rfl
  · intro h; unfold column_f64 column_f64_opt; rw [h]; rfl

/-- A real number is only read as a whole one when it has no fraction. -/
theorem m6_column_i64_real (row : Gen.outside.Row α) (i : Int) (x : α) (h : Gen.outside.Row.get_ref (α := α) row i = .ok (.Real x)) :
    (∃ n, column_i64 row i = .ok n) ↔ Num.eq (x - Num.trunc x) (0.0 : α) := by
  unfold column_i64 column_i64_opt
  rw [h]
  simp only [ok_bind']
  by_cases c : Num.eq (x - Num.trunc x) (0.0 : α)
  · rw [ite_eq_right (not_not.2 c)]
    exact ⟨fun _ => c, fun _ => ⟨_, rfl⟩⟩
  · rw [ite_eq_left c]
    exact ⟨fun ⟨n, h⟩ => (nomatch h), fun h => absurd h c⟩

/-- A code is accepted exactly when it fits in 32 bits, and is kept as it is. -/
theorem m6_u32_code (c : Int) : (0 ≤ c ∧ c < 2 ^ 32 → u32_code (α := α) c = .ok c) ∧
    (¬ (0 ≤ c ∧ c < 2 ^ 32) → ∃ e, u32_code (α := α) c = .error e) := by
  unfold u32_code
  constructor
  · intro h; rw [ite_eq_left (by omega)]; rfl
  · intro h; rw [ite_eq_right (by omega)]; exact ⟨_, rfl⟩

/-- A definition that tells its unit, when it is not the metre, is left as it is. -/
theorem m6_with_linear_unit (c : Gen.outside.Connection α) (code : Int) (d : String)
    (h : Rs.contains (Rs.replace d (Rs.pStr " +units=m") "") (Rs.pStr "units=") = true ∨
      Rs.contains (Rs.replace d (Rs.pStr " +units=m") "") (Rs.pStr "to_meter=") = true) : with_linear_unit c code d = .ok d := by
  unfold with_linear_unit
  dsimp only
  rw [ite_eq_left h]; rfl

/-- The list of the authorities that may be used has no empty name in it, unless it is the list that allows any. -/
theorem m6_allowed_authorities (c : Gen.outside.Connection α) (l : Array String) (h : allowed_authorities c = .ok l) :
    l = #["any"] ∨ ∀ a ∈ l, a ≠ "" := by
  unfold allowed_authorities at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  have h := Except.ok.inj h
  cases t with
  | none => exact .inl h.symm
  | some t =>
    right
    subst h
    intro a ha
    simp only [Option.map_some, Option.getD_some, Array.mem_filter] at ha
    rintro rfl
    exact absurd ha.2 (by decide)

/-- The family of a datum starts with the datum itself. -/
theorem m6_datum_family (c : Gen.outside.Connection α) (a k : String) (l : Array (String × String)) (h : datum_family c a k = .ok l) :
    l[0]? = some (a, k) := by
  unfold datum_family at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  obtain ⟨rows, -, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have h := Except.ok.inj h
  subst h
  refine array_inv_e _ _ _ _ (fun _ s => s[0]? = some (a, k)) (fun s => s[0]? = some (a, k)) rfl (fun _ h => h) ?_ hr
  intro i hi s t hs ht
  obtain ⟨p, -, ht⟩ := bind_eq_ok ht
  have ht := Except.ok.inj ht
  subst ht
  dsimp only
  have : 0 < s.size := by
    by_contra c; rw [Array.getElem?_eq_none (by omega)] at hs; cases hs
  rw [Array.getElem?_push, ite_eq_right (by omega)]; exact hs

/-- A table or an alias that is not a plain name is refused before any request is made; every blocker found in a table of
grids is one of a grid. -/
theorem m6_accuracy_rows (c : Gen.outside.Connection α) (f t : Array (String × String)) (al : Array String) (tab nick : String) :
    (safe_ident (α := α) tab = false ∨ safe_ident (α := α) nick = false → ∃ e, accuracy_rows c f t al tab nick = .error e) ∧
    (∀ l, accuracy_rows c f t al tab nick = .ok l → ∀ b ∈ l, b.grid = true) := by
  constructor
  · intro h
    unfold accuracy_rows
    rw [ite_eq_left (by rcases h with h | h <;> simp [h])]
    exact ⟨_, rfl⟩
  · intro l h
    unfold accuracy_rows at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      dsimp only at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      have h := Except.ok.inj h
      subst h
      refine array_inv_e _ _ _ _ (fun _ s => ∀ b ∈ s, b.grid = true) (fun s => ∀ b ∈ s, b.grid = true) (by simp) (fun _ h => h) ?_ hr
      intro i hi s t hs ht
      obtain ⟨p, -, ht⟩ := bind_eq_ok ht
      split at ht
      · have ht := Except.ok.inj ht; subst ht; exact hs
      · have ht := Except.ok.inj ht; subst ht
        intro b hb
        rcases Array.mem_push.1 hb with hb | rfl
        exacts [hs b hb, rfl]

/-- The blockers of a pair are those of the grids, then the others: none is lost. -/
theorem m6_blockers_of (c : Gen.outside.Connection α) (f t : Array (String × String)) (al : Array String) (l : Array (Blocker α))
    (h : blockers_of c f t al = .ok l) : ∃ g o, grid_blockers c f t al = .ok g ∧ other_blockers c f t al = .ok o ∧ l = g ++ o ∧ ∀ b ∈ g, b.grid = true := by
  unfold blockers_of at h
  obtain ⟨g, hg, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  exact ⟨g, o, hg, ho, (Except.ok.inj h).symm, (m6_accuracy_rows c f t al _ _).2 g hg⟩

/-- A geodetic CRS that is accepted is geographic or geocentric, as its type says; only a 3D one has a height, above the
ellipsoid. Any other type is refused. -/
theorem m6_geodetic_bound (c : Gen.outside.Connection α) (code : Int) (ty : String) (b : Bound α) (h : geodetic_bound c code ty = .ok b) :
    (ty = "geocentric" ∧ b.horizontal = .Geocentric ∧ b.height = .None) ∨ (ty = "geographic 2D" ∧ b.horizontal = .Geographic ∧ b.height = .None) ∨
      (ty = "geographic 3D" ∧ b.horizontal = .Geographic ∧ b.height = .Ellipsoidal) := by
  unfold geodetic_bound at h
  obtain ⟨p, -, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    have h := Except.ok.inj h; subst h
    exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    have h := Except.ok.inj h; subst h
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    have h := Except.ok.inj h; subst h
    exact .inl ⟨rfl, rfl, rfl⟩
  · cases h

/-- A compound CRS that is accepted is its horizontal CRS, a 2D one, with the height of its vertical CRS and nothing else
changed. -/
theorem m6_compound_bound (rec' : Unit → bound_of.Cycle α) (c : Gen.outside.Connection α) (code : Int) (b : Bound α)
    (h : compound_bound.once rec' c code = .ok b) :
    ∃ n b0 v, (rec' ()).crs_bound_of c n = .ok b0 ∧ 0 ≤ n ∧ n < 2 ^ 32 ∧ b0.height = .None ∧ b = { b0 with height := .Vertical "EPSG" v } := by
  unfold compound_bound.once at h
  obtain ⟨⟨a1, a2, a3, a4⟩, -, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases h
  next h0 =>
  obtain ⟨x, -, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨b0, hb, h⟩ := bind_eq_ok h
  have h1 : b0.height = .None := by
    cases k : b0.height with
    | None => rfl
    | _ => simp only [k, Bool.false_eq_true, not_false_eq_true, ite_true] at h; cases h
  simp only [h1, not_true_eq_false, ite_false] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  have h := Except.ok.inj h
  subst h
  have hv : a3 = "EPSG" := by by_contra c; exact h0 (.inr c)
  subst hv
  have hr : 0 ≤ n ∧ n < 2 ^ 32 := by
    by_cases k : 0 ≤ x ∧ x < 2 ^ 32
    · rw [(m6_u32_code (α := α) x).1 k] at hn; cases hn; exact k
    · obtain ⟨e, he⟩ := (m6_u32_code (α := α) x).2 k; rw [he] at hn; cases hn
  refine ⟨n, b0, a4, hb, hr.1, hr.2, h1, rfl⟩

end ProjModel.M6CrsRows
