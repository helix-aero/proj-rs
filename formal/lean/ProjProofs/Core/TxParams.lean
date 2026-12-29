import ProjProofs.Reals
import ProjModel.Gen.engine.s00

/-! # The parameter list of a PROJ string, and `+datum=` -/

namespace ProjModel.TxParams

open ProjModel Gen.engine

variable {α : Type} [Num α]

/-- The item `append` adds. -/
def added (text : String) (visible : Bool) : Item :=
  match Rs.splitOnce text (Rs.pChar '=') with
  | some (key, value) => { key := key, value := some value, text := text, visible := visible, used := false }
  | none => { key := text, value := none, text := text, visible := visible, used := false }

theorem append_items (p : Params) (text : String) (visible : Bool) :
    (Params.append (α := α) p text visible).2.items = p.items.push (added text visible) := by
  unfold Params.append added
  dsimp only
  cases Rs.splitOnce text (Rs.pChar '=') <;> rfl

/-- A parameter added at the end is found only when it is visible and no visible one before it has its name: it never
replaces one that is there. -/
theorem tx_append_first_wins (p : Params) (text : String) (visible : Bool) (key : String) :
    Params.lookup (α := α) (Params.append (α := α) p text visible).2 key
      = (Params.lookup (α := α) p key).or
          (if visible = true ∧ (added text visible).key = key then some (added text visible) else none) := by
  unfold Params.lookup
  rw [append_items, Array.find?_push]
  congr 1
  have : (added text visible).visible = visible := by
    unfold added; cases Rs.splitOnce text (Rs.pChar '=') <;> rfl
  simp [this]

/-- After `remove`, the name is not found any more, and every other name is found as before. -/
theorem tx_remove_exact (p : Params) (key other : String) :
    Params.lookup (α := α) (Params.remove (α := α) p key) other
      = if other = key then none else Params.lookup (α := α) p other := by
  unfold Params.lookup Params.remove
  dsimp only [Id.run]
  change Array.find? _ (Array.filter _ _) = _
  rw [Array.find?_filter]
  split
  · next h =>
    subst h
    rw [Array.find?_eq_none]
    intro x _
    simp
    intro h1 _; exact h1
  · next h =>
    congr 1
    funext x
    by_cases hx : x.key = other
    · simp [hx, h]
    · simp [hx]

/-- Without `+datum=` nothing is added. -/
theorem tx_no_datum_unchanged (p : Params) (h : Params.text (α := α) p "datum" = none) :
    expand_datum (α := α) p = .ok p := by
  unfold expand_datum
  dsimp only
  rw [h]; rfl

theorem unknown_datum (p : Params) (name : String) (h : Params.text (α := α) p "datum" = some name)
    (h2 : datum_record (α := α) name = none) : expand_datum (α := α) p = .error (.IllegalValue "datum") := by
  unfold expand_datum
  dsimp only
  rw [h]
  dsimp only [Option.map_some]
  rw [h2]; rfl

theorem known_datum (p : Params) (name ellps : String) (shift : DatumShift)
    (h : Params.text (α := α) p "datum" = some name) (h2 : datum_record (α := α) name = some (ellps, shift)) :
    ∃ t v w, expand_datum (α := α) p
      = .ok (Params.append (α := α) (Params.append (α := α) p ("ellps=" ++ ellps) v).2 t w).2 := by
  unfold expand_datum
  dsimp only
  rw [h]
  dsimp only [Option.map_some]
  rw [h2]
  cases shift <;> exact ⟨_, _, _, rfl⟩

/-- `+datum=` is refused exactly when a visible one names a datum that is not in the table. -/
theorem tx_datum_refused_iff (p : Params) :
    (∃ e, expand_datum (α := α) p = .error e)
      ↔ ∃ name, Params.text (α := α) p "datum" = some name ∧ datum_record (α := α) name = none := by
  constructor
  · rintro ⟨e, he⟩
    cases h : Params.text (α := α) p "datum" with
    | none => rw [tx_no_datum_unchanged p h] at he; cases he
    | some name =>
      cases h2 : datum_record (α := α) name with
      | none => exact ⟨name, rfl, h2⟩
      | some r =>
        obtain ⟨t, v, w, hk⟩ := known_datum (α := α) p name r.1 r.2 h h2
        rw [hk] at he; cases he
  · rintro ⟨name, h, h2⟩
    exact ⟨_, unknown_datum p name h h2⟩

/-- What `+datum=` adds never replaces a parameter that is there: `+ellps`, `+towgs84` and `+nadgrids` of the caller
win over those of the datum, wherever they stand. -/
theorem tx_datum_caller_wins (p q : Params) (h : expand_datum (α := α) p = .ok q) (key : String) (i : Item)
    (hk : Params.lookup (α := α) p key = some i) : Params.lookup (α := α) q key = some i := by
  have step : ∀ (p : Params) text v, Params.lookup (α := α) p key = some i →
      Params.lookup (α := α) (Params.append (α := α) p text v).2 key = some i := by
    intro p text v h; rw [tx_append_first_wins, h]; rfl
  cases h1 : Params.text (α := α) p "datum" with
  | none => rw [tx_no_datum_unchanged p h1] at h; cases h; exact hk
  | some name =>
    cases h2 : datum_record (α := α) name with
    | none => rw [unknown_datum p name h1 h2] at h; cases h
    | some r =>
      obtain ⟨t, v, w, hq⟩ := known_datum (α := α) p name r.1 r.2 h1 h2
      rw [hq] at h
      cases h
      exact step _ _ _ (step _ _ _ hk)

/-- The truth value of a switch: absent, no; without value, empty, or a value that starts with `T` or `t`, yes; with
`F` or `f`, no; anything else is refused, never read as yes or no. -/
theorem tx_switch_exact (p : Params) (key : String) :
    (Params.switch (α := α) p key).toOption
      = match Params.lookup (α := α) p key with
        | none => some false
        | some i => match (Rs.bytes (i.value.getD "")).toList with
          | [] => some true
          | b :: _ => if b = 84 ∨ b = 116 then some true else if b = 70 ∨ b = 102 then some false else none := by
  unfold Params.switch Params.read
  cases Params.lookup (α := α) p key with
  | none => rfl
  | some i =>
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    cases hb : (Rs.bytes (i.value.getD "")).toList with
    | nil =>
      have : Rs.getO (Rs.bytes (i.value.getD "")) 0 = none := by
        unfold Rs.getO; simp [← Array.getElem?_toList, hb]
      simp only [this]; rfl
    | cons b l =>
      have : Rs.getO (Rs.bytes (i.value.getD "")) 0 = some b := by
        unfold Rs.getO; simp [← Array.getElem?_toList, hb]
      simp only [this]
      split
      · next h => cases h
      · next h => cases h; rfl
      · next h => cases h; rfl
      · next h => cases h; rfl
      · next h => cases h; rfl
      · next h1 h2 h3 h4 h5 =>
        cases h5
        rw [ite_eq_right (by rintro (rfl | rfl) <;> simp_all), ite_eq_right (by rintro (rfl | rfl) <;> simp_all)]
        rfl

end ProjModel.TxParams
