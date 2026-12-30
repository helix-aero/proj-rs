import ProjProofs.Iso.M3JsonBuild

/-! # An ellipsoid and a prime meridian read from PROJJSON, on their own -/

set_option linter.unusedSimpArgs false

namespace ProjModel.S7JsonObjects

open ProjModel Gen.iso19111.json_read Gen.iso19111.model M3JsonBuild

local notation "Obj" => Gen.crs_text.Object

variable {α : Type} [Num α]

/-- A refusal of the reader is the message given, whatever was to be read, and it is never an answer. -/
theorem s7_invalid {T : Type} [Inhabited T] (message before : String) :
    invalid (α := α) (T' := T) message = .error (.Invalid message) ∧ (∀ t, invalid (α := α) (T' := T) message ≠ .ok t) ∧
      (∀ e, invalid (α := α) (T' := T) message = .error e → e.fmt (α := α) before = .ok (before ++ message)) :=
  ⟨rfl, fun _ h => (nomatch h), fun e h => by cases h; rfl⟩

theorem s7_absent (o : Obj α) (k : String) (h : ¬ contains o k = true) : get_value o k = .error (.Invalid ("Missing \"" ++ k ++ "\" key")) := by
  unfold contains at h
  unfold get_value
  cases e : o.get k with
  | none => rfl
  | some v => rw [e] at h; exact absurd rfl h

theorem s7_no_number (o : Obj α) (k : String) (h : ¬ contains o k = true) (x : α) : get_number o k ≠ .ok x := by
  unfold get_number
  rw [s7_absent o k h]
  exact fun h => nomatch h

theorem s7_no_length (o : Obj α) (k : String) (h : ¬ contains o k = true) (x : Measure α) : get_length o k ≠ .ok x := by
  unfold get_length
  rw [s7_absent o k h]
  exact fun h => nomatch h

theorem s7_step {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} :
    (∃ r, (x >>= f) = .ok r) ↔ ∃ a, x = .ok a ∧ ∃ r, f a = .ok r := by
  cases x with
  | error e => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, k⟩ => by cases h; exact k⟩

end ProjModel.S7JsonObjects
