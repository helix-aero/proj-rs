import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s04

/-! # What the readers of `json.rs` take from a PROJJSON object: names, identifiers, datums, coordinate systems -/

namespace ProjModel.M3JsonLenient

open ProjModel

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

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

end ProjModel.M3JsonLenient
