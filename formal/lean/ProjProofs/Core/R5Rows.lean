import ProjProofs.LemmasC
import ProjModel.Gen.crs.s07

/-! # Rows of the base that become transformations; a text that calls a dictionary -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Rows

open LotC Gen.crs

variable {α : Type} [Num α]

private theorem r5_kept {β γ ε : Type} (l : List β) (g : β → Except ε (Option γ)) (body : β → Array γ → Except ε (ForInStep (Array γ)))
    (hb : ∀ b s, body b s = g b >>= fun r => match r with | some x => .ok (.yield (s.push x)) | none => .ok (.yield s)) (init out : Array γ)
    (h : forIn l init body = .ok out) : ∃ rs : List (Option γ), List.Forall₂ (fun b r => g b = .ok r) l rs ∧ out.toList = init.toList ++ rs.filterMap id := by
  induction l generalizing init with
  | nil => cases h; exact ⟨[], .nil, by simp⟩
  | cons b l ih =>
    rw [List.forIn_cons, hb] at h
    cases hg : g b with
    | error e => rw [hg] at h; cases h
    | ok r =>
      rw [hg] at h
      cases r with
      | none =>
        obtain ⟨rs, h1, h2⟩ := ih init h
        exact ⟨none :: rs, .cons hg h1, by simpa using h2⟩
      | some x =>
        obtain ⟨rs, h1, h2⟩ := ih (init.push x) h
        exact ⟨some x :: rs, .cons hg h1, by simpa using h2⟩

/-- What a dictionary gives for `file:section` holds no other call to a dictionary: no word of it is `init=...`, so the expansion ends; and it was read in a file that was found under this
name. -/
theorem r5_dictionary_section (spec : String) (l : Array String) (h : dictionary_section (α := α) spec = .ok l) :
    (∀ w ∈ l, Rs.startsWith (bare (α := α) w) (Rs.pStr "init=") = false) ∧
      ∃ file part path bytes text, Rs.splitOnce spec (Rs.pChar ':') = some (file, part) ∧ Gen.network.find_file (α := α) file = some path ∧
        Gen.network.read_file (α := α) path = .ok bytes ∧ init_section_from_text (α := α) (Rs.fromUtf8Lossy bytes) part = .ok text ∧ ∀ w ∈ l, w ∈ Rs.words text := by
  have okOr : ∀ {ε β : Type} {x : Option β} {e : ε} {b : β}, Rs.okOr x e = .ok b → x = some b := by
    intro ε β x e b h
    cases x with
    | none => cases h
    | some _ => cases h; rfl
  unfold dictionary_section at h
  obtain ⟨⟨file, part⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨path, h2, h⟩ := bind_eq_ok h
  obtain ⟨bytes, h3, h⟩ := bind_eq_ok h
  obtain ⟨text, h4, h⟩ := bind_eq_ok h
  cases h
  have m : ∀ w ∈ ((Rs.words text).filter (fun (word : String) => !(Rs.startsWith (bare (α := α) word) (Rs.pStr "init=")))).map (fun (x : String) => x),
      w ∈ Rs.words text ∧ Rs.startsWith (bare (α := α) w) (Rs.pStr "init=") = false := by
    intro w hw
    simpa [Array.mem_filter] using hw
  refine ⟨fun w hw => (m w hw).2, file, part, path, bytes, text, okOr h1, okOr h2, ?_, h4, fun w hw => (m w hw).1⟩
  revert h3
  cases Gen.network.read_file (α := α) path with
  | error _ => intro h; cases h
  | ok _ => intro h; cases h; rfl

end ProjModel.R5Rows
