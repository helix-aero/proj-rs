import ProjProofs.LemmasC
import ProjProofs.Core.M6Projsync
import ProjModel.Gen.gie
import ProjModel.Gen.crs.s01
import ProjModel.Gen.engine.s00

/-! # `gie`, `crs`, `engine`: comments, sections and messages

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Cut

open LotC

variable {α : Type} [Num α]

/-- The first piece of a cut text is there, and holds no cutting letter. -/
theorem first_piece (c : Char) (s : String) : ∃ p, Rs.getO (Rs.split s (Rs.pChar c)) 0 = some p ∧ c ∉ p.toList := by
  have hs : ∃ p, (Rs.split s (Rs.pChar c))[0]? = some p := by
    unfold Rs.split Rs.splitGo
    cases s.length with
    | zero => exact ⟨_, rfl⟩
    | succ n => dsimp only; split <;> exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hs
  refine ⟨p, hp, fun hc => ?_⟩
  have := M6Projsync.split_pieces (fun x => x == c) s p (Array.mem_of_getElem? hp)
  simpa using (this c hc).1

/-- A line of a test file without its comment has no `#` left. -/
theorem n6_strip_comment (line : String) : '#' ∉ (Gen.gie.strip_comment (α := α) line).toList := by
  obtain ⟨p, h1, h2⟩ := first_piece '#' line
  unfold Gen.gie.strip_comment
  rw [h1]; exact h2

/-- The text of a section of an init file: words with one blank between them, and no `<`, so nothing of the next section. -/
theorem n6_init_section (text sec t : String) (h : Gen.crs.init_section_from_text (α := α) text sec = .ok t) :
    ∃ b : String, t = Rs.join (Rs.words b) " " ∧ '<' ∉ b.toList := by
  unfold Gen.crs.init_section_from_text at h
  dsimp only at h
  obtain ⟨first, _, h⟩ := bind_eq_ok h
  obtain ⟨body, _, h⟩ := bind_eq_ok h
  cases h
  obtain ⟨p, h1, h2⟩ := first_piece '<' body
  exact ⟨p, by rw [h1]; rfl, h2⟩

/-- The text of an error of creation: it is never refused, it is put after what was there, and it holds the word it is about. -/
theorem n6_create_error (e : Gen.engine.CreateError) :
    (∃ s, ∀ f, Gen.engine.CreateError.fmt (α := α) e f = .ok (f ++ s) ∧
      (∀ w, (e = .UnknownProj w ∨ e = .UnknownParameter w ∨ e = .IllegalValue w ∨ e = .MissingArgument w ∨ e = .Unsupported w ∨ e = .NoInverse w ∨ e = .Syntax w ∨
        ∃ c, e = .Rejected c w) → ∃ a b, s = a ++ w ++ b)) := by
  cases e with
  | UnknownProj n => exact ⟨"unknown +proj=" ++ n, fun f => ⟨rfl, fun w hw => by
      simp at hw; subst hw; exact ⟨"unknown +proj=", "", by simp⟩⟩⟩
  | UnknownParameter n => exact ⟨"unknown parameter +" ++ n, fun f => ⟨rfl, fun w hw => by
      simp at hw; subst hw; exact ⟨"unknown parameter +", "", by simp⟩⟩⟩
  | IllegalValue n => exact ⟨"illegal value for +" ++ n, fun f => ⟨rfl, fun w hw => by
      simp at hw; subst hw; exact ⟨"illegal value for +", "", by simp⟩⟩⟩
  | MissingArgument n => exact ⟨"missing +" ++ n, fun f => ⟨rfl, fun w hw => by
      simp at hw; subst hw; exact ⟨"missing +", "", by simp⟩⟩⟩
  | Unsupported n => exact ⟨n ++ " is not built", fun f => ⟨rfl, fun w hw => by
      simp at hw; subst hw; exact ⟨"", " is not built", by simp⟩⟩⟩
  | NoInverse n => exact ⟨"Pipeline: Inverse operation for " ++ n ++ " is not available", fun f => ⟨rfl, fun w hw => by
      simp at hw; subst hw; exact ⟨"Pipeline: Inverse operation for ", " is not available", rfl⟩⟩⟩
  | Syntax n => exact ⟨n, fun f => ⟨rfl, fun w hw => by simp at hw; subst hw; exact ⟨"", "", by simp⟩⟩⟩
  | Rejected c n => exact ⟨n, fun f => ⟨rfl, fun w hw => by simp at hw; subst hw; exact ⟨"", "", by simp⟩⟩⟩
  | NoShape => exact ⟨"Must specify ellipsoid or sphere", fun f => ⟨rfl, fun w hw => by simp at hw⟩⟩

/-- A definition is refused for a `step` before its pipeline exactly when some word is `step` and no word before it starts the pipeline. -/
theorem n6_step_precedes (d : String) :
    Gen.engine.step_precedes_pipeline (α := α) d = true ↔
      ∃ (i : Nat) (w : String), (Gen.proj_words.words (α := α) d)[i]? = some w ∧ Rs.trimStartMatches w (Rs.pChar '+') = "step" ∧
        ∀ j < i, ∀ v : String, (Gen.proj_words.words (α := α) d)[j]? = some v → Rs.startsWith (Rs.trimStartMatches v (Rs.pChar '+')) (Rs.pStr "proj=pipeline") = false := by
  unfold Gen.engine.step_precedes_pipeline
  generalize Gen.proj_words.words (α := α) d = ws
  dsimp only
  generalize hs : (ws.map fun t => Rs.trimStartMatches t (Rs.pChar '+')).findIdx? (fun t => decide (t = "step")) = a
  generalize hp : (ws.map fun t => Rs.trimStartMatches t (Rs.pChar '+')).findIdx? (fun t => Rs.startsWith t (Rs.pStr "proj=pipeline")) = b
  have at' : ∀ (i : Nat) (w : String), ws[i]? = some w → ∃ h : i < ws.size, ws[i] = w := fun i w h => Array.getElem?_eq_some_iff.1 h
  cases a with
  | none =>
    rw [Array.findIdx?_eq_none_iff] at hs
    constructor
    · intro h; cases b <;> cases h
    · rintro ⟨i, w, h1, h2, _⟩
      have := hs _ (Array.mem_map.2 ⟨w, Array.mem_of_getElem? h1, rfl⟩)
      simp [h2] at this
  | some a =>
    rw [Array.findIdx?_eq_some_iff_getElem] at hs
    obtain ⟨ha, hs1, hs2⟩ := hs
    simp only [Array.size_map] at ha
    simp only [Array.getElem_map, decide_eq_true_eq] at hs1 hs2
    cases b with
    | none =>
      rw [Array.findIdx?_eq_none_iff] at hp
      refine ⟨fun _ => ⟨a, ws[a], Array.getElem?_eq_getElem ha, hs1, fun j _ v hv => hp _ (Array.mem_map.2 ⟨v, Array.mem_of_getElem? hv, rfl⟩)⟩, fun _ => rfl⟩
    | some b =>
      rw [Array.findIdx?_eq_some_iff_getElem] at hp
      obtain ⟨hb, hp1, hp2⟩ := hp
      simp only [Array.size_map] at hb
      simp only [Array.getElem_map] at hp1 hp2
      show decide (Int.ofNat a < Int.ofNat b) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · intro h
        have h : a < b := by simpa using h
        refine ⟨a, ws[a], Array.getElem?_eq_getElem ha, hs1, fun j hj v hv => ?_⟩
        obtain ⟨_, rfl⟩ := at' j v hv
        simpa using hp2 j (by omega)
      · rintro ⟨i, w, h1, h2, h3⟩
        obtain ⟨hi, rfl⟩ := at' i w h1
        have k1 : a ≤ i := by
          by_contra c; exact hs2 i (by omega) h2
        have k2 : i ≤ b := by
          by_contra c
          rw [h3 b (by omega) _ (Array.getElem?_eq_getElem hb)] at hp1; cases hp1
        have k3 : a ≠ b := by
          intro e; subst e; rw [hs1] at hp1; exact absurd hp1 (by decide)
        simp only [Int.ofNat_eq_natCast]; omega

end ProjModel.N6Cut
