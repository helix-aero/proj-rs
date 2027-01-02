import ProjProofs.LemmasC
import ProjModel.Gen.engine.s00

/-! # `engine`: the numbers read in a text

What is read as a number has digits in it, comes from the front of the text and nothing else, and the parts of an
angle written in degrees, minutes and seconds add up. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.N6Scan

open Gen.engine LotC

variable {α : Type} [Num α]

/-! ## Loops and pieces of text -/

/-- The state a step of a loop leaves, stopped or not. -/
def left {σ : Type} : ForInStep σ → σ
  | .done s => s
  | .yield s => s

/-- What every step of a loop keeps, stopped or not, is true after it. -/
theorem fuel_inv {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P : σ → Prop)
    (step : ∀ i s, P s → P (left (Id.run (f i s)))) :
    ∀ s, P s → P (Id.run (forIn l s f)) := by
  induction l with
  | nil => intro s h; exact h
  | cons a l ih =>
    intro s h
    rw [List.forIn_cons, id_bind]
    have := step a s h
    cases e : Id.run (f a s) with
    | done s' => rw [e] at this; exact this
    | yield s' => rw [e] at this; exact ih s' this

theorem range_fuel {σ : Type} (n : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (P : σ → Prop) (h0 : P init)
    (step : ∀ i s, P s → P (left (Id.run (f i s)))) :
    P (Id.run (forIn [0:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact fuel_inv _ f P step init h0

theorem takeBytes_prefix : ∀ (n : Nat) (l r : List Char), Rs.takeBytes l n = some r → r <+: l := by
  intro n l
  induction l generalizing n with
  | nil => intro r h; cases n <;> simp [Rs.takeBytes] at h; subst h; exact List.nil_prefix
  | cons c l ih =>
    intro r h
    cases n with
    | zero => simp [Rs.takeBytes] at h; subst h; exact List.nil_prefix
    | succ n =>
      unfold Rs.takeBytes at h
      split at h
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨r', h1, h2⟩ := h
        subst h2
        exact List.cons_prefix_cons.2 ⟨rfl, ih _ _ h1⟩
      · cases h

/-- A piece cut from the start of a text is the start of it. -/
theorem slice_prefix (s : String) (n : Int) : (Rs.sliceStr s 0 n).toList <+: s.toList := by
  unfold Rs.sliceStr Rs.getStr
  split
  · exact List.nil_prefix
  · cases h : Rs.takeBytes s.toList n.toNat with
    | none => exact List.nil_prefix
    | some r =>
      have : Rs.takeBytes s.toList (0 : Int).toNat = some [] := by cases s.toList <;> rfl
      simp only [this, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some, String.toList_ofList, List.length_nil, List.drop_zero]
      exact takeBytes_prefix _ _ _ h

/-- The text without the marks `_`. -/
def bare (s : String) : String := String.ofList (s.toList.filter (· ≠ '_'))

theorem bare_loop (l : List Char) (s : String) :
    Id.run (forIn l s fun ch s => if ch ≠ '_' then (ForInStep.yield (s.push ch) : Id _) else ForInStep.yield s) =
      String.ofList (s.toList ++ l.filter (· ≠ '_')) := by
  induction l generalizing s with
  | nil => simp
  | cons c l ih =>
    rw [List.forIn_cons, id_bind]
    by_cases h : c = '_'
    · rw [show Id.run (if c ≠ '_' then (ForInStep.yield (s.push c) : Id _) else ForInStep.yield s) = ForInStep.yield s from if_neg (by simp [h])]
      exact (ih s).trans (by simp [h])
    · rw [show Id.run (if c ≠ '_' then (ForInStep.yield (s.push c) : Id _) else ForInStep.yield s) = ForInStep.yield (s.push c) from if_pos h]
      exact (ih _).trans (by simp [h])

theorem bare_chars (s : String) :
    (forIn (Rs.chars s) "" (fun ch s => if ch ≠ '_' then ForInStep.yield (s.push ch) else ForInStep.yield s) : Id String) = bare s := by
  have := bare_loop s.toList ""
  rw [show Rs.chars s = s.toList.toArray from rfl, ← Array.forIn_toList]
  exact this.trans (by simp [bare])

/-- Some byte of the text is a digit. -/
def HasDigit (s : String) : Prop := ∃ i : Int, i < (Rs.bytes s).size ∧ 48 ≤ Rs.idx (Rs.bytes s) i ∧ Rs.idx (Rs.bytes s) i ≤ 57

theorem number_end (F : String) (v : α) (r : Int × Bool × Bool) (hr : r.2.1 = true → HasDigit F)
    (h : (if ¬r.2.1 = true ∨ (Rs.startsWith (Rs.trimStartMatches F (Rs.pAny #['+', '-'])) (Rs.pStr "0x") ||
          Rs.startsWith (Rs.trimStartMatches F (Rs.pAny #['+', '-'])) (Rs.pStr "0X")) = true then none
        else (Rs.parseF (Rs.sliceStr F 0 r.1) : Except Unit α).toOption) = some v) :
      HasDigit F ∧ Rs.startsWith (Rs.trimStartMatches F (Rs.pAny #['+', '-'])) (Rs.pStr "0x") = false ∧
      Rs.startsWith (Rs.trimStartMatches F (Rs.pAny #['+', '-'])) (Rs.pStr "0X") = false ∧
      ∃ w : String, w.toList <+: F.toList ∧ (Rs.parseF w : Except Unit α) = .ok v := by
  split at h
  · cases h
  · next c =>
    rw [not_or, not_not, Bool.or_eq_true, not_or] at c
    refine ⟨hr c.1, by simpa using c.2.1, by simpa using c.2.2, Rs.sliceStr F 0 r.1, slice_prefix _ _, ?_⟩
    revert h
    cases (Rs.parseF (Rs.sliceStr F 0 r.1) : Except Unit α) with
    | error e => intro h; cases h
    | ok a => intro h; cases h; rfl

/-- What does not see a digit keeps what is known. -/
theorem left_ite {σ : Type} (P : σ → Prop) (c : Prop) [Decidable c] (a b : ForInStep σ) (ha : c → P (left a)) (hb : ¬ c → P (left b)) :
    P (left (if c then a else b)) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

/-- A text read as a number has a digit in it (`inf`, `nan` and a lone sign are refused), is not written in
hexadecimal, and the number is the one written at the start of the text without its blanks and marks `_`. -/
theorem n6_proj_number (text : String) (v : α) (h : proj_number text = some v) :
    HasDigit (bare (Rs.trim text)) ∧
      Rs.startsWith (Rs.trimStartMatches (bare (Rs.trim text)) (Rs.pAny #['+', '-'])) (Rs.pStr "0x") = false ∧
      Rs.startsWith (Rs.trimStartMatches (bare (Rs.trim text)) (Rs.pAny #['+', '-'])) (Rs.pStr "0X") = false ∧
      ∃ w : String, w.toList <+: (bare (Rs.trim text)).toList ∧ (Rs.parseF w : Except Unit α) = .ok v := by
  unfold proj_number at h
  simp only [id_run, id_pure, id_bind] at h
  rw [bare_chars] at h
  generalize bare (Rs.trim text) = F at h ⊢
  by_cases c0 : (Rs.trim text).isEmpty = true
  · rw [if_pos c0] at h; cases h
  rw [if_neg c0] at h
  by_cases c1 : Rs.getO (Rs.bytes F) 0 = some 43 ∨ Rs.getO (Rs.bytes F) 0 = some 45
  · rw [if_pos c1] at h
    refine number_end F v _ ?_ h
    clear h
    refine range_fuel _ _ _ (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) (by simp) ?_
    intro i s hs
    simp only [id_run]
    generalize (forIn [0:Rs.loopFuel] (s.1 + 1 + 1) _ : Id Int) = u
    generalize (forIn [0:Rs.loopFuel] (s.1 + 1) _ : Id Int) = u'
    refine left_ite (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) _ _ _ (fun _ => hs) (fun c => ?_)
    refine left_ite (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) _ _ _ (fun d _ => ⟨s.1, not_not.1 c, d⟩) (fun _ => ?_)
    generalize Rs.idx (Rs.bytes F) s.1 = b
    repeat' first | exact hs | (refine left_ite (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) _ _ _ (fun _ => ?_) (fun _ => ?_)) | split
  · rw [if_neg c1] at h
    refine number_end F v _ ?_ h
    clear h
    refine range_fuel _ _ _ (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) (by simp) ?_
    intro i s hs
    simp only [id_run]
    generalize (forIn [0:Rs.loopFuel] (s.1 + 1 + 1) _ : Id Int) = u
    generalize (forIn [0:Rs.loopFuel] (s.1 + 1) _ : Id Int) = u'
    refine left_ite (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) _ _ _ (fun _ => hs) (fun c => ?_)
    refine left_ite (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) _ _ _ (fun d _ => ⟨s.1, not_not.1 c, d⟩) (fun _ => ?_)
    generalize Rs.idx (Rs.bytes F) s.1 = b
    repeat' first | exact hs | (refine left_ite (fun (s : Int × Bool × Bool) => s.2.1 = true → HasDigit F) _ _ _ (fun _ => ?_) (fun _ => ?_)) | split

/-- A text without a digit is no number. -/
theorem n6_proj_number_none (text : String) (h : ¬ HasDigit (bare (Rs.trim text))) : proj_number (α := α) text = none := by
  cases e : proj_number (α := α) text with
  | none => rfl
  | some v => exact absurd (n6_proj_number text v e).1 h

/-- A number taken from a text: it is read from the front of the text without its first blanks, up to some byte, and what
is left is the text from that byte on. -/
theorem n6_take_number (text rest : String) (v : α) (h : take_number text = some (v, rest)) :
    ∃ e : Int, proj_number (Rs.sliceStr (Rs.trimStart text) 0 e) = some v ∧
      rest = Rs.sliceStr text (Rs.slen text - Rs.slen (Rs.trimStart text) + e) (Rs.slen text) ∧
      (Rs.sliceStr (Rs.trimStart text) 0 e).toList <+: (Rs.trimStart text).toList := by
  unfold take_number at h
  extract_lets trimmed offset e0 bytes saw dot jp e1 at h
  have key : ∀ e, jp () e = some (v, rest) → ∃ e : Int, proj_number (Rs.sliceStr (Rs.trimStart text) 0 e) = some v ∧
      rest = Rs.sliceStr text (Rs.slen text - Rs.slen (Rs.trimStart text) + e) (Rs.slen text) ∧
      (Rs.sliceStr (Rs.trimStart text) 0 e).toList <+: (Rs.trimStart text).toList := by
    intro e h
    unfold jp at h
    beta_reduce at h
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, _, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, h⟩ := h
      cases h
      exact ⟨r.1, ha, rfl, slice_prefix _ _⟩
  split at h
  · exact key _ h
  · exact key _ h

/-- What a word of a coordinate says. -/
def Says (w : String) (v : α) : Prop :=
  (w = "HUGE_VAL" ∧ v = Num.infinity) ∨ (Rs.eqIgnoreCase w "nan" = true ∧ v = Num.nan) ∨ assemble_dms w = some v ∨ proj_number w = some v

/-- What is read after `i` words. -/
def After (text : String) (i : Nat) (s : Coord α × Int) : Prop :=
  s.2 = i ∧ i ≤ 4 ∧ (∀ h : 0 < i, ∃ g, Says ((Rs.words text)[0]'g) s.1.x) ∧ (∀ h : 1 < i, ∃ g, Says ((Rs.words text)[1]'g) s.1.y) ∧
    (∀ h : 2 < i, ∃ g, Says ((Rs.words text)[2]'g) s.1.z) ∧ (∀ h : 3 < i, ∃ g, Says ((Rs.words text)[3]'g) s.1.t) ∧
    (i ≤ 2 → s.1.z = 0.0) ∧ (i ≤ 3 → s.1.t = 0.0)

theorem after_step (text : String) (i : Nat) (hi : i < (Rs.words text).size) (s : Coord α × Int) (v : α) (h : After text i s) (h4 : ¬ s.2 = 4)
    (hv : Says (Rs.words text)[i] v) :
    After text (i + 1) (match s.2 with
      | 0 => ({ x := v, y := s.1.y, z := s.1.z, t := s.1.t }, s.2 + 1)
      | 1 => ({ x := s.1.x, y := v, z := s.1.z, t := s.1.t }, s.2 + 1)
      | 2 => ({ x := s.1.x, y := s.1.y, z := v, t := s.1.t }, s.2 + 1)
      | _ => ({ x := s.1.x, y := s.1.y, z := s.1.z, t := v }, s.2 + 1)) := by
  obtain ⟨⟨x, y, z, t⟩, n⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  dsimp only at a1 h4 ⊢
  subst a1
  have : i < 4 := by omega
  interval_cases i
  · exact ⟨rfl, by omega, fun _ => ⟨hi, hv⟩, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => a7 (by omega), fun _ => a8 (by omega)⟩
  · exact ⟨rfl, by omega, fun _ => a3 (by omega), fun _ => ⟨hi, hv⟩, fun h => by omega, fun h => by omega, fun _ => a7 (by omega), fun _ => a8 (by omega)⟩
  · exact ⟨rfl, by omega, fun _ => a3 (by omega), fun _ => a4 (by omega), fun _ => ⟨hi, hv⟩, fun h => by omega, fun h => by omega, fun _ => a8 (by omega)⟩
  · exact ⟨rfl, by omega, fun _ => a3 (by omega), fun _ => a4 (by omega), fun _ => a5 (by omega), fun _ => ⟨hi, hv⟩, fun h => by omega, fun h => by omega⟩

/-- A point read from a line has 2 to 4 numbers; each one is what the word at its place says (`HUGE_VAL`, `nan`, an
angle or a number), and a height or a time that is not given is 0. -/
theorem n6_parse_gie_coord (text : String) (c : Coord α) (n : Int) (h : parse_gie_coord text = some (c, n)) :
    2 ≤ n ∧ n ≤ 4 ∧ (∃ g, Says ((Rs.words text)[0]'g) c.x) ∧ (∃ g, Says ((Rs.words text)[1]'g) c.y) ∧
      (if 3 ≤ n then ∃ g, Says ((Rs.words text)[2]'g) c.z else c.z = 0.0) ∧ (if n = 4 then ∃ g, Says ((Rs.words text)[3]'g) c.t else c.t = 0.0) := by
  unfold parse_gie_coord at h
  simp only [id_run, id_pure, id_bind] at h
  have fin : ∀ r : Coord α × Int, (∃ i, After text i r) → (if r.2 < 2 then none else some (r.1, r.2)) = some (c, n) →
      2 ≤ n ∧ n ≤ 4 ∧ (∃ g, Says ((Rs.words text)[0]'g) c.x) ∧ (∃ g, Says ((Rs.words text)[1]'g) c.y) ∧
      (if 3 ≤ n then ∃ g, Says ((Rs.words text)[2]'g) c.z else c.z = 0.0) ∧ (if n = 4 then ∃ g, Says ((Rs.words text)[3]'g) c.t else c.t = 0.0) := by
    rintro r ⟨i, a1, a2, a3, a4, a5, a6, a7, a8⟩ h
    split at h
    · cases h
    · next hn =>
      cases h
      rw [a1] at hn ⊢
      refine ⟨by omega, by omega, a3 (by omega), a4 (by omega), ?_, ?_⟩
      · split
        · exact a5 (by omega)
        · exact a7 (by omega)
      · split
        · exact a6 (by omega)
        · exact a8 (by omega)
  refine fin _ ?_ h
  clear h fin
  refine array_inv (Rs.words text) _ _ (fun i (s : Coord α × Int) => After text i s) (fun s => ∃ i, After text i s) ?_ (fun s hs => ⟨_, hs⟩) ?_
  · exact ⟨rfl, by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
  · intro i hi s hs
    by_cases h4 : s.2 = 4
    · left; rw [if_pos h4]; exact ⟨_, rfl, i, hs⟩
    rw [if_neg h4]
    have put : ∀ v, Says (Rs.words text)[i] v → ∃ s', (match s.2 with
        | 0 => (ForInStep.yield ({ x := v, y := s.1.y, z := s.1.z, t := s.1.t }, s.2 + 1) : ForInStep (Coord α × Int))
        | 1 => ForInStep.yield ({ x := s.1.x, y := v, z := s.1.z, t := s.1.t }, s.2 + 1)
        | 2 => ForInStep.yield ({ x := s.1.x, y := s.1.y, z := v, t := s.1.t }, s.2 + 1)
        | _ => ForInStep.yield ({ x := s.1.x, y := s.1.y, z := s.1.z, t := v }, s.2 + 1)) = .yield s' ∧ After text (i + 1) s' := by
      intro v hv
      refine ⟨_, ?_, after_step text i hi s v hs h4 hv⟩
      split <;> rfl
    split
    · next e => right; exact put _ (.inl ⟨e, rfl⟩)
    split
    · next e => right; exact put _ (.inr (.inl ⟨e, rfl⟩))
    split
    · split
      · next e => right; exact put _ (.inr (.inr (.inl e)))
      · left; exact ⟨_, rfl, i, hs⟩
    · split
      · next e => right; exact put _ (.inr (.inr (.inr e)))
      · left; exact ⟨_, rfl, i, hs⟩

end ProjModel.N6Scan
