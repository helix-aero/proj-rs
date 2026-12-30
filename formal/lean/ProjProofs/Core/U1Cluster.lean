import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: a word of one-letter options -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Cluster

open Gen.bin.cs2cs LotC

variable {α : Type} [Num α]

/-- What a word of options gives: refused, or read with the place of the last word taken, the options and the raw format after it. -/
abbrev U1Read (α : Type) := Except (AppError × Int × Options α × Option String) (Cluster × Int × Options α × Option String)

/-- A digit from 0 to 8, and no digit after it. -/
def u1_width (rest : List Char) : Option (Int × List Char) :=
  match rest with
  | d :: rest => if (Rs.isDigit (Rs.cp d) = true ∧ d ≤ '8') ∧ (rest.head?.getD '\x00' = '\x00' ∨ ¬ Rs.isDigit (Rs.cp (rest.head?.getD '\x00')) = true) then some ((Rs.toDigit d 10).getD 0, rest) else none
  | [] => none

/-- An option that takes the next word: `after` it, or a refusal that names it. -/
def u1_word (args : Array String) (i : Int) (opts : Options α) (raw : Option String) (letter : String) (after : String → U1Read α) : U1Read α :=
  match Rs.getO args (i + 1) with
  | some word => after word
  | none => .error (⟨1, "missing argument for -" ++ letter, false⟩, i + 1, opts, raw)

/-- The letters after the dash, one after the other. `v`, `I`, `E`, `r`, `s` set a flag. `t` takes the next letter as the tag. `W` and `w` take a digit from 0 to 8, which no digit follows. `l` ends the reading, alone or before `p`, `P`, `=`, `e`, `u`, `m`. `e`, `f`, `D`, `d` take the next word of the command line, and the letters left in this one are not read. Any other letter is refused. -/
def u1_letters (args : Array String) : ℕ → List Char → Int → Options α → Option String → U1Read α
  | 0, _, i, opts, raw => .ok (.Stay, i, opts, raw)
  | _, [], i, opts, raw => .ok (.Stay, i, opts, raw)
  | n + 1, c :: rest, i, opts, raw =>
    if c = 'v' then u1_letters args n rest i { opts with monitor := true } raw
    else if c = 'I' then u1_letters args n rest i { opts with inverse := true } raw
    else if c = 'E' then u1_letters args n rest i { opts with echo := true } raw
    else if c = 'r' then u1_letters args n rest i { opts with reverse_in := true } raw
    else if c = 's' then u1_letters args n rest i { opts with reverse_out := true } raw
    else if c = 't' then match rest with
      | tag :: rest => u1_letters args n rest i { opts with tag := tag } raw
      | [] => .error (⟨1, "missing -t col. 1 tag", false⟩, i, opts, raw)
    else if c = 'l' then
      if rest.head?.getD '\x00' ∈ ['\x00', 'p', 'P', '=', 'e', 'u', 'm'] then .ok (.List, i, { opts with list := true }, raw)
      else .error (⟨1, "invalid list option: l" ++ String.singleton (rest.head?.getD '\x00'), false⟩, i, opts, raw)
    else if c = 'W' ∨ c = 'w' then match u1_width rest with
      | some (digit, rest) => u1_letters args n rest i { opts with dms_fract := digit, dms_wide := decide (c = 'W') } raw
      | none => .error (⟨1, "-W argument missing or not in range [0,8]", false⟩, i, opts, raw)
    else if c = 'e' then u1_word args i opts raw "e" fun word => .ok (.Stay, i + 1, { opts with error_text := word }, raw)
    else if c = 'f' then u1_word args i opts raw "f" fun word => .ok (.Stay, i + 1, opts, some word)
    else if c = 'D' then u1_word args i opts raw "D" fun word => .ok (.Stay, i + 1, { opts with debug_level := some (atoi (α := α) word) }, raw)
    else if c = 'd' then u1_word args i opts raw "d" fun word => .ok (.Stay, i + 1, opts, some ("%." ++ toString (atoi (α := α) word) ++ "f"))
    else .error (⟨1, "invalid option: -" ++ String.singleton c, false⟩, i, opts, raw)

theorem u1_get (l : List Char) (j : ℕ) (c : Char) (rest : List Char) (h : l.drop (j + 1) = c :: rest) :
    Rs.idx l.toArray ((j : Int) + 1) = c ∧ ¬ ((j : Int) + 1 ≥ Int.ofNat l.toArray.size) ∧ Rs.getO l.toArray ((j : Int) + 1 + 1) = rest.head? ∧
      Rs.getO l.toArray ((j : Int) + 1 + 2) = (rest.drop 1).head? ∧ l.drop (j + 1 + 1) = rest ∧ l.drop (j + 1 + 1 + 1) = rest.drop 1 := by
  have n : ∀ k : ℕ, l[j + 1 + k]? = (c :: rest)[k]? := by intro k; rw [← h, List.getElem?_drop]
  have hl : j + 1 < l.length := by
    by_contra q
    rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  have e0 : l[j + 1]? = some c := n 0
  have e1 : l[j + 1 + 1]? = rest[0]? := n 1
  have e2 : l[j + 1 + 2]? = rest[1]? := n 2
  have d1 : l.drop (j + 1 + 1) = rest := by rw [← List.drop_drop, h]; rfl
  refine ⟨?_, ?_, ?_, ?_, d1, by rw [← List.drop_drop, d1]⟩
  · have : ((j : Int) + 1).toNat = j + 1 := by omega
    unfold Rs.idx
    rw [this, Array.getD_eq_getD_getElem?, List.getElem?_toArray, e0]; rfl
  · simp; omega
  · have : ((j : Int) + 1 + 1).toNat = j + 1 + 1 := by omega
    unfold Rs.getO
    rw [this, List.getElem?_toArray, e1, List.head?_eq_getElem?]
  · have : ((j : Int) + 1 + 2).toNat = j + 1 + 2 := by omega
    unfold Rs.getO
    rw [this, List.getElem?_toArray, e2, List.head?_eq_getElem?, List.getElem?_drop]

theorem u1_digit (c : Char) (h : Rs.isDigit (Rs.cp c) = true ∧ c ≤ '8') :
    (if (-(2 ^ 31)) ≤ ((Rs.toDigit c (10 : Int)).getD (0 : Int)) ∧ ((Rs.toDigit c (10 : Int)).getD (0 : Int)) ≤ (2 ^ 31 - 1) then (Except.ok ((Rs.toDigit c (10 : Int)).getD (0 : Int)) : Except Unit Int) else Except.error ()).toOption.getD (0 : Int) = (Rs.toDigit c 10).getD 0 := by
  have b : 0 ≤ (Rs.toDigit c 10).getD 0 ∧ (Rs.toDigit c 10).getD 0 ≤ 9 := by
    have h := h.1
    unfold Rs.toDigit
    dsimp only
    rw [ite_eq_left h]
    simp only [Rs.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ite_eq_left (by omega)]
    show 0 ≤ Rs.cp c - 48 ∧ Rs.cp c - 48 ≤ 9
    omega
  rw [ite_eq_left (by omega)]; rfl

/-- A word of options is read by `u1_letters`; a dash alone is the standard input, added to the files. For a word under a million letters and `i` the place of a word of the command line. -/
theorem u1_cluster (arg : String) (i : Int) (args : Array String) (opts : Options α) (raw : Option String) (h : arg.toList.length < 1000000) :
    cluster arg i args opts raw = (if arg = "-" then .ok (.Stay, i, { opts with files := opts.files.push "-" }, raw)
      else u1_letters args arg.toList.length (arg.toList.drop 1) i opts raw) := by
  unfold cluster
  dsimp only
  rw [show Rs.chars arg = arg.toList.toArray from rfl, Std.Legacy.Range.forIn_eq_forIn_range']
  by_cases ha : arg = "-"
  · rw [ite_eq_left ha]
    subst ha
    rfl
  rw [ite_eq_right ha]
  have hf : arg.toList.length < (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step).length := by simp [Rs.loopFuel, Std.Legacy.Range.size]; omega
  generalize (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) = fuel at hf ⊢
  generalize hr : arg.toList.drop (0 + 1) = rest
  have hn : rest.length ≤ arg.toList.length := by rw [← hr]; simp
  have hf' : rest.length < fuel.length := by omega
  generalize arg.toList.length = n at hn ⊢
  clear hf h
  change (forIn fuel ((none : Option (Cluster × Int × Options α × Option String)), i, opts, raw, ((0 : ℕ) : Int)) _ >>= _) = _
  generalize (0 : ℕ) = j at hr ⊢
  induction fuel generalizing n j rest i opts raw with
  | nil => simp at hf'
  | cons a fuel ih =>
    rw [List.forIn_cons]
    cases rest with
    | nil =>
      have e : (j : Int) + 1 ≥ Int.ofNat arg.toList.toArray.size := by
        have : arg.toList.length ≤ j + 1 := by by_contra q; have := congrArg List.length hr; simp at this q; omega
        simp at this ⊢; omega
      dsimp only
      rw [ite_eq_left e, ite_eq_right ha]
      cases n <;> rfl
    | cons c rest =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := u1_get _ _ _ _ hr
      have ln : rest.length ≤ n := by simpa using hn
      have lf : rest.length < fuel.length := by simpa using hf'
      dsimp only
      rw [ite_eq_right g2, g3, g4, g1, u1_letters.eq_def]
      dsimp only
      by_cases c1 : c = 'v'
      · subst c1; rw [ite_eq_left rfl]; exact ih i { opts with monitor := true } raw rest lf n ln (j + 1) g5
      rw [ite_eq_right c1]
      by_cases c2 : c = 'I'
      · subst c2; rw [ite_eq_left rfl]; exact ih i { opts with inverse := true } raw rest lf n ln (j + 1) g5
      rw [ite_eq_right c2]
      by_cases c3 : c = 'E'
      · subst c3; rw [ite_eq_left rfl]; exact ih i { opts with echo := true } raw rest lf n ln (j + 1) g5
      rw [ite_eq_right c3]
      by_cases c4 : c = 'r'
      · subst c4; rw [ite_eq_left rfl]; exact ih i { opts with reverse_in := true } raw rest lf n ln (j + 1) g5
      rw [ite_eq_right c4]
      by_cases c5 : c = 's'
      · subst c5; rw [ite_eq_left rfl]; exact ih i { opts with reverse_out := true } raw rest lf n ln (j + 1) g5
      rw [ite_eq_right c5]
      by_cases c6 : c = 't'
      · subst c6; rw [ite_eq_left rfl]
        cases rest with
        | nil => rfl
        | cons tag rest => exact ih i { opts with tag := tag } raw rest (by simp at lf; omega) n (by simp at ln; omega) (j + 2) g6
      rw [ite_eq_right c6]
      by_cases c7 : c = 'l'
      · subst c7; rw [ite_eq_left rfl]
        generalize rest.head?.getD '\x00' = next
        have q : (next = '\x00' ∨ decide (next = 'p' ∨ next = 'P' ∨ next = '=' ∨ next = 'e' ∨ next = 'u' ∨ next = 'm') = true) ↔ next ∈ ['\x00', 'p', 'P', '=', 'e', 'u', 'm'] := by simp
        by_cases w : next ∈ ['\x00', 'p', 'P', '=', 'e', 'u', 'm']
        · rw [ite_eq_left w, ite_eq_left (q.2 w)]; rfl
        · rw [ite_eq_right w, ite_eq_right (fun x => w (q.1 x))]; rfl
      rw [ite_eq_right c7]
      by_cases c8 : c = 'W' ∨ c = 'w'
      · rw [ite_eq_left c8]
        cases rest with
        | nil => rcases c8 with rfl | rfl <;> rfl
        | cons d rest =>
          by_cases w : (Rs.isDigit (Rs.cp d) = true ∧ d ≤ '8') ∧ (rest.head?.getD '\x00' = '\x00' ∨ ¬ Rs.isDigit (Rs.cp (rest.head?.getD '\x00')) = true)
          · have r := ih i { opts with dms_fract := (Rs.toDigit d 10).getD 0, dms_wide := decide (c = 'W') } raw rest (by simp at lf; omega) n (by simp at ln; omega) (j + 2) g6
            have wr : u1_width (d :: rest) = some ((Rs.toDigit d 10).getD 0, rest) := ite_eq_left w
            rw [wr]
            refine Eq.trans ?_ r
            have w' : (Rs.isDigit (Rs.cp ((d :: rest).head?.getD '\x00')) = true ∧ (d :: rest).head?.getD '\x00' ≤ '8') ∧ (((d :: rest).drop 1).head?.getD '\x00' = '\x00' ∨ ¬ Rs.isDigit (Rs.cp (((d :: rest).drop 1).head?.getD '\x00')) = true) := w
            rcases c8 with rfl | rfl
            · rw [ite_eq_left w', u1_digit _ w'.1]; rfl
            · rw [ite_eq_left w', u1_digit _ w'.1]; rfl
          · have wr : u1_width (d :: rest) = none := ite_eq_right w
            rw [wr]
            have w' : ¬ ((Rs.isDigit (Rs.cp ((d :: rest).head?.getD '\x00')) = true ∧ (d :: rest).head?.getD '\x00' ≤ '8') ∧ (((d :: rest).drop 1).head?.getD '\x00' = '\x00' ∨ ¬ Rs.isDigit (Rs.cp (((d :: rest).drop 1).head?.getD '\x00')) = true)) := w
            rcases c8 with rfl | rfl
            · rw [ite_eq_right w']; rfl
            · rw [ite_eq_right w']; rfl
      rw [ite_eq_right c8]
      unfold u1_word
      by_cases c9 : c = 'e'
      · subst c9; rw [ite_eq_left rfl]; dsimp only; cases Rs.getO args (i + 1) <;> rfl
      rw [ite_eq_right c9]
      by_cases c10 : c = 'f'
      · subst c10; rw [ite_eq_left rfl]; dsimp only; cases Rs.getO args (i + 1) <;> rfl
      rw [ite_eq_right c10]
      by_cases c11 : c = 'D'
      · subst c11; rw [ite_eq_left rfl]; dsimp only; cases Rs.getO args (i + 1) <;> rfl
      rw [ite_eq_right c11]
      by_cases c12 : c = 'd'
      · subst c12; rw [ite_eq_left rfl]; dsimp only; cases Rs.getO args (i + 1) <;> rfl
      rw [ite_eq_right c12]
      have c13 : ¬ c = 'W' := fun q => c8 (.inl q)
      have c14 : ¬ c = 'w' := fun q => c8 (.inr q)
      split <;> first | contradiction | rfl

end ProjModel.U1Cluster
