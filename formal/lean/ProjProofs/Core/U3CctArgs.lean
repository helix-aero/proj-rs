import ProjProofs.LemmasC
import ProjModel.Gen.bin.cct

/-! # `cct`: the options of the command line -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.auxLemma false

namespace ProjModel.U3CctArgs

open LotC

variable {α : Type} [Num α]

/-! ## Texts as lists of characters -/

theorem u3_args_pChar (c : Char) (l : List Char) : Rs.pChar c l = match l with | d :: _ => if d = c then some 1 else none | [] => none := by
  unfold Rs.pChar
  cases l with
  | nil => rfl
  | cons d r => unfold Rs.pFn; by_cases h : d = c <;> simp [h]

theorem u3_args_strip_char (s : String) (c : Char) : Rs.stripPrefix s (Rs.pChar c) = match s.toList with
    | d :: r => if d = c then some (String.ofList r) else none
    | [] => none := by
  unfold Rs.stripPrefix
  rw [u3_args_pChar]
  cases h : s.toList with
  | nil => rfl
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_args_starts_char (s : String) (c : Char) : Rs.startsWith s (Rs.pChar c) = true ↔ s.toList.head? = some c := by
  unfold Rs.startsWith
  rw [u3_args_pChar]
  cases h : s.toList with
  | nil => simp
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_args_starts (s q : String) : Rs.startsWith s (Rs.pStr q) = true ↔ ∃ t, s = q ++ t := by
  unfold Rs.startsWith Rs.pStr
  constructor
  · intro h
    by_cases g : q.toList.isPrefixOf s.toList = true
    · obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 g
      exact ⟨String.ofList t, by apply String.toList_inj.mp; rw [String.toList_append, String.toList_ofList, ht]⟩
    · rw [ite_eq_right g] at h; cases h
  · rintro ⟨t, rfl⟩
    rw [ite_eq_left]; · rfl
    rw [String.toList_append]; exact List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩

theorem u3_args_strip_str (s q : String) (t : String) : Rs.stripPrefix s (Rs.pStr q) = some t ↔ s = q ++ t := by
  unfold Rs.stripPrefix Rs.pStr
  constructor
  · intro h
    by_cases g : q.toList.isPrefixOf s.toList = true
    · rw [ite_eq_left g] at h
      have h := Option.some.inj h
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 g
      rw [← hr, ← String.length_toList] at h; replace h : String.ofList (List.drop q.toList.length (q.toList ++ r)) = t := h; rw [List.drop_left] at h
      subst h
      apply String.toList_inj.mp; rw [String.toList_append, String.toList_ofList, hr]
    · rw [ite_eq_right g] at h; cases h
  · rintro rfl
    rw [ite_eq_left]
    · rw [Option.map_some, String.toList_append, ← String.length_toList, List.drop_left, String.ofList_toList]
    · rw [String.toList_append]; exact List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩

theorem u3_args_locate_none (c : Char) (l : List Char) (h : c ∉ l) (k : Nat) : Rs.locate (Rs.pChar c) l k = none := by
  induction l generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_args_pChar]
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_args_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [ite_eq_right hd]
    exact ih (fun e => h (by simp [e])) _

theorem u3_args_locate_some (c : Char) (a b : List Char) (h : c ∉ a) (k : Nat) : Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_args_pChar]; simp
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_args_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [List.cons_append, ite_eq_right hd]
    rw [ih (fun e => h (by simp [e]))]
    simp only [List.length_cons]
    congr 2; omega

theorem u3_args_split_once_none (s : String) (c : Char) (h : c ∉ s.toList) : Rs.splitOnce s (Rs.pChar c) = none := by
  unfold Rs.splitOnce; rw [u3_args_locate_none c _ h]; rfl

theorem u3_args_split_once (a b : String) (c : Char) (h : c ∉ a.toList) : Rs.splitOnce (a ++ String.singleton c ++ b) (Rs.pChar c) = some (a, b) := by
  have e : (a ++ String.singleton c ++ b).toList = a.toList ++ c :: b.toList := by simp
  unfold Rs.splitOnce
  rw [e, u3_args_locate_some c _ _ h]
  have d : List.drop (0 + a.toList.length + 1) (a.toList ++ c :: b.toList) = b.toList := by
    rw [show a.toList ++ c :: b.toList = (a.toList ++ [c]) ++ b.toList by simp]
    exact List.drop_left' (by simp)
  simp only [Option.map_some, zero_add] at d ⊢
  rw [d, List.take_left, String.ofList_toList, String.ofList_toList]

theorem u3_args_first (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  induction l with
  | nil => cases h
  | cons d r ih =>
    by_cases q : c = d
    · exact ⟨[], r, by simp [q], by simp⟩
    · obtain ⟨a, b, e, n⟩ := ih (by simpa [q] using h)
      exact ⟨d :: a, b, by simp [e], by simp [q, n]⟩

theorem u3_args_contains_char (s : String) (c : Char) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  unfold Rs.contains
  constructor
  · intro h; by_contra g; rw [u3_args_locate_none c _ g] at h; cases h
  · intro h
    obtain ⟨a, b, e, n⟩ := u3_args_first _ _ h
    rw [e, u3_args_locate_some c _ _ n]; rfl

/-! ## Numbers in base ten -/

theorem u3_args_nat_text (n : Nat) : toString (n : Int) = String.ofList (Nat.toDigits 10 n) := rfl

theorem u3_args_digit (c : Char) : Rs.isDigit (Rs.cp c) = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Rs.isDigit Rs.cp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem u3_args_toDigits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, Rs.isDigit (Rs.cp c) = true := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  unfold Char.isDigit at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact (u3_args_digit c).2 ⟨UInt32.le_iff_toNat_le.mp h.1, UInt32.le_iff_toNat_le.mp h.2⟩

theorem u3_args_digits (n : Nat) : Rs.digits (Nat.toDigits 10 n) = some n := by
  unfold Rs.digits
  have a : (Nat.toDigits 10 n).all (fun c => Rs.isDigit (Rs.cp c)) = true := List.all_eq_true.mpr (u3_args_toDigits n)
  have e : (Nat.toDigits 10 n).isEmpty = false := by
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    cases h : Nat.toDigits 10 n with
    | nil => rw [h] at this; simp at this
    | cons a b => rfl
  rw [a, e, ite_eq_right (by decide)]
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by omega) (by omega)
  rw [Nat.ofDigitChars_eq_foldl] at this
  exact congrArg some this

theorem u3_args_parse_nat (lo hi : Int) (n : Nat) (h1 : lo ≤ n) (h2 : (n : Int) ≤ hi) : Rs.parseInt lo hi (toString (n : Int)) = .ok (n : Int) := by
  rw [u3_args_nat_text]
  unfold Rs.parseInt
  rw [String.toList_ofList]
  have d := u3_args_digits n
  cases q : Nat.toDigits 10 n with
  | nil => rw [q] at d; cases d
  | cons c r =>
    have hc := (u3_args_digit c).1 (u3_args_toDigits n c (by rw [q]; simp))
    have n1 : c ≠ '+' := by rintro rfl; revert hc; decide
    have n2 : c ≠ '-' := by rintro rfl; revert hc; decide
    split
    · rename_i e; exact absurd (List.cons.inj e).1 n1
    · rename_i e; exact absurd (List.cons.inj e).1 n2
    · rw [← q, d]
      exact ite_eq_left ⟨h1, h2⟩

/-- The text of an integer is read back as it. -/
theorem u3_args_parse_int (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) : Rs.parseInt lo hi (toString x) = .ok x := by
  cases x with
  | ofNat n => exact u3_args_parse_nat lo hi n h1 h2
  | negSucc m =>
    have t : toString (Int.negSucc m) = String.ofList ('-' :: Nat.toDigits 10 (m + 1)) := by
      apply String.toList_inj.mp
      rw [String.toList_ofList]
      show (("-" : String) ++ String.ofList (Nat.toDigits 10 (m + 1))).toList = _
      rw [String.toList_append, String.toList_ofList]
      simp
    rw [t]
    unfold Rs.parseInt
    rw [String.toList_ofList]
    have d := u3_args_digits (m + 1)
    have l0 : lo < 0 := by omega
    simp only [d, l0, ite_true]
    exact ite_eq_left ⟨h1, h2⟩

/-! ## The ends of a text -/

theorem u3_args_strip_end (s : String) (c : Char) : Rs.stripSuffix s (Rs.pChar c) = if s.toList.getLast? = some c then some (String.ofList s.toList.dropLast) else none := by
  unfold Rs.stripSuffix
  have key : ∀ k, (Rs.pChar c (s.toList.drop k) == some (s.length - k)) = true ↔ k + 1 = s.toList.length ∧ s.toList.getLast? = some c := by
    intro k
    rw [u3_args_pChar, ← String.length_toList]
    generalize s.toList = l
    constructor
    · intro h
      rw [beq_iff_eq] at h
      cases q : l.drop k with
      | nil => rw [q] at h; cases h
      | cons d r =>
        rw [q] at h
        dsimp only at h
        by_cases g : d = c
        · rw [ite_eq_left g] at h
          have h := Option.some.inj h
          have hl := congrArg List.length q
          rw [List.length_drop, List.length_cons] at hl
          have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hr g
          refine ⟨by omega, ?_⟩
          rw [← List.take_append_drop k l, q]; simp
        · rw [ite_eq_right g] at h; cases h
    · rintro ⟨h1, h2⟩
      have : l ≠ [] := by rintro rfl; cases h2
      have e : l = l.dropLast ++ [c] := by
        rw [List.getLast?_eq_getLast_of_ne_nil this] at h2
        rw [← Option.some.inj h2]; exact (List.dropLast_append_getLast this).symm
      have hk : k = l.dropLast.length := by rw [List.length_dropLast]; omega
      have : l.drop k = [c] := by rw [e, hk]; simp
      rw [this, ← h1]; simp
  by_cases h : s.toList.getLast? = some c
  · rw [ite_eq_left h]
    have hn : s.toList ≠ [] := by intro e; rw [e] at h; cases h
    have hp := List.length_pos_iff.mpr hn
    have : (List.range (s.length + 1)).find? (fun k => Rs.pChar c (s.toList.drop k) == some (s.length - k)) = some (s.toList.length - 1) := by
      rw [List.find?_range_eq_some]
      refine ⟨(key _).2 ⟨by omega, h⟩, by rw [List.mem_range, ← String.length_toList]; omega, ?_⟩
      intro j hj
      have := (key j).not.2 (fun e => by omega)
      simpa using this
    rw [this, Option.map_some, ← List.dropLast_eq_take]
  · rw [ite_eq_right h]
    have : (List.range (s.length + 1)).find? (fun k => Rs.pChar c (s.toList.drop k) == some (s.length - k)) = none := by
      rw [List.find?_eq_none]
      intro k _ e
      exact h ((key k).1 e).2
    rw [this]; rfl

/-- The characters `c` at the end are taken away, all of them. -/
theorem u3_args_trim_end (s : String) (c : Char) : (Rs.trimEndMatches s (Rs.pChar c)).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
  unfold Rs.trimEndMatches
  have g : ∀ n (s : String), s.length ≤ n → (Rs.trimEndMatches.go (Rs.pChar c) n s).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
    intro n
    induction n with
    | zero =>
      intro s h
      rw [← String.length_toList] at h
      have : s.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
      unfold Rs.trimEndMatches.go; rw [this]; rfl
    | succ n ih =>
      intro s h
      unfold Rs.trimEndMatches.go
      rw [u3_args_strip_end]
      rcases List.eq_nil_or_concat s.toList with e | ⟨l, d, e⟩
      · rw [e]; simp only [List.getLast?_nil, reduceCtorEq, ite_false]; rw [e]; rfl
      · rw [e]
        by_cases q : d = c
        · subst q
          have hl : s.length = l.length + 1 := by rw [← String.length_toList, e]; simp
          simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, ite_true, List.dropLast_concat, String.length_ofList]
          rw [ite_eq_left (by omega), ih _ (by rw [String.length_ofList]; omega), String.toList_ofList]
          simp
        · simp [q, e]
  exact g _ s le_rfl

theorem u3_args_takeBytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem u3_args_slen (s : String) : Rs.slen s = Rs.bytesOf s.toList := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  generalize s.toList = l
  simp only [Rs.slen, Rs.bytesOf]
  congr 1
  induction l with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, List.sum_cons, ← ih, String.ofList_cons]; simp


/-- The bytes from the end of `a` to the end of `b`. -/
theorem u3_args_getStr (s : String) (a b r : List Char) (e : s.toList = a ++ b ++ r) (lo hi : Int) (h1 : lo = Rs.bytesOf a) (h2 : hi = Rs.bytesOf (a ++ b)) :
    Rs.getStr s lo hi = some (String.ofList b) := by
  have le : Rs.bytesOf a ≤ Rs.bytesOf (a ++ b) := by unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  subst h1 h2
  unfold Rs.getStr
  rw [ite_eq_right (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega), Int.toNat_natCast, Int.toNat_natCast, e, u3_args_takeBytes]
  rw [List.append_assoc, u3_args_takeBytes]
  simp

theorem u3_args_front (f : Char → Bool) (n : Nat) (l : List Char) (h : l.length ≤ n) : Rs.stripFront (Rs.pFn f) n l = l.dropWhile f := by
  induction n generalizing l with
  | zero => have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons c r =>
      unfold Rs.stripFront Rs.pFn
      by_cases q : f c = true
      · simp only [q, ite_true, List.dropWhile_cons, List.drop_succ_cons, List.drop_zero]
        exact ih r (by simp at h; omega)
      · simp [q]

theorem u3_args_trim_front (s : String) (f : Char → Bool) : Rs.trimStartMatches s (Rs.pFn f) = String.ofList (s.toList.dropWhile f) := by
  unfold Rs.trimStartMatches
  rw [u3_args_front f _ _ (by rw [String.length_toList])]

/-! ## One word -/

/-- The long names, and the letter each one stands for. -/
def u3_long_names : List (String × Char) :=
  [("output", 'o'), ("columns", 'c'), ("decimals", 'd'), ("height", 'z'), ("time", 't'), ("skip-lines", 's'), ("verbose", 'v'), ("inverse", 'I'), ("help", 'h'), ("version", 'V')]

/-- A word `--name` or `--name=value`: the letter of the name and the value after the first `=`, refused exactly when the name is not one of the ten. -/
theorem u3_option_long (arg long : String) (h : arg = "--" ++ long) :
    Gen.bin.cct.option_of (α := α) arg =
      let p : String × Option String := match Rs.splitOnce long (Rs.pChar '=') with | some (name, value) => (name, some value) | none => (long, none)
      match u3_long_names.lookup p.1 with
      | some key => .ok (some (key, p.2))
      | none => .error ("unknown option " ++ arg) := by
  have s : Rs.stripPrefix arg (Rs.pStr "--") = some long := (u3_args_strip_str arg "--" long).2 h
  unfold Gen.bin.cct.option_of
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [s]
  dsimp only
  have key : ∀ (name : String) (value : Option String), (match name with
      | "output" => (Except.ok (some ('o', value)) : Except String (Option (Char × Option String)))
      | "columns" => .ok (some ('c', value))
      | "decimals" => .ok (some ('d', value))
      | "height" => .ok (some ('z', value))
      | "time" => .ok (some ('t', value))
      | "skip-lines" => .ok (some ('s', value))
      | "verbose" => .ok (some ('v', value))
      | "inverse" => .ok (some ('I', value))
      | "help" => .ok (some ('h', value))
      | "version" => .ok (some ('V', value))
      | _ => .error ("unknown option " ++ arg)) = match u3_long_names.lookup name with
      | some key => .ok (some (key, value))
      | none => .error ("unknown option " ++ arg) := by
    intro name value
    by_cases c0 : name = "output"
    · subst c0; rfl
    by_cases c1 : name = "columns"
    · subst c1; rfl
    by_cases c2 : name = "decimals"
    · subst c2; rfl
    by_cases c3 : name = "height"
    · subst c3; rfl
    by_cases c4 : name = "time"
    · subst c4; rfl
    by_cases c5 : name = "skip-lines"
    · subst c5; rfl
    by_cases c6 : name = "verbose"
    · subst c6; rfl
    by_cases c7 : name = "inverse"
    · subst c7; rfl
    by_cases c8 : name = "help"
    · subst c8; rfl
    by_cases c9 : name = "version"
    · subst c9; rfl
    have q : u3_long_names.lookup name = none := by
      unfold u3_long_names
      rw [List.lookup_eq_none_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> assumption
    rw [q]
    split <;> first | rfl | exact absurd rfl ‹_›
  exact key _ _

/-- A word that does not start with `--`: no option without a `-` or for `-` alone; `f` for letters that are all of h, v and I; else the first letter must be one of c, d, o, z, t, s, and what follows it is its value; any other is refused. -/
theorem u3_option_short (arg : String) (h : ∀ long, arg ≠ "--" ++ long) :
    Gen.bin.cct.option_of (α := α) arg = match arg.toList with
      | '-' :: key :: value =>
        if (key :: value).all (fun c => c = 'h' ∨ c = 'v' ∨ c = 'I') then .ok (some ('f', none))
        else if key = 'c' ∨ key = 'd' ∨ key = 'o' ∨ key = 'z' ∨ key = 't' ∨ key = 's' then .ok (some (key, if value = [] then none else some (String.ofList value)))
        else .error ("unknown option " ++ arg)
      | _ => .ok none := by
  have s : Rs.stripPrefix arg (Rs.pStr "--") = none := by
    cases q : Rs.stripPrefix arg (Rs.pStr "--") with
    | none => rfl
    | some t => exact absurd ((u3_args_strip_str arg "--" t).1 q) (h t)
  unfold Gen.bin.cct.option_of
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [s, u3_args_strip_char]
  dsimp only
  cases q : arg.toList with
  | nil => rfl
  | cons c r =>
    dsimp only
    by_cases hc : c = '-'
    · subst hc
      rw [ite_eq_left rfl]
      cases r with
      | nil => rfl
      | cons key value =>
        have e : Option.filter (fun short : String => !short.isEmpty) (some (String.ofList (key :: value))) = some (String.ofList (key :: value)) := by
          rw [Option.filter_some, ite_eq_left]
          rw [Bool.not_eq_true']
          rw [Bool.eq_false_iff]
          intro g
          rw [String.isEmpty_iff] at g
          have := congrArg String.toList g
          simp at this
        rw [e]
        dsimp only
        have ch : Rs.chars (String.ofList (key :: value)) = (key :: value).toArray := by unfold Rs.chars; rw [String.toList_ofList]
        rw [ch]
        have g0 : (Rs.getO (key :: value).toArray 0).getD '-' = key := rfl
        rw [g0]
        have al : (key :: value).toArray.all (fun flag => decide (flag = 'h' ∨ flag = 'v' ∨ flag = 'I')) = (key :: value).all (fun c => c = 'h' ∨ c = 'v' ∨ c = 'I') := by simp
        rw [al]
        by_cases a1 : (key :: value).all (fun c => c = 'h' ∨ c = 'v' ∨ c = 'I') = true
        · rw [ite_eq_left a1]; exact (ite_eq_left a1).symm
        rw [ite_eq_right a1]
        refine Eq.trans ?_ (ite_eq_right a1).symm
        have a2 : ((key = 'c') ∨ (key = 'd') ∨ (key = 'o') ∨ (key = 'z') ∨ (key = 't') ∨ (key = 's')) ↔ (key = 'c' ∨ key = 'd' ∨ key = 'o' ∨ key = 'z' ∨ key = 't' ∨ key = 's') := Iff.rfl
        by_cases a3 : key = 'c' ∨ key = 'd' ∨ key = 'o' ∨ key = 'z' ∨ key = 't' ∨ key = 's'
        · rw [ite_eq_left a3, ite_eq_right (by rw [decide_eq_true_eq]; exact not_not.mpr a3)]
          have k1 : key.toNat < 128 := by rcases a3 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have k2 : key.utf8Size = 1 := by rcases a3 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have sl : Rs.sliceStr (String.ofList (key :: value)) 1 (Rs.slen (String.ofList (key :: value))) = String.ofList value := by
            have := u3_args_getStr (String.ofList (key :: value)) [key] value [] (by simp) 1 (Rs.slen (String.ofList (key :: value))) (by simp [Rs.bytesOf, k2]) (by rw [u3_args_slen, String.toList_ofList]; rfl)
            unfold Rs.sliceStr
            rw [this]; rfl
          rw [sl]
          have em : (!(String.ofList value).isEmpty) = true ↔ ¬ value = [] := by
            rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, String.isEmpty_iff]
            exact not_congr ⟨fun h => by simpa using congrArg String.toList h, fun h => by subst h; rfl⟩
          by_cases a4 : value = []
          · rw [ite_eq_left a4, ite_eq_right (fun h => em.1 h a4)]
          · rw [ite_eq_right a4, ite_eq_left (em.2 a4)]
        · rw [ite_eq_right a3, ite_eq_left (by rw [decide_eq_true_eq]; exact a3)]
    · rw [ite_eq_right hc]
      refine Eq.trans (b := Except.ok none) rfl ?_
      split
      · next k => exact absurd (List.cons.inj k).1 hc
      · rfl

/-- The value of an option: the text stuck to it, and the place stays; else the next word, and the place goes to it; refused, with the letter, exactly when there is none. -/
theorem u3_option_value (args : Array String) (index : Int) (key : Char) (attached : Option String) :
    Gen.bin.cct.option_value (α := α) args index key attached = match attached with
      | some text => .ok (text, index)
      | none => match Rs.getO args (index + 1) with
        | some text => .ok (text, index + 1)
        | none => .error ("missing -" ++ String.singleton key ++ " value", index + 1) := by
  unfold Gen.bin.cct.option_value
  cases attached with
  | some text => rfl
  | none =>
    dsimp only [bind, Except.bind, pure, Except.pure]
    cases Rs.getO args (index + 1) <;> rfl

/-! ## The whole line -/

/-- What the words say, before the columns are looked at. -/
structure U3Said (α : Type) where
  help : Bool
  version : Bool
  inverse : Bool
  decimals : Option Int
  z : Option α
  t : Option α
  columns : Option String
  skip_lines : Int
  output : Option String
  parts : Array String
  files : Array String

/-- What a run of letters says. -/
def u3_flags (said : U3Said α) (key : Char) (letters : List Char) : U3Said α :=
  if letters = [] then said
  else if key = 'V' then { said with version := true }
  else if key = 'h' then { said with help := true }
  else if key = 'I' then { said with inverse := true }
  else if key = 'f' then { said with help := said.help || letters.contains 'h', inverse := said.inverse || letters.contains 'I' }
  else said

/-- What the option `key` says with its value; the refusals name the value. -/
def u3_set (said : U3Said α) (key : Char) (value : String) : Except String (U3Said α) :=
  if key = 'd' then match (Rs.parseInt 0 (2 ^ 64 - 1) value).toOption.filter (fun count => decide (count ≤ 60000)) with
    | some n => .ok { said with decimals := some n }
    | none => .error ("-d " ++ value ++ " is not a decimal count")
  else if key = 'z' then match Gen.bin.cct.number_option 'z' value with
    | .ok x => .ok { said with z := some x }
    | .error message => .error message
  else if key = 't' then match Gen.bin.cct.number_option 't' value with
    | .ok x => .ok { said with t := some x }
    | .error message => .error message
  else if key = 'c' then .ok { said with columns := some value }
  else if key = 's' then match Rs.parseInt (-2 ^ 63) (2 ^ 63 - 1) value with
    | .ok n => .ok { said with skip_lines := n }
    | .error _ => .error ("-s " ++ value ++ " is not a line count")
  else .ok { said with output := some value }

/-- One word: what it says, and whether it takes the next word for its value. An operand is a part of the definition when it is the first one or starts with `+`, else a file. -/
def u3_word (said : U3Said α) (word : String) (next : Option String) : Except String (U3Said α × Bool) :=
  match Gen.bin.cct.option_of (α := α) word with
  | .error message => .error message
  | .ok none =>
    if said.parts = #[] ∨ word.toList.head? = some '+' then .ok ({ said with parts := said.parts.push word }, false)
    else .ok ({ said with files := said.files.push word }, false)
  | .ok (some (key, attached)) =>
    if key = 'd' ∨ key = 'z' ∨ key = 't' ∨ key = 'c' ∨ key = 's' ∨ key = 'o' then
      match attached, next with
      | some value, _ => (u3_set said key value).map fun said => (said, false)
      | none, some value => (u3_set said key value).map fun said => (said, true)
      | none, none => .error ("missing -" ++ String.singleton key ++ " value")
    else .ok (u3_flags said key (word.toList.dropWhile (· == '-')), false)

/-- The words, one after the other. -/
def u3_words : (words : List String) → U3Said α → Except String (U3Said α)
  | [], said => .ok said
  | word :: rest, said => match u3_word said word rest.head? with
    | .error message => .error message
    | .ok (said, false) => u3_words rest said
    | .ok (said, true) => u3_words rest.tail said
termination_by words => words.length
decreasing_by all_goals simp

def u3_args_state (said : U3Said α) (index : Int) : Bool × Bool × Bool × Option Int × Option α × Option α × Option String × Int × Option String × Array String × Array String × Int :=
  (said.help, said.version, said.inverse, said.decimals, said.z, said.t, said.columns, said.skip_lines, said.output, said.parts, said.files, index)

theorem u3_args_loop (args : List String)
    (f : ℕ → Bool × Bool × Bool × Option Int × Option α × Option α × Option String × Int × Option String × Array String × Array String × Int → Except String (ForInStep (Bool × Bool × Bool × Option Int × Option α × Option α × Option String × Int × Option String × Array String × Array String × Int)))
    (hend : ∀ x s, f x (u3_args_state s args.length) = .ok (.done (u3_args_state s args.length)))
    (hstep : ∀ x s (k : ℕ) word rest, args.drop k = word :: rest → f x (u3_args_state s k) = match u3_word s word rest.head? with
      | .error message => .error message
      | .ok (said, taken) => .ok (.yield (u3_args_state said (if taken = true then (k : Int) + 1 + 1 else k + 1))))
    (l : List ℕ) (k : ℕ) (hk : k ≤ args.length) (few : args.length - k < l.length) (s : U3Said α) :
    ∃ j, forIn l (u3_args_state s k) f = (u3_words (args.drop k) s).map fun s => u3_args_state s j := by
  induction l generalizing k s with
  | nil => simp at few
  | cons n l ih =>
    rw [List.forIn_cons]
    cases q : args.drop k with
    | nil =>
      have hk' : k = args.length := by have := congrArg List.length q; rw [List.length_drop, List.length_nil] at this; omega
      subst hk'
      rw [hend, u3_words]
      exact ⟨args.length, rfl⟩
    | cons word rest =>
      have len := congrArg List.length q
      rw [List.length_drop, List.length_cons] at len
      simp only [List.length_cons] at few
      rw [hstep n s k word rest q, u3_words]
      cases w : u3_word s word rest.head? with
      | error message => exact ⟨0, rfl⟩
      | ok p =>
        obtain ⟨said, taken⟩ := p
        have d1 : args.drop (k + 1) = rest := by rw [← List.drop_drop, q]; rfl
        cases taken with
        | false =>
          obtain ⟨j, h⟩ := ih (k + 1) (by omega) (by omega) said
          rw [d1] at h
          exact ⟨j, h⟩
        | true =>
          have hr : rest ≠ [] := by
            rintro rfl
            unfold u3_word at w
            generalize Gen.bin.cct.option_of (α := α) word = o at w
            split at w
            · cases w
            · split_ifs at w <;> cases w
            · split_ifs at w
              · split at w
                · next v => generalize u3_set s _ _ = y at w; cases y <;> cases w
                · next h => cases h
                · cases w
              · cases w
          have := List.length_pos_iff.mpr hr
          obtain ⟨j, h⟩ := ih (k + 2) (by omega) (by omega) said
          have d2 : args.drop (k + 2) = rest.tail := by rw [← List.drop_drop, ← List.drop_one, ← d1, List.drop_drop, List.drop_drop]
          rw [d2] at h
          exact ⟨j, h⟩

theorem u3_args_flags (said : U3Said α) (key : Char) (letters : List Char) (f : Char → Bool × Bool × Bool → Except String (ForInStep (Bool × Bool × Bool)))
    (hf : ∀ c h v i, f c (h, v, i) = .ok (.yield ((u3_flags { said with help := h, version := v, inverse := i } key [c]).help, (u3_flags { said with help := h, version := v, inverse := i } key [c]).version, (u3_flags { said with help := h, version := v, inverse := i } key [c]).inverse))) :
    forIn letters (said.help, said.version, said.inverse) f = .ok ((u3_flags said key letters).help, (u3_flags said key letters).version, (u3_flags said key letters).inverse) := by
  induction letters generalizing said with
  | nil => rfl
  | cons c l ih =>
    rw [List.forIn_cons, hf]
    have := ih (u3_flags said key [c]) (by
      intro d h v i
      rw [hf]
      unfold u3_flags
      by_cases k1 : key = 'V'
      · simp [k1]
      by_cases k2 : key = 'h'
      · simp [k1, k2]
      by_cases k3 : key = 'I'
      · simp [k1, k2, k3]
      by_cases k4 : key = 'f'
      · simp [k1, k2, k3, k4]
      · simp [k1, k2, k3, k4])
    refine Eq.trans this ?_
    unfold u3_flags
    by_cases k1 : key = 'V'
    · simp only [k1]; cases l <;> simp
    by_cases k2 : key = 'h'
    · simp only [k1, k2]; cases l <;> simp
    by_cases k3 : key = 'I'
    · simp only [k1, k2, k3]; cases l <;> simp
    by_cases k4 : key = 'f'
    · simp only [k1, k2, k3, k4]; cases l <;> simp [Bool.or_assoc]
    · simp only [k1, k2, k3, k4]; cases l <;> simp

theorem u3_args_letter (said : U3Said α) (key c : Char) : u3_flags said key [c] =
    if key = 'V' then { said with version := true } else if key = 'h' then { said with help := true } else if key = 'I' then { said with inverse := true }
    else if key = 'f' then { said with help := said.help || c == 'h', inverse := said.inverse || c == 'I' } else said := by
  unfold u3_flags
  rw [ite_eq_right (by simp)]
  have e1 : ([c].contains 'h') = (c == 'h') := by
    by_cases h : c = 'h'
    · subst h; rfl
    · rw [beq_eq_false_iff_ne.2 h]; simp [Ne.symm h]
  have e2 : ([c].contains 'I') = (c == 'I') := by
    by_cases h : c = 'I'
    · subst h; rfl
    · rw [beq_eq_false_iff_ne.2 h]; simp [Ne.symm h]
  rw [e1, e2]

theorem u3_args_pair {β : Type} (key c : Char) (V H I E : β) : (match (key, c) with
      | ('V', _) => V
      | ('h', _) => H
      | ('f', 'h') => H
      | ('I', _) => I
      | ('f', 'I') => I
      | _ => E) = if key = 'V' then V else if key = 'h' then H else if key = 'I' then I else if key = 'f' ∧ c = 'h' then H else if key = 'f' ∧ c = 'I' then I else E := by
  by_cases q1 : key = 'V'
  · subst q1; rfl
  by_cases q2 : key = 'h'
  · subst q2; rfl
  by_cases q3 : key = 'I'
  · subst q3; rfl
  rw [ite_eq_right q1, ite_eq_right q2, ite_eq_right q3]
  by_cases q4 : key = 'f'
  · subst q4
    by_cases r1 : c = 'h'
    · subst r1; rfl
    by_cases r2 : c = 'I'
    · subst r2; rfl
    rw [ite_eq_right (fun h => r1 h.2), ite_eq_right (fun h => r2 h.2)]
    delta u3_args_pair.match_1
    dsimp only
    rw [dite_eq_right q1, dite_eq_right q2, dite_eq_left rfl]
    show dite (c = 'h') _ _ = _
    rw [dite_eq_right r1, dite_eq_right r2]
  · rw [ite_eq_right (fun h => q4 h.1), ite_eq_right (fun h => q4 h.1)]
    delta u3_args_pair.match_1
    dsimp only
    rw [dite_eq_right q1, dite_eq_right q2, dite_eq_right q4, dite_eq_right q3]

theorem u3_args_flags_keep (said : U3Said α) (key : Char) (letters : List Char) :
    (u3_flags said key letters).decimals = said.decimals ∧ (u3_flags said key letters).z = said.z ∧ (u3_flags said key letters).t = said.t ∧ (u3_flags said key letters).columns = said.columns ∧
    (u3_flags said key letters).skip_lines = said.skip_lines ∧ (u3_flags said key letters).output = said.output ∧ (u3_flags said key letters).parts = said.parts ∧ (u3_flags said key letters).files = said.files := by
  unfold u3_flags
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem u3_args_bind {ε σ τ : Type} {x : Except ε σ} {k : σ → Except ε τ} {r : Except ε τ} {w : Int → Except ε σ} (h : ∃ j, x = w j) (hk : ∀ j, (w j >>= k) = r) : (x >>= k) = r := by
  obtain ⟨j, rfl⟩ := h; exact hk j

/-- The columns of the four coordinates and of the rest of the line: 1, 2, 3, 4 and the one after those that are read; or the counts before the first item that is none, which must be as many as the coordinates that are read, the others being 0, and the one after the greatest, 2^31 - 1 at most. -/
def u3_columns (said : U3Said α) : Except String (Array Int × Int) :=
  let wanted : Int := 4 - (if said.z.isSome then 1 else 0) - (if said.t.isSome then 1 else 0)
  match said.columns with
  | none => .ok (#[1, 2, 3, 4], wanted + 1)
  | some text =>
    let given := (((Rs.split text (Rs.pChar ',')).map fun column => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim column)).toOption).toList.takeWhile (·.isSome)).filterMap id
    if (given.length : Int) = wanted then
      let columns := (given ++ [0, 0, 0, 0]).take 4
      .ok (columns.toArray, min (columns.foldl max 0 + 1) (2 ^ 31 - 1))
    else .error ("Too few input columns given: '" ++ text ++ "'")

theorem u3_args_max (g : Option Int → Int → Option Int) (hg : ∀ y x, g (some y) x = some (max y x)) (l : List Int) (a : Int) : l.foldl g (some a) = some (l.foldl max a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, List.foldl_cons, hg, ih]

theorem u3_args_greatest (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) (n : l ≠ []) :
    (Option.map (fun last => Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (last + 1))) (Rs.maxBy Rs.cmpI l.toArray)).getD 1 = min (l.foldl max 0 + 1) (2 ^ 31 - 1) := by
  unfold Rs.maxBy
  rw [List.foldl_toArray]
  cases l with
  | nil => exact absurd rfl n
  | cons a l =>
    rw [List.foldl_cons, u3_args_max _ _ l a, List.foldl_cons, max_eq_right (h a (by simp))]
    · have low : a ≤ l.foldl max a := by
        clear h n
        induction l generalizing a with
        | nil => exact le_rfl
        | cons b l ih => rw [List.foldl_cons]; exact le_trans (le_max_left a b) (ih _)
      have := h a (by simp)
      show Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (l.foldl max a + 1)) = _
      unfold Rs.imax Rs.imin
      omega
    · intro y x
      dsimp only
      unfold Rs.cmpI
      rcases lt_trichotomy y x with h | h | h
      · rw [compare_lt_iff_lt.2 h, ite_eq_right (by decide), max_eq_right h.le]
      · subst h; simp
      · rw [compare_gt_iff_gt.2 h, ite_eq_left (by decide), max_eq_left h.le]

theorem u3_args_nat {s : String} {n : Int} (h : (Rs.parseInt 0 (2 ^ 64 - 1) s).toOption = some n) : 0 ≤ n := by
  unfold Rs.parseInt at h
  dsimp only at h
  split at h
  · split_ifs at h with g
    · cases h; exact g.1
    · cases h
  · cases h

theorem u3_args_fill {ε : Type} (given : List Int) (h : given.length ≤ 4) :
    (forIn (Rs.rangeI 0 (Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0 : Int)).size) (Int.ofNat given.toArray.size))) (Array.replicate (Int.toNat 4) (0 : Int)) fun k (columns : Array Int) => (Except.ok (ForInStep.yield (Rs.setIdx columns k (Rs.idx given.toArray k))) : Except ε (ForInStep (Array Int)))) =
      .ok ((given ++ [0, 0, 0, 0]).take 4).toArray := by
  have r0 : Rs.rangeI 0 0 = #[] := rangeI_nil _ _ (by norm_num)
  have r1 : Rs.rangeI 0 1 = #[0] := by rw [rangeI_cons _ _ (by norm_num), rangeI_nil _ _ (by norm_num)]; rfl
  have r2 : Rs.rangeI 0 2 = #[0, 1] := by rw [rangeI_cons _ _ (by norm_num), rangeI_cons _ _ (by norm_num), rangeI_nil _ _ (by norm_num)]; rfl
  have r3 : Rs.rangeI 0 3 = #[0, 1, 2] := by rw [rangeI_cons _ _ (by norm_num), rangeI_cons _ _ (by norm_num), rangeI_cons _ _ (by norm_num), rangeI_nil _ _ (by norm_num)]; rfl
  match given, h with
  | [], _ => rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0 : Int)).size) (Int.ofNat (([] : List Int).toArray).size) = 0 from rfl, r0]; rfl
  | [a], _ => rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0 : Int)).size) (Int.ofNat ([a].toArray).size) = 1 from rfl, r1, ← Array.forIn_toList]; rfl
  | [a, b], _ => rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0 : Int)).size) (Int.ofNat ([a, b].toArray).size) = 2 from rfl, r2, ← Array.forIn_toList]; rfl
  | [a, b, c], _ => rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0 : Int)).size) (Int.ofNat ([a, b, c].toArray).size) = 3 from rfl, r3, ← Array.forIn_toList]; rfl
  | [a, b, c, d], _ => rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0 : Int)).size) (Int.ofNat ([a, b, c, d].toArray).size) = 4 from rfl, range4, ← Array.forIn_toList]; rfl
  | _ :: _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

/-- The options of a command of under a million words: the words are read in order, the first refusal is the answer; without a definition the command is refused unless help or the version is asked; then the columns; the definition is its parts with a blank between them. -/
theorem u3_options_parse (args : Array String) (few : args.size < Rs.loopFuel) :
    Gen.bin.cct.Options.parse (α := α) args = match u3_words args.toList (U3Said.mk false false false none none none none 0 none #[] #[]) with
      | .error message => .error message
      | .ok said =>
        if said.help = false ∧ said.version = false ∧ said.parts = #[] then .error "missing +proj definition"
        else match u3_columns said with
          | .error message => .error message
          | .ok (columns, comment) => .ok { help := said.help, version := said.version, inverse := said.inverse, decimals := said.decimals, z := said.z, t := said.t, columns := columns, comment := comment, skip_lines := said.skip_lines, output := said.output, definition := Rs.join said.parts " ", files := said.files } := by
  unfold Gen.bin.cct.Options.parse
  extract_lets no1 none1 none2 none3 zero1 empty1 yes1 cols0 cols1
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine u3_args_bind (w := fun j => (u3_words args.toList (U3Said.mk false false false none none none none 0 none #[] #[])).map fun s => u3_args_state s j)
    (u3_args_loop args.toList _ ?_ ?_ (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) 0 (by omega) (by simpa [Std.Legacy.Range.size] using few) (U3Said.mk false false false none none none none 0 none #[] #[])) ?_
  · intro x s
    exact ite_eq_left (by simp [u3_args_state])
  · intro x s k word rest h
    have len := congrArg List.length h
    rw [List.length_drop, List.length_cons] at len
    have hk : k < args.size := by rw [← Array.length_toList]; omega
    have hw : Rs.idx args (k : Int) = word := by
      rw [idx_eq _ _ (by simpa using hk)]
      have : args.toList[k]? = some word := by rw [← List.head?_drop, h]; rfl
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hk] at this
      simpa using this
    have hn : Rs.getO args ((k : Int) + 1) = rest.head? := by
      unfold Rs.getO
      have : ((k : Int) + 1).toNat = k + 1 := by omega
      rw [this, ← Array.getElem?_toList, ← List.head?_drop, ← List.drop_drop, h]; rfl
    refine (ite_eq_right (not_not.mpr (by show (k : Int) < (args.size : Int); omega))).trans ?_
    obtain ⟨help, version, inverse, decimals, z, t, columns, skip_lines, output, parts, files⟩ := s
    dsimp only [u3_args_state]
    rw [hw]
    unfold u3_word
    generalize Gen.bin.cct.option_of (α := α) word = o
    cases o with
    | error message => rfl
    | ok o =>
      cases o with
      | none =>
        dsimp only [bind, Except.bind, pure, Except.pure]
        have e : (parts.isEmpty = true ∨ Rs.startsWith word (Rs.pChar '+') = true) ↔ (parts = #[] ∨ word.toList.head? = some '+') := or_congr Array.isEmpty_iff (u3_args_starts_char _ _)
        by_cases c : parts = #[] ∨ word.toList.head? = some '+'
        · rw [ite_eq_left c]; exact (ite_eq_left (e.2 c)).trans rfl
        · rw [ite_eq_right c]; exact (ite_eq_right (fun g => c (e.1 g))).trans rfl
      | some o =>
        obtain ⟨key, attached⟩ := o
        dsimp only [bind, Except.bind, pure, Except.pure]
        rw [u3_option_value, hn]
        by_cases k1 : key = 'd'
        · subst k1
          rw [ite_eq_left (by decide)]
          cases attached with
          | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_left rfl, show Gen.bin.cct.MAX_DECIMALS (α := α) = 60000 from rfl]; cases (Rs.parseInt 0 (2 ^ 64 - 1) value).toOption.filter (fun count => decide (count ≤ 60000)) <;> rfl
          | none =>
            cases rest.head? with
            | none => rfl
            | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_left rfl, show Gen.bin.cct.MAX_DECIMALS (α := α) = 60000 from rfl]; cases (Rs.parseInt 0 (2 ^ 64 - 1) value).toOption.filter (fun count => decide (count ≤ 60000)) <;> rfl
        by_cases k2 : key = 'z'
        · subst k2
          rw [ite_eq_left (by decide)]
          cases attached with
          | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; cases Gen.bin.cct.number_option (α := α) 'z' value <;> rfl
          | none =>
            cases rest.head? with
            | none => rfl
            | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; cases Gen.bin.cct.number_option (α := α) 'z' value <;> rfl
        by_cases k3 : key = 't'
        · subst k3
          rw [ite_eq_left (by decide)]
          cases attached with
          | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; cases Gen.bin.cct.number_option (α := α) 't' value <;> rfl
          | none =>
            cases rest.head? with
            | none => rfl
            | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; cases Gen.bin.cct.number_option (α := α) 't' value <;> rfl
        by_cases k4 : key = 'c'
        · subst k4
          rw [ite_eq_left (by decide)]
          cases attached with
          | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; rfl
          | none =>
            cases rest.head? with
            | none => rfl
            | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; rfl
        by_cases k5 : key = 's'
        · subst k5
          rw [ite_eq_left (by decide)]
          cases attached with
          | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; cases Rs.parseInt (-2 ^ 63) (2 ^ 63 - 1) value <;> rfl
          | none =>
            cases rest.head? with
            | none => rfl
            | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]; cases Rs.parseInt (-2 ^ 63) (2 ^ 63 - 1) value <;> rfl
        by_cases k6 : key = 'o'
        · subst k6
          rw [ite_eq_left (by decide)]
          cases attached with
          | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rfl
          | none =>
            cases rest.head? with
            | none => rfl
            | some value => dsimp only [Except.mapError, u3_set]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rw [ite_eq_right (by decide)]; rfl
        rw [ite_eq_right (by simp [k1, k2, k3, k4, k5, k6])]
        split
        · exact absurd rfl k1
        · exact absurd rfl k2
        · exact absurd rfl k3
        · exact absurd rfl k4
        · exact absurd rfl k5
        · exact absurd rfl k6
        generalize hx : (forIn (Rs.chars (Rs.trimStartMatches word (Rs.pChar '-'))) (help, version, inverse) _ : Except String (Bool × Bool × Bool)) = r
        have fl : r = .ok ((u3_flags (U3Said.mk help version inverse decimals z t columns skip_lines output parts files) key (word.toList.dropWhile (· == '-'))).help,
            (u3_flags (U3Said.mk help version inverse decimals z t columns skip_lines output parts files) key (word.toList.dropWhile (· == '-'))).version,
            (u3_flags (U3Said.mk help version inverse decimals z t columns skip_lines output parts files) key (word.toList.dropWhile (· == '-'))).inverse) := by
          rw [← hx]
          have ch : Rs.chars (Rs.trimStartMatches word (Rs.pChar '-')) = (word.toList.dropWhile (· == '-')).toArray := by
            unfold Rs.chars Rs.pChar
            rw [u3_args_trim_front, String.toList_ofList]
          rw [ch, List.forIn_toArray]
          refine u3_args_flags (U3Said.mk help version inverse decimals z t columns skip_lines output parts files) key _ _ ?_
          clear hx few len hk hw hn
          clear h
          intro c h v i
          rw [u3_args_letter]
          have hy : yes1 = true := rfl
          rw [hy]
          dsimp only
          refine (u3_args_pair key c _ _ _ _).trans ?_
          by_cases q1 : key = 'V'
          · rw [ite_eq_left q1, ite_eq_left q1]
          rw [ite_eq_right q1, ite_eq_right q1]
          by_cases q2 : key = 'h'
          · rw [ite_eq_left q2, ite_eq_left q2]
          rw [ite_eq_right q2, ite_eq_right q2]
          by_cases q3 : key = 'I'
          · rw [ite_eq_left q3, ite_eq_left q3]
          rw [ite_eq_right q3, ite_eq_right q3]
          by_cases q4 : key = 'f'
          · rw [ite_eq_left q4]
            by_cases r1 : c = 'h'
            · subst r1; rw [ite_eq_left ⟨q4, rfl⟩]; cases h <;> cases i <;> rfl
            by_cases r2 : c = 'I'
            · subst r2; rw [ite_eq_right (fun h => r1 h.2), ite_eq_left ⟨q4, rfl⟩]; cases h <;> cases i <;> rfl
            rw [ite_eq_right (fun h => r1 h.2), ite_eq_right (fun h => r2 h.2), beq_eq_false_iff_ne.2 r1, beq_eq_false_iff_ne.2 r2]
            cases h <;> cases i <;> rfl
          · rw [ite_eq_right (fun h => q4 h.1), ite_eq_right (fun h => q4 h.1), ite_eq_right q4]
        rw [fl]
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := u3_args_flags_keep (U3Said.mk help version inverse decimals z t columns skip_lines output parts files) key (word.toList.dropWhile (· == '-'))
        dsimp only
        rw [e1, e2, e3, e4, e5, e6, e7, e8]
        rfl
  · intro j
    cases u3_words (α := α) args.toList (U3Said.mk false false false none none none none 0 none #[] #[]) with
    | error message => rfl
    | ok said =>
      obtain ⟨help, version, inverse, decimals, z, t, columns, skip_lines, output, parts, files⟩ := said
      dsimp only [Except.map, bind, Except.bind, pure, Except.pure, u3_args_state]
      have e : ((¬help = true ∧ ¬version = true) ∧ parts.isEmpty = true) ↔ (help = false ∧ version = false ∧ parts = #[]) := by
        rw [Bool.not_eq_true, Bool.not_eq_true, Array.isEmpty_iff, and_assoc]
      by_cases c0 : help = false ∧ version = false ∧ parts = #[]
      · rw [ite_eq_left c0]; exact ite_eq_left (e.2 c0)
      rw [ite_eq_right c0]
      refine (ite_eq_right (fun g => c0 (e.1 g))).trans ?_
      unfold u3_columns
      cases columns with
      | none => rfl
      | some text =>
        dsimp only
        generalize hp : (Rs.split text (Rs.pChar ',')).map (fun column => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim column)).toOption) = parsed
        have gv : Array.filterMap (fun column : Option Int => column) (Rs.takeWhileA (fun column => column.isSome) parsed) = ((parsed.toList.takeWhile (·.isSome)).filterMap id).toArray := by
          apply Array.toList_inj.mp
          unfold Rs.takeWhileA
          rw [Array.toList_filterMap, Array.toList_takeWhile]; rfl
        have pos : ∀ x ∈ (parsed.toList.takeWhile (·.isSome)).filterMap id, 0 ≤ x := by
          intro x hx
          rw [List.mem_filterMap] at hx
          obtain ⟨o, ho, rfl⟩ := hx
          have := List.takeWhile_subset _ ho
          rw [← hp, Array.toList_map, List.mem_map] at this
          obtain ⟨s, -, hs⟩ := this
          exact u3_args_nat hs
        rw [gv]
        generalize (parsed.toList.takeWhile (·.isSome)).filterMap id = given at pos ⊢
        have sz : Int.ofNat given.toArray.size = (given.length : Int) := by simp
        by_cases c1 : (given.length : Int) = (4 - if z.isSome = true then 1 else 0) - if t.isSome = true then 1 else 0
        · rw [ite_eq_left c1]
          refine (ite_eq_right (not_not.mpr (by rw [sz]; exact c1))).trans ?_
          have le : given.length ≤ 4 := by split_ifs at c1 <;> omega
          have ne : 2 ≤ given.length := by split_ifs at c1 <;> omega
          have fill := u3_args_fill (ε := String) given le
          rw [show cols1 = Array.replicate (Int.toNat 4) (0 : Int) from rfl, fill]
          dsimp only
          rw [u3_args_greatest _ ?_ ?_]
          · intro x hx
            have := List.mem_of_mem_take hx
            rcases List.mem_append.mp this with g | g
            · exact pos x g
            · simp at g; omega
          · intro g
            have := congrArg List.length g
            rw [List.length_take, List.length_append] at this
            simp at this
        · rw [ite_eq_right c1]
          exact (ite_eq_left (by rw [sz]; exact c1)).trans rfl

end ProjModel.U3CctArgs
