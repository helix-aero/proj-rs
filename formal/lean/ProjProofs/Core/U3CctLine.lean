import ProjProofs.LemmasC
import ProjModel.Gen.bin.cct

/-! # `cct`: a line of coordinates, the line of a result, the definition of the operation -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.U3CctLine

open LotC

variable {α : Type} [Num α]

/-! ## Texts as lists of characters -/

theorem u3_line_pChar (c : Char) (l : List Char) : Rs.pChar c l = match l with | d :: _ => if d = c then some 1 else none | [] => none := by
  unfold Rs.pChar
  cases l with
  | nil => rfl
  | cons d r => unfold Rs.pFn; by_cases h : d = c <;> simp [h]

theorem u3_line_strip_char (s : String) (c : Char) : Rs.stripPrefix s (Rs.pChar c) = match s.toList with
    | d :: r => if d = c then some (String.ofList r) else none
    | [] => none := by
  unfold Rs.stripPrefix
  rw [u3_line_pChar]
  cases h : s.toList with
  | nil => rfl
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_line_starts_char (s : String) (c : Char) : Rs.startsWith s (Rs.pChar c) = true ↔ s.toList.head? = some c := by
  unfold Rs.startsWith
  rw [u3_line_pChar]
  cases h : s.toList with
  | nil => simp
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_line_starts (s q : String) : Rs.startsWith s (Rs.pStr q) = true ↔ ∃ t, s = q ++ t := by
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

theorem u3_line_strip_str (s q : String) (t : String) : Rs.stripPrefix s (Rs.pStr q) = some t ↔ s = q ++ t := by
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

theorem u3_line_locate_none (c : Char) (l : List Char) (h : c ∉ l) (k : Nat) : Rs.locate (Rs.pChar c) l k = none := by
  induction l generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_line_pChar]
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_line_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [ite_eq_right hd]
    exact ih (fun e => h (by simp [e])) _

theorem u3_line_locate_some (c : Char) (a b : List Char) (h : c ∉ a) (k : Nat) : Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_line_pChar]; simp
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_line_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [List.cons_append, ite_eq_right hd]
    rw [ih (fun e => h (by simp [e]))]
    simp only [List.length_cons]
    congr 2; omega

theorem u3_line_split_once_none (s : String) (c : Char) (h : c ∉ s.toList) : Rs.splitOnce s (Rs.pChar c) = none := by
  unfold Rs.splitOnce; rw [u3_line_locate_none c _ h]; rfl

theorem u3_line_split_once (a b : String) (c : Char) (h : c ∉ a.toList) : Rs.splitOnce (a ++ String.singleton c ++ b) (Rs.pChar c) = some (a, b) := by
  have e : (a ++ String.singleton c ++ b).toList = a.toList ++ c :: b.toList := by simp
  unfold Rs.splitOnce
  rw [e, u3_line_locate_some c _ _ h]
  have d : List.drop (0 + a.toList.length + 1) (a.toList ++ c :: b.toList) = b.toList := by
    rw [show a.toList ++ c :: b.toList = (a.toList ++ [c]) ++ b.toList by simp]
    exact List.drop_left' (by simp)
  simp only [Option.map_some, zero_add] at d ⊢
  rw [d, List.take_left, String.ofList_toList, String.ofList_toList]

theorem u3_line_first (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  induction l with
  | nil => cases h
  | cons d r ih =>
    by_cases q : c = d
    · exact ⟨[], r, by simp [q], by simp⟩
    · obtain ⟨a, b, e, n⟩ := ih (by simpa [q] using h)
      exact ⟨d :: a, b, by simp [e], by simp [q, n]⟩

theorem u3_line_contains_char (s : String) (c : Char) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  unfold Rs.contains
  constructor
  · intro h; by_contra g; rw [u3_line_locate_none c _ g] at h; cases h
  · intro h
    obtain ⟨a, b, e, n⟩ := u3_line_first _ _ h
    rw [e, u3_line_locate_some c _ _ n]; rfl

/-! ## Numbers in base ten -/

theorem u3_line_nat_text (n : Nat) : toString (n : Int) = String.ofList (Nat.toDigits 10 n) := rfl

theorem u3_line_digit (c : Char) : Rs.isDigit (Rs.cp c) = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Rs.isDigit Rs.cp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem u3_line_toDigits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, Rs.isDigit (Rs.cp c) = true := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  unfold Char.isDigit at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact (u3_line_digit c).2 ⟨UInt32.le_iff_toNat_le.mp h.1, UInt32.le_iff_toNat_le.mp h.2⟩

theorem u3_line_digits (n : Nat) : Rs.digits (Nat.toDigits 10 n) = some n := by
  unfold Rs.digits
  have a : (Nat.toDigits 10 n).all (fun c => Rs.isDigit (Rs.cp c)) = true := List.all_eq_true.mpr (u3_line_toDigits n)
  have e : (Nat.toDigits 10 n).isEmpty = false := by
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    cases h : Nat.toDigits 10 n with
    | nil => rw [h] at this; simp at this
    | cons a b => rfl
  rw [a, e, ite_eq_right (by decide)]
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by omega) (by omega)
  rw [Nat.ofDigitChars_eq_foldl] at this
  exact congrArg some this

theorem u3_line_parse_nat (lo hi : Int) (n : Nat) (h1 : lo ≤ n) (h2 : (n : Int) ≤ hi) : Rs.parseInt lo hi (toString (n : Int)) = .ok (n : Int) := by
  rw [u3_line_nat_text]
  unfold Rs.parseInt
  rw [String.toList_ofList]
  have d := u3_line_digits n
  cases q : Nat.toDigits 10 n with
  | nil => rw [q] at d; cases d
  | cons c r =>
    have hc := (u3_line_digit c).1 (u3_line_toDigits n c (by rw [q]; simp))
    have n1 : c ≠ '+' := by rintro rfl; revert hc; decide
    have n2 : c ≠ '-' := by rintro rfl; revert hc; decide
    split
    · rename_i e; exact absurd (List.cons.inj e).1 n1
    · rename_i e; exact absurd (List.cons.inj e).1 n2
    · rw [← q, d]
      exact ite_eq_left ⟨h1, h2⟩

/-- The text of an integer is read back as it. -/
theorem u3_line_parse_int (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) : Rs.parseInt lo hi (toString x) = .ok x := by
  cases x with
  | ofNat n => exact u3_line_parse_nat lo hi n h1 h2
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
    have d := u3_line_digits (m + 1)
    have l0 : lo < 0 := by omega
    simp only [d, l0, ite_true]
    exact ite_eq_left ⟨h1, h2⟩

/-! ## The ends of a text -/

theorem u3_line_strip_end (s : String) (c : Char) : Rs.stripSuffix s (Rs.pChar c) = if s.toList.getLast? = some c then some (String.ofList s.toList.dropLast) else none := by
  unfold Rs.stripSuffix
  have key : ∀ k, (Rs.pChar c (s.toList.drop k) == some (s.length - k)) = true ↔ k + 1 = s.toList.length ∧ s.toList.getLast? = some c := by
    intro k
    rw [u3_line_pChar, ← String.length_toList]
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
theorem u3_line_trim_end (s : String) (c : Char) : (Rs.trimEndMatches s (Rs.pChar c)).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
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
      rw [u3_line_strip_end]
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

theorem u3_line_front (f : Char → Bool) (n : Nat) (l : List Char) (h : l.length ≤ n) : Rs.stripFront (Rs.pFn f) n l = l.dropWhile f := by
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

theorem u3_line_trim_front (s : String) (f : Char → Bool) : Rs.trimStartMatches s (Rs.pFn f) = String.ofList (s.toList.dropWhile f) := by
  unfold Rs.trimStartMatches
  rw [u3_line_front f _ _ (by rw [String.length_toList])]


/-- By definition: the number of the option, or an error that names the option and gives its text whole, exactly when the text begins with no number. -/
theorem u3_number_option (key : Char) (text : String) :
    Gen.bin.cct.number_option (α := α) key text = match Gen.bin.cct.leading_number (α := α) text with
      | some value => .ok value
      | none => .error ("-" ++ String.singleton key ++ " " ++ text ++ " is not a number") := by
  unfold Gen.bin.cct.number_option Rs.okOr
  cases Gen.bin.cct.leading_number (α := α) text <;> rfl

/-! ## A line of coordinates -/

/-- One field of a line: a field that is missing or no number is infinite; a number too large to be read refuses the line. -/
def u3_field (options : Gen.bin.cct.Options α) (line : String) (k : Int) : Option α :=
  match Gen.bin.cct.leading_number (Gen.bin.cct.column (α := α) line (Rs.idx options.columns k)) with
  | some value => if Num.isInfinite value = true then none else some value
  | none => some Num.infinity

/-- A line gives a point exactly when none of the fields read is too large and x is not infinite; each coordinate comes from its own column, z and t from the options when they are set there, and then their column is not read. -/
theorem u3_parse_coord (line : String) (options : Gen.bin.cct.Options α) (c : Gen.engine.Coord α) :
    Gen.bin.cct.parse_coord line options = some c ↔
      u3_field options line 0 = some c.x ∧ u3_field options line 1 = some c.y ∧
      (match options.z with | some z => some z | none => u3_field options line 2) = some c.z ∧
      (match options.t with | some t => some t | none => u3_field options line 3) = some c.t ∧ ¬ Num.eq c.x Num.infinity := by
  have e : Gen.bin.cct.parse_coord line options = (u3_field options line 0).bind fun x => (u3_field options line 1).bind fun y =>
      (match options.z with | some z => some z | none => u3_field options line 2).bind fun z =>
      (match options.t with | some t => some t | none => u3_field options line 3).bind fun t =>
      if Num.eq x Num.infinity then none else some { x := x, y := y, z := z, t := t } := by
    unfold Gen.bin.cct.parse_coord
    extract_lets read
    have r : ∀ k, read k = u3_field options line k := by
      intro k
      dsimp only [read]
      unfold u3_field
      cases Gen.bin.cct.leading_number (α := α) (Gen.bin.cct.column (α := α) line (Rs.idx options.columns k)) <;> rfl
    clear_value read
    simp only [r]
    have h1 : ∀ d : Option α, (Option.map some options.z).getD d = match options.z with | some z => some z | none => d := by intro d; cases options.z <;> rfl
    have h2 : ∀ d : Option α, (Option.map some options.t).getD d = match options.t with | some z => some z | none => d := by intro d; cases options.t <;> rfl
    simp only [h1, h2]
    refine congrArg (Option.bind _) (funext fun x => ?_)
    refine congrArg (Option.bind _) (funext fun y => ?_)
    refine congrArg (Option.bind _) (funext fun z => ?_)
    refine congrArg (Option.bind _) (funext fun t => ?_)
    by_cases g : Num.eq x Num.infinity <;> simp [g]
  rw [e]
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, t, ht, h⟩
    by_cases g : Num.eq x Num.infinity
    · rw [ite_eq_left g] at h; cases h
    · rw [ite_eq_right g] at h
      have h := Option.some.inj h
      subst h
      exact ⟨hx, hy, hz, ht, g⟩
  · rintro ⟨hx, hy, hz, ht, g⟩
    exact ⟨_, hx, _, hy, _, hz, _, ht, by rw [ite_eq_right g]⟩

/-- The line of a point: x, y, z, t, two blanks between them, each brought to its column with blanks before and never cut: 14 characters for angles and 13 for distances, then 12 and 12; the time has four decimals; `NaN` is written `nan` as C does. -/
theorem u3_format_point (point : Gen.engine.Coord α) (columns : Gen.bin.cct.Columns) (angles distances : Int) :
    Gen.bin.cct.format_point point columns angles distances =
      Rs.replace (let (width, places) := match columns with | .Angle => (14, angles) | .Distance => (13, distances)
        Rs.padLeft width ' ' (Num.fixed places.toNat point.x) ++ "  " ++ Rs.padLeft width ' ' (Num.fixed places.toNat point.y) ++ "  " ++
        Rs.padLeft 12 ' ' (Num.fixed distances.toNat point.z) ++ "  " ++ Rs.padLeft 12 ' ' (Num.fixed 4 point.t)) (Rs.pStr "NaN") "nan" := by
  unfold Gen.bin.cct.format_point
  cases columns <;> rfl

/-- A text without `NaN` goes through the replacement as it is. -/
theorem u3_replace_none (line : String) (h : Rs.contains line (Rs.pStr "NaN") = false) : Rs.replace line (Rs.pStr "NaN") "nan" = line := by
  have h : Rs.locate (Rs.pStr "NaN") line.toList 0 = none := by
    unfold Rs.contains at h
    cases q : Rs.locate (Rs.pStr "NaN") line.toList 0 with
    | none => rfl
    | some p => rw [q] at h; cases h
  have g : Rs.splitGo (Rs.pStr "NaN") line.length line.toList = [line] := by
    unfold Rs.splitGo
    split
    · rw [String.ofList_toList]
    · rw [h]; dsimp only; rw [String.ofList_toList]
  unfold Rs.replace Rs.split
  rw [g]
  rfl

/-- A line is written with its end of line when the output is open; when it is closed nothing is written there, the answer is an error, and the message goes to the error output. -/
theorem u3_emit (output err_stream : Gen.outside.Sink) (line : String) :
    (output.open' = true → Gen.bin.cct.emit (α := α) output line err_stream = .ok ({ output with bytes := output.bytes ++ Rs.bytes (line ++ "\n") }, err_stream)) ∧
    (output.open' = false → ∃ e, Gen.bin.cct.emit (α := α) output line err_stream = .error (e, output, Gen.outside.Sink.print (α := α) err_stream "cct: write error\n")) := by
  unfold Gen.bin.cct.emit
  dsimp only
  constructor
  · intro h
    have : Gen.outside.Sink.write_all (α := α) output (Rs.bytes (line ++ "\n")) = .ok { output with bytes := output.bytes ++ Rs.bytes (line ++ "\n") } := by
      unfold Gen.outside.Sink.write_all
      rw [ite_eq_right (by rw [h]; decide)]; rfl
    simp only [this]; rfl
  · intro h
    obtain ⟨e, he⟩ : ∃ e, Gen.outside.Sink.write_all (α := α) output (Rs.bytes (line ++ "\n")) = .error e := by
      unfold Gen.outside.Sink.write_all
      rw [ite_eq_left (by rw [h]; decide)]; exact ⟨_, rfl⟩
    simp only [he]; exact ⟨e, rfl⟩

/-! ## The definition of the operation -/

/-- A definition is of the kind PROJ 4 alone reads exactly when one of its words, without the `+` before it and in small letters, starts with `init=epsg:` or `init=ignf:`. -/
theorem u3_names_an_init_crs (definition : String) :
    Gen.bin.cct.names_an_init_crs (α := α) definition = true ↔ ∃ word ∈ Rs.words definition, ∃ rest,
      Rs.lower (String.ofList (word.toList.dropWhile (· == '+'))) = "init=epsg:" ++ rest ∨ Rs.lower (String.ofList (word.toList.dropWhile (· == '+'))) = "init=ignf:" ++ rest := by
  unfold Gen.bin.cct.names_an_init_crs
  rw [Array.any_eq_true']
  refine exists_congr fun word => and_congr Iff.rfl ?_
  dsimp only
  have e : Rs.trimStartMatches word (Rs.pChar '+') = String.ofList (word.toList.dropWhile (· == '+')) := u3_line_trim_front word _
  rw [e, Bool.or_eq_true, u3_line_starts, u3_line_starts]
  constructor
  · rintro (⟨t, h⟩ | ⟨t, h⟩)
    · exact ⟨t, Or.inl h⟩
    · exact ⟨t, Or.inr h⟩
  · rintro ⟨t, h | h⟩
    · exact Or.inl ⟨t, h⟩
    · exact Or.inr ⟨t, h⟩

/-- By definition: a conversion is written alone, any other operation with the database, on one line; an error is its text. -/
theorem u3_coordinate_operation_proj (operation : Gen.iso19111.model.CoordinateOperation α) (db : Gen.iso19111.factory.DatabaseContext α) :
    Gen.bin.cct.coordinate_operation_proj operation db =
      Except.mapError (fun error => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")
        (match operation with
          | .Conversion conversion => conversion.export_to_proj_string
          | other => other.export_to_proj_string_with_database db .Single) := rfl

/-- The operation of a text that is no PROJ string: the code of an authority first, else what the text names; a CRS and any other object are refused with their own message. Its PROJ string is then read. -/
def u3_from_database (text : String) : Except String (Gen.engine.Operation α) :=
  match Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | .error error => .error ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")
  | .ok db =>
    let build (operation : Gen.iso19111.model.CoordinateOperation α) : Except String (Gen.engine.Operation α) :=
      match Gen.bin.cct.coordinate_operation_proj operation db with
      | .error message => .error message
      | .ok definition => Except.mapError (fun error => (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") (Gen.engine.Operation.create definition)
    match (Rs.splitOnce text (Rs.pChar ':')).bind fun p =>
        (Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (Gen.iso19111.factory.AuthorityFactory.create (α := α) db p.1) p.2 .Official).toOption with
    | some operation => build operation
    | none => match Gen.iso19111.json.create_object_from_user_input (α := α) text db with
      | .ok (.Operation operation) => build operation
      | .ok (.Crs _) => .error "Input object is not a coordinate operation, but a CRS."
      | .ok _ => .error "Input object is not a coordinate operation."
      | .error error => .error ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")

/-- The operation of a text: the PROJ 4 form of a CRS is refused; a text with `proj=` or `init=` is read as a PROJ string, any other through the database. -/
def u3_operation_of (text : String) : Except String (Gen.engine.Operation α) :=
  if Gen.bin.cct.names_an_init_crs (α := α) (Rs.trim text) = true then .error "init=epsg:/init=IGNF: syntax not supported in non-PROJ4 emulation mode"
  else if Rs.contains (Rs.trim text) (Rs.pStr "proj=") = true ∨ Rs.contains (Rs.trim text) (Rs.pStr "init=") = true then
    Except.mapError (fun error => (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") (Gen.engine.Operation.create (Rs.trim text))
  else u3_from_database (Rs.trim text)

/-- A definition `@path` is the text of the file, refused with the path exactly when the file is not read; any other definition is its own text. The files and the database come from the outside. -/
theorem u3_resolve_operation (definition : String) :
    (∀ path, definition = "@" ++ path → Gen.bin.cct.resolve_operation (α := α) definition = match Gen.outside.read_to_string (α := α) path with
      | .ok text => u3_operation_of text
      | .error _ => .error ("cannot open " ++ path)) ∧
    (definition.toList.head? ≠ some '@' → Gen.bin.cct.resolve_operation (α := α) definition = u3_operation_of definition) := by
  unfold Gen.bin.cct.resolve_operation
  extract_lets t1 op jp
  have tail : ∀ text : String, jp () text = u3_operation_of (α := α) text := by
    intro text
    dsimp only [jp]
    unfold u3_operation_of
    by_cases c1 : Gen.bin.cct.names_an_init_crs (α := α) (Rs.trim text) = true
    · rw [ite_eq_left c1, ite_eq_left c1]; rfl
    rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : Rs.contains (Rs.trim text) (Rs.pStr "proj=") = true ∨ Rs.contains (Rs.trim text) (Rs.pStr "init=") = true
    · rw [ite_eq_left c2, ite_eq_left c2]
    rw [ite_eq_right c2, ite_eq_right c2]
    unfold u3_from_database
    cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
    | error e => rfl
    | ok db =>
      dsimp only [bind, Except.bind, Except.mapError]
      cases (Rs.splitOnce (Rs.trim text) (Rs.pChar ':')).bind fun x =>
          ((Gen.iso19111.factory.AuthorityFactory.create db x.1).create_coordinate_operation x.2 Gen.iso19111.factory.AlternativeGridNames.Official).toOption with
      | some operation => dsimp only; cases Gen.bin.cct.coordinate_operation_proj operation db <;> rfl
      | none =>
        dsimp only
        cases Gen.iso19111.json.create_object_from_user_input (Rs.trim text) db with
        | error e => rfl
        | ok object =>
          cases object with
          | Operation operation => dsimp only; cases Gen.bin.cct.coordinate_operation_proj operation db <;> rfl
          | _ => rfl
  clear_value jp
  constructor
  · rintro path rfl
    have st : Rs.stripPrefix ("@" ++ path) (Rs.pChar '@') = some path := by
      rw [u3_line_strip_char, String.toList_append]
      show (if '@' = '@' then some (String.ofList path.toList) else none) = _
      rw [ite_eq_left rfl, String.ofList_toList]
    rw [st]
    dsimp only
    cases Gen.outside.read_to_string (α := α) path with
    | error e => rfl
    | ok text => exact tail text
  · intro h
    have st : Rs.stripPrefix definition (Rs.pChar '@') = none := by
      rw [u3_line_strip_char]
      cases q : definition.toList with
      | nil => rfl
      | cons c r =>
        rw [q] at h
        exact ite_eq_right (fun g => h (by rw [g]; rfl))
    rw [st]
    exact tail definition

/-- By definition: the usage is a fixed text of three lines. -/
theorem u3_cct_usage : Gen.bin.cct.usage (α := α) = "Usage: cct [-options]... [+operator_specs]... infile...\nAngular axes are degrees. One x y [z] [t] point per line.\n-o writes the coordinate lines to a file instead of stdout." := rfl

end ProjModel.U3CctLine
