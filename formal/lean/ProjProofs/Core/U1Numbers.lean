import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: numbers read and written -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Numbers

open Gen.bin.cs2cs LotC

variable {α : Type} [Num α]

/-- The number that bytes `0` to `9` write. -/
def u1_decimal (digits : List Int) : Int := digits.foldl (fun n d => 10 * n + (d - 48)) 0

/-- One digit more, kept between the ends of the 32-bit integers at each operation. -/
def u1_more (n d : Int) : Int := Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) ((Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (n * (10 : Int)))) + (d - (48 : Int))))

theorem u1_more_min (n d : Int) (hn : 0 ≤ n) (hd : 0 ≤ d - 48 ∧ d - 48 ≤ 9) : u1_more (min (2 ^ 31 - 1) n) d = min (2 ^ 31 - 1) (10 * n + (d - 48)) := by
  unfold u1_more Rs.imax Rs.imin; omega

theorem u1_more_all (l : List Int) (h : ∀ d ∈ l, 0 ≤ d - 48 ∧ d - 48 ≤ 9) : ∀ n : Int, 0 ≤ n →
    l.foldl u1_more (min (2 ^ 31 - 1) n) = min (2 ^ 31 - 1) (l.foldl (fun n d => 10 * n + (d - 48)) n) := by
  induction l with
  | nil => intro n _; rfl
  | cons d l ih =>
    intro n hn
    have hd := h d (by simp)
    rw [List.foldl_cons, List.foldl_cons, u1_more_min n d hn hd]
    exact ih (fun x hx => h x (by simp [hx])) _ (by omega)

theorem u1_drop_cases (b : Array Int) (i : ℕ) : (b.toList.drop i = [] ∧ ¬ ((i : Int) < Int.ofNat b.size)) ∨
    (∃ c r, b.toList.drop i = c :: r ∧ b.toList.drop (i + 1) = r ∧ (i : Int) < Int.ofNat b.size ∧ Rs.idx b i = c) := by
  by_cases h : i < b.size
  · right
    have h' : i < b.toList.length := by simpa using h
    refine ⟨b[i], b.toList.drop (i + 1), ?_, rfl, by simpa using h, by simp [Rs.idx, Array.getD, h]⟩
    rw [List.drop_eq_getElem_cons h']; simp
  · left
    exact ⟨List.drop_eq_nil_of_le (by simpa using h), by simp; omega⟩

theorem u1_digits_loop (b : Array Int) (F : ℕ → Int × Int × Bool → Id (ForInStep (Int × Int × Bool)))
    (hF : ∀ x s, F x s = if ¬ (s.1 < Int.ofNat b.size ∧ Rs.isDigit (Rs.idx b s.1) = true) then ForInStep.done (s.1, s.2.1, s.2.2) else ForInStep.yield (s.1 + 1, u1_more s.2.1 (Rs.idx b s.1), true)) :
    ∀ (fuel : List ℕ) (i : ℕ) (v : Int) (any : Bool), (b.toList.drop i).length < fuel.length →
      (forIn fuel ((i : Int), v, any) F : Id _) = ((i : Int) + ((b.toList.drop i).takeWhile Rs.isDigit).length, ((b.toList.drop i).takeWhile Rs.isDigit).foldl u1_more v, any || !((b.toList.drop i).takeWhile Rs.isDigit).isEmpty) := by
  intro fuel
  induction fuel with
  | nil => intro i v any h; simp at h
  | cons a fuel ih =>
    intro i v any h
    rw [List.forIn_cons, hF]
    dsimp only
    rcases u1_drop_cases b i with ⟨h1, h2⟩ | ⟨c, r, h1, h2, h3, h4⟩
    · rw [ite_eq_left (fun q => h2 q.1), h1]
      show ((i : Int), v, any) = _
      simp
    · rw [h1, h4]
      by_cases q : Rs.isDigit c = true
      · rw [ite_eq_right (not_not_intro ⟨h3, q⟩)]
        have := ih (i + 1) (u1_more v c) true (by rw [h2]; rw [h1] at h; simpa using h)
        rw [h2] at this
        refine this.trans ?_
        simp [List.takeWhile_cons, q]
        congr 1; ring
      · rw [ite_eq_left (fun w => q w.2)]
        show ((i : Int), v, any) = _
        simp [List.takeWhile_cons, q]

/-- A text without its sign. -/
def u1_unsigned (bytes : List Int) : List Int := if bytes.head? = some 43 ∨ bytes.head? = some 45 then bytes.drop 1 else bytes

/-- `atoi`: an optional sign, then the digits up to the first other byte: the number they write, kept under 2^31, with the sign. No digit gives 0, and what follows the digits is not read. For a text under a million bytes. -/
theorem u1_atoi (text : String) (h : (Rs.bytes text).size < 1000000) : atoi (α := α) text =
    min (2 ^ 31 - 1) (u1_decimal ((u1_unsigned (Rs.bytes text).toList).takeWhile Rs.isDigit)) * (if (Rs.bytes text).toList.head? = some 45 then -1 else 1) := by
  generalize hb : Rs.bytes text = b
  have dig : ∀ i : ℕ, ((b.toList.drop i).takeWhile Rs.isDigit).foldl u1_more 0 = min (2 ^ 31 - 1) (u1_decimal ((b.toList.drop i).takeWhile Rs.isDigit)) := by
    intro i
    refine u1_more_all _ (fun d hd => ?_) 0 le_rfl
    have := List.mem_takeWhile_imp hd
    simp only [Rs.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  have run : ∀ (i : ℕ) (s : Int) (F : ℕ → Int × Int × Bool → Id (ForInStep (Int × Int × Bool))),
      (∀ x s, F x s = if ¬ (s.1 < Int.ofNat b.size ∧ Rs.isDigit (Rs.idx b s.1) = true) then ForInStep.done (s.1, s.2.1, s.2.2) else ForInStep.yield (s.1 + 1, u1_more s.2.1 (Rs.idx b s.1), true)) →
      (Id.run do let r ← (forIn [0:Rs.loopFuel] ((i : Int), (0 : Int), false) F : Id _); if r.2.2 = true then pure (r.2.1 * s) else pure 0) =
        min (2 ^ 31 - 1) (u1_decimal ((b.toList.drop i).takeWhile Rs.isDigit)) * s := by
    intro i s F hF
    rw [Std.Legacy.Range.forIn_eq_forIn_range', u1_digits_loop b F hF _ i 0 false (by simp [Rs.loopFuel]; rw [hb] at h; omega)]
    dsimp only [bind, id_run]
    rw [dig]
    cases hd : (b.toList.drop i).takeWhile Rs.isDigit with
    | nil => simp [u1_decimal]
    | cons c r => rfl
  have h0 : Rs.getO b 0 = b.toList.head? := by unfold Rs.getO; rw [List.head?_eq_getElem?]; simp
  unfold atoi u1_unsigned
  dsimp only
  rw [hb, h0]
  by_cases h1 : b.toList.head? = some 43
  · rw [ite_eq_left h1, ite_eq_left (.inl h1), ite_eq_right (by rw [h1]; simp)]
    exact run 1 1 _ (fun _ _ => rfl)
  · rw [ite_eq_right h1]
    by_cases h2 : b.toList.head? = some 45
    · rw [ite_eq_left h2, ite_eq_left (.inr h2), ite_eq_left h2]
      exact run 1 (-1) _ (fun _ _ => rfl)
    · rw [ite_eq_right h2, ite_eq_right (by simp [h1, h2]), ite_eq_right h2]
      exact run 0 1 _ (fun _ _ => rfl)

/-- `PROJ_DEBUG`: `ON` is 2 and `OFF` is 1 in any case; a text that starts with a digit or a `-` is its number, or 3 when it is under -3; any other text is no level. -/
theorem u1_debug_level_of (value : String) : debug_level_of (α := α) value =
    (if Rs.lower value = "on" then some 2 else if Rs.lower value = "off" then some 1
      else if Rs.startsWith value (Rs.pChar '-') = true ∨ Rs.startsWith value (Rs.pFn fun c => Rs.isDigit (Rs.cp c)) = true then
        some (if -3 ≤ atoi (α := α) value then atoi (α := α) value else 3) else none) := by
  have h1 : (Rs.eqIgnoreCase value "ON" = true) ↔ Rs.lower value = "on" := by
    unfold Rs.eqIgnoreCase; rw [beq_iff_eq, show Rs.lower "ON" = "on" by decide +kernel]
  have h2 : (Rs.eqIgnoreCase value "OFF" = true) ↔ Rs.lower value = "off" := by
    unfold Rs.eqIgnoreCase; rw [beq_iff_eq, show Rs.lower "OFF" = "off" by decide +kernel]
  unfold debug_level_of
  simp only [h1, h2, ge_iff_le]

/-- Over the reals: the whole part of a number, towards zero, kept between the ends of the 32-bit integers. -/
theorem u1_float_to_i32 (x : ℝ) : float_to_i32 x = max (-2 ^ 31) (min (2 ^ 31 - 1) (if 0 ≤ x then ⌊x⌋ else ⌈x⌉)) := by
  have t : Num.trunc x = ((if 0 ≤ x then ⌊x⌋ else ⌈x⌉ : ℤ) : ℝ) := by
    show Real'.trunc x = _; unfold Real'.trunc; split_ifs <;> rfl
  unfold float_to_i32
  rw [ite_eq_right (by simp)]
  dsimp only
  rw [t]
  generalize (if 0 ≤ x then ⌊x⌋ else ⌈x⌉ : ℤ) = n
  have a : ((n : ℝ) ≥ (Num.ofInt (2 ^ 31 - 1 : ℤ) : ℝ)) ↔ (2 ^ 31 - 1 : ℤ) ≤ n := by rw [num_ofInt]; exact Int.cast_le
  have b : ((n : ℝ) ≤ (Num.ofInt (-(2 ^ 31) : ℤ) : ℝ)) ↔ n ≤ (-(2 ^ 31) : ℤ) := by rw [num_ofInt]; exact Int.cast_le
  by_cases h1 : (2 ^ 31 - 1 : ℤ) ≤ n
  · rw [ite_eq_left (a.2 h1)]; show (2 ^ 31 - 1 : ℤ) = _; omega
  · rw [ite_eq_right (fun q => h1 (a.1 q))]
    by_cases h2 : n ≤ (-(2 ^ 31) : ℤ)
    · rw [ite_eq_left (b.2 h2)]; show (-(2 ^ 31) : ℤ) = _; omega
    · rw [ite_eq_right (fun q => h2 (b.1 q)), ite_eq_left trivial]
      show Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) (n : ℝ) = _
      rw [satInt_int _ _ _ (by omega) (by omega)]; omega

/-- What is not finite is written as 0. -/
theorem u1_float_to_i32_infinite (x : α) (h : Num.isFinite x = false) : float_to_i32 x = 0 := by
  unfold float_to_i32
  rw [ite_eq_left (by simp [h])]; rfl

theorem u1_slice_all (s : String) : Rs.sliceStr s 0 (Rs.slen s) = s := by
  have n : Rs.slen s = (Rs.bytesOf s.toList : Int) := by
    unfold Rs.slen Rs.bytesOf
    have : ∀ l : List Char, (String.ofList l).utf8ByteSize = (l.map Char.utf8Size).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons c r ih =>
        rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
          rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
        rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton]
        simp
    have e := this s.toList
    rw [String.ofList_toList] at e
    exact_mod_cast e
  have t : ∀ l : List Char, Rs.takeBytes l (Rs.bytesOf l) = some l := by
    intro l
    induction l with
    | nil => rfl
    | cons c r ih =>
      have hc : 0 < c.utf8Size := c.utf8Size_pos
      have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
      obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
      rw [hb, hn, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
      · rfl
      · omega
  rw [n]
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by simp), Int.toNat_natCast, t]
  have z : Rs.takeBytes s.toList (0 : Int).toNat = some [] := by cases s.toList <;> rfl
  rw [z]
  simp

/-- The text of a number before it is widened: `nan` and `inf` as C writes them; the letters `e` and `E` ask for an exponent, the others for none; six decimals when the format says nothing; capitals for `E`, `F` and `G`; the sign `+` only when it is asked, and never on `nan`. -/
def u1_body (fmt : NumFmt) (value : α) : String :=
  let upper := 69 ≤ fmt.spec ∧ fmt.spec ≤ 71
  if Num.isNan value then if upper then "NAN" else "nan"
  else if Num.isInfinite value then (if Num.isSignNegative value then "-" else if fmt.plus then "+" else "") ++ (if upper then "INF" else "inf")
  else
    let digits := if fmt.spec = 101 ∨ fmt.spec = 69 then Num.expo (fmt.precision.getD 6).toNat value else Num.fixed (fmt.precision.getD 6).toNat value
    let digits := if upper then Rs.upper digits else digits
    if fmt.plus ∧ Rs.startsWith digits (Rs.pChar '-') = false then "+" ++ digits else digits

/-- A number written with a format is the text `u1_body`, widened by `pad_number`. The letters `g` and `G` are written as `f` and `F`. -/
theorem u1_format_number (fmt : NumFmt) (value : α) : format_number fmt value = pad_number (α := α) (u1_body fmt value) fmt := by
  unfold format_number u1_body
  dsimp only
  by_cases h1 : Num.isNan value = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases u : 69 ≤ fmt.spec ∧ fmt.spec ≤ 71 <;> simp [u]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : Num.isInfinite value = true
  · rw [ite_eq_left h2, ite_eq_left h2]
    have e1 : Rs.upper "-INF" = "-INF" := by decide +kernel
    have e2 : Rs.upper "+INF" = "+INF" := by decide +kernel
    have e3 : Rs.upper "INF" = "INF" := by decide +kernel
    have c1 : "-" ++ "INF" = "-INF" := by decide +kernel
    have c2 : "+" ++ "INF" = "+INF" := by decide +kernel
    have c4 : "-" ++ "inf" = "-inf" := by decide +kernel
    have c5 : "+" ++ "inf" = "+inf" := by decide +kernel
    by_cases u : 69 ≤ fmt.spec ∧ fmt.spec ≤ 71 <;> by_cases s : Num.isSignNegative value = true <;> by_cases p : fmt.plus = true <;> simp [u, s, p, e1, e2, e3, c1, c2, c4, c5]
  rw [ite_eq_right h2, ite_eq_right h2]
  have z : ∀ s : String, Rs.sliceStr s 0 0 ++ String.singleton '+' ++ Rs.sliceStr s 0 (Rs.slen s) = "+" ++ s := by
    intro s
    rw [u1_slice_all]
    have : Rs.sliceStr s 0 0 = "" := by unfold Rs.sliceStr Rs.getStr; cases s.toList <;> rfl
    rw [this]; rfl
  have fin : ∀ digits : String, (if decide (69 ≤ fmt.spec ∧ fmt.spec ≤ 71) = true then
      (if fmt.plus = true ∧ ¬ Rs.startsWith (Rs.upper digits) (Rs.pChar '-') = true then pad_number (α := α) (Rs.sliceStr (Rs.upper digits) 0 0 ++ String.singleton '+' ++ Rs.sliceStr (Rs.upper digits) 0 (Rs.slen (Rs.upper digits))) fmt else pad_number (α := α) (Rs.upper digits) fmt)
      else if fmt.plus = true ∧ ¬ Rs.startsWith digits (Rs.pChar '-') = true then pad_number (α := α) (Rs.sliceStr digits 0 0 ++ String.singleton '+' ++ Rs.sliceStr digits 0 (Rs.slen digits)) fmt else pad_number (α := α) digits fmt) =
      pad_number (α := α) (if fmt.plus = true ∧ Rs.startsWith (if 69 ≤ fmt.spec ∧ fmt.spec ≤ 71 then Rs.upper digits else digits) (Rs.pChar '-') = false then "+" ++ (if 69 ≤ fmt.spec ∧ fmt.spec ≤ 71 then Rs.upper digits else digits) else (if 69 ≤ fmt.spec ∧ fmt.spec ≤ 71 then Rs.upper digits else digits)) fmt := by
    intro digits
    by_cases u : 69 ≤ fmt.spec ∧ fmt.spec ≤ 71
    · simp only [u, and_self, decide_true, ite_true, z]
      cases Rs.startsWith (Rs.upper digits) (Rs.pChar '-') <;> cases fmt.plus <;> rfl
    · simp only [u, decide_false, ite_false, z, Bool.false_eq_true]
      cases Rs.startsWith digits (Rs.pChar '-') <;> cases fmt.plus <;> rfl
  by_cases a : fmt.spec = 101
  · rw [ite_eq_left (Or.inl a : fmt.spec = 101 ∨ fmt.spec = 69), ← fin]; simp only [a]; rfl
  by_cases b : fmt.spec = 69
  · rw [ite_eq_left (Or.inr b : fmt.spec = 101 ∨ fmt.spec = 69), ← fin]; simp only [b]; rfl
  rw [ite_eq_right (not_or.2 ⟨a, b⟩), ← fin]
  repeat' split
  all_goals first | exact absurd ‹fmt.spec = 101› a | exact absurd ‹fmt.spec = 69› b | rfl

end ProjModel.U1Numbers
