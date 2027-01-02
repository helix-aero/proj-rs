import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s02

/-! # `defmodel`: a date as a number of years keeps the order of time -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace ProjModel.X4Date

open Gen.projections.models.defmodel LotC

theorem x4_size {c : Char} (h : c.toNat < 128) : c.utf8Size = 1 := by
  have hv : c.val.toNat = c.toNat := rfl
  unfold Char.utf8Size
  rw [ite_eq_left]
  rw [UInt32.le_iff_toNat_le, hv]; simp; omega

theorem x4_bytes (l : List Char) (h : ∀ c ∈ l, c.toNat < 128) : Rs.bytes (String.ofList l) = (l.map fun c => (c.toNat : Int)).toArray := by
  have e : (l.utf8Encode).data.toList.map (fun b => (b.toNat : Int)) = l.map fun c => (c.toNat : Int) := by
    induction l with
    | nil => rfl
    | cons c r ih =>
      have hc := h c (by simp)
      rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton (x4_size hc)]
      have hv : c.val.toUInt8.toNat = c.toNat := by
        have : c.val.toNat = c.toNat := rfl
        rw [UInt32.toNat_toUInt8, this]; omega
      simp [ih fun d hd => h d (by simp [hd])]
      exact_mod_cast hv
  apply Array.toList_inj.mp
  rw [← e]
  unfold Rs.bytes
  rw [Array.toList_map]
  rfl

theorem x4_back (l : List Char) (h : ∀ c ∈ l, c.toNat < 128) : Rs.fromUtf8 (l.map fun c => (c.toNat : Int)).toArray = .ok (String.ofList l) := by
  rw [← x4_bytes l h]
  generalize String.ofList l = s
  have h : Rs.utf8 (Rs.bytes s) = s.toByteArray := by
    apply ByteArray.ext
    unfold Rs.utf8 Rs.bytes
    apply Array.toList_inj.mp
    simp [Function.comp_def]
  unfold Rs.fromUtf8 String.fromUTF8?
  rw [h, dif_pos s.isValidUTF8]
  rfl

/-- The digit `n`. -/
def x4_digit (n : ℕ) : Char := Char.ofNat (48 + n % 10)

theorem x4_digit_nat (n : ℕ) : (x4_digit n).toNat = 48 + n % 10 := by
  unfold x4_digit
  have : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  generalize n % 10 = k at *
  interval_cases k <;> rfl

/-- `n` on two digits. -/
def x4_two (n : ℕ) : List Char := [x4_digit (n / 10), x4_digit n]

/-- `n` on four digits. -/
def x4_four (n : ℕ) : List Char := [x4_digit (n / 1000), x4_digit (n / 100), x4_digit (n / 10), x4_digit n]

theorem x4_digit_ascii (n : ℕ) : (x4_digit n).toNat < 128 := by rw [x4_digit_nat]; omega

theorem x4_digit_is (n : ℕ) : Rs.isDigit (Rs.cp (x4_digit n)) = true := by
  unfold Rs.isDigit Rs.cp
  rw [x4_digit_nat]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem x4_digit_sign (n : ℕ) (t : List Char) : (x4_digit n :: t).head? ≠ some '+' ∧ (x4_digit n :: t).head? ≠ some '-' := by
  constructor <;>
  · intro h
    simp only [List.head?_cons, Option.some.injEq] at h
    have := congrArg Char.toNat h
    rw [x4_digit_nat] at this
    have p : ('+' : Char).toNat = 43 := rfl
    have q : ('-' : Char).toNat = 45 := rfl
    omega

theorem x4_parse (n : ℕ) (t : List Char) (v : ℕ) (hv : Rs.digits (x4_digit n :: t) = some v) (b : v < 2147483648) : Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (String.ofList (x4_digit n :: t)) = .ok (v : ℤ) := by
  obtain ⟨s1, s2⟩ := x4_digit_sign n t
  have big : -(2 ^ 31 : ℤ) ≤ (v : ℤ) ∧ (v : ℤ) ≤ 2 ^ 31 - 1 := by constructor <;> norm_num <;> omega
  unfold Rs.parseInt
  rw [String.toList_ofList]
  split
  · rename_i r q; rw [q] at s1; simp at s1
  · rename_i r q; rw [q] at s2; simp at s2
  · rw [hv]
    simp only [Option.map_some, Int.ofNat_eq_natCast]
    rw [if_pos big]

theorem x4_two_digits (n : ℕ) (h : n < 100) : Rs.digits (x4_two n) = some n := by
  unfold Rs.digits x4_two
  simp only [List.isEmpty_cons, List.all_cons, List.all_nil, x4_digit_is, Bool.and_self, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false, List.foldl_cons, List.foldl_nil, x4_digit_nat]
  congr 1; omega

theorem x4_four_digits (n : ℕ) (h : n < 10000) : Rs.digits (x4_four n) = some n := by
  unfold Rs.digits x4_four
  simp only [List.isEmpty_cons, List.all_cons, List.all_nil, x4_digit_is, Bool.and_self, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false, List.foldl_cons, List.foldl_nil, x4_digit_nat]
  congr 1; omega

/-- A date and a time of day, UTC. -/
structure X4Instant where
  year : ℕ
  month : ℕ
  day : ℕ
  hour : ℕ
  minute : ℕ
  second : ℕ

/-- The leap years of the Gregorian calendar. -/
def X4Leap (y : ℕ) : Prop := (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0

local instance (y : ℕ) : Decidable (X4Leap y) := by unfold X4Leap; infer_instance

/-- The days of the month `m` of the year `y`. -/
def x4_len (y m : ℕ) : ℕ := if m = 2 then (if X4Leap y then 29 else 28) else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The seconds before the year `y`, from the start of a year 0 on. -/
def x4_start (y : ℕ) : ℕ := 86400 * ∑ k ∈ Finset.range y, ∑ m ∈ Finset.Ico 1 13, x4_len k m

/-- The seconds before a date, counted from the same start: whole years, whole months, whole days, then the time of day. -/
def x4_time (i : X4Instant) : ℕ := x4_start i.year + (86400 * (∑ m ∈ Finset.Ico 1 i.month, x4_len i.year m + (i.day - 1)) + 3600 * i.hour + 60 * i.minute + i.second)

/-- The dates of the calendar that the text can write, from 1582 on. -/
structure X4Valid (i : X4Instant) : Prop where
  y : 1582 ≤ i.year ∧ i.year ≤ 9999
  m : 1 ≤ i.month ∧ i.month ≤ 12
  d : 1 ≤ i.day ∧ i.day ≤ x4_len i.year i.month
  h : i.hour < 24
  n : i.minute < 60
  s : i.second < 60

/-- `YYYY-MM-DDThh:mm:ssZ`. -/
def x4_chars (i : X4Instant) : List Char := x4_four i.year ++ '-' :: x4_two i.month ++ '-' :: x4_two i.day ++ 'T' :: x4_two i.hour ++ ':' :: x4_two i.minute ++ ':' :: x4_two i.second ++ ['Z']

theorem x4_year (y : ℕ) : ∑ m ∈ Finset.Ico 1 13, x4_len y m = if X4Leap y then 366 else 365 := by
  by_cases h : X4Leap y <;> simp [Finset.sum_Ico_succ_top, x4_len, h]

theorem x4_len_le (y m : ℕ) : x4_len y m ≤ 31 := by unfold x4_len; split_ifs <;> omega

theorem x4_inside (y m d : ℕ) (m0 : 1 ≤ m) (m1 : m ≤ 12) (d0 : 1 ≤ d) (d1 : d ≤ x4_len y m) : ∑ k ∈ Finset.Ico 1 m, x4_len y k + (d - 1) + 1 ≤ ∑ k ∈ Finset.Ico 1 13, x4_len y k := by
  have a : ∑ k ∈ Finset.Ico 1 (m + 1), x4_len y k ≤ ∑ k ∈ Finset.Ico 1 13, x4_len y k := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (le_refl _) (by omega))
  rw [Finset.sum_Ico_succ_top m0] at a
  omega

theorem x4_table (y m : ℕ) (m0 : 1 ≤ m) (m1 : m ≤ 12) (t : Array ℤ) (ht : t = if X4Leap y then #[31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31] else #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]) :
    Rs.idx t ((m : ℤ) - 1) = x4_len y m ∧ Rs.sumI (Rs.slice t 0 ((m : ℤ) - 1)) = ∑ k ∈ Finset.Ico 1 m, (x4_len y k : ℤ) := by
  subst ht
  by_cases h : X4Leap y <;> simp only [h, if_true, if_false] <;> interval_cases m <;> simp [Finset.sum_Ico_succ_top, x4_len, h, Rs.idx, Rs.sumI, Rs.slice]

/-- The number of a date is its year plus the part of this year that is gone, both counted in seconds of the calendar. -/
theorem x4_value (i : X4Instant) (v : X4Valid i) :
    iso8601_to_decimal_year (α := ℝ) (String.ofList (x4_chars i)) = some ((i.year : ℝ) + ((x4_time i : ℝ) - x4_start i.year) / ((x4_start (i.year + 1) : ℝ) - x4_start i.year)) := by
  have ascii : ∀ c ∈ x4_chars i, c.toNat < 128 := by
    intro c hc
    simp only [x4_chars, x4_four, x4_two, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> first | exact x4_digit_ascii _ | decide
  have F : ∀ (lo hi : ℕ) (n : ℕ) (r : List Char) (w : ℕ), ((x4_chars i).drop lo).take (hi - lo) = x4_digit n :: r → Rs.digits (x4_digit n :: r) = some w → w < 10000 →
      ((Rs.fromUtf8 (Rs.slice (Rs.bytes (String.ofList (x4_chars i))) lo hi)).toOption.bind fun t => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) t).toOption) = some (w : ℤ) := by
    intro lo hi n r w e hw b
    have sl : Rs.slice (Rs.bytes (String.ofList (x4_chars i))) lo hi = ((x4_digit n :: r).map fun c => (c.toNat : Int)).toArray := by
      rw [x4_bytes _ ascii, ← e]
      unfold Rs.slice
      apply Array.ext'
      simp only [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop, Int.toNat_natCast]
    rw [sl, x4_back _ (fun c hc => ascii c (by rw [← e] at hc; exact List.mem_of_mem_drop (List.mem_of_mem_take hc)))]
    show (Rs.parseInt _ _ _).toOption = _
    rw [x4_parse n r w hw (by omega)]
    rfl
  have vy := v.y; have vm := v.m; have vd := v.d; have vh := v.h; have vn := v.n; have vs := v.s
  have d31 := x4_len_le i.year i.month
  have f1 := F 0 4 _ _ i.year rfl (x4_four_digits i.year (by omega)) (by omega)
  have f2 := F 5 7 _ _ i.month rfl (x4_two_digits i.month (by omega)) (by omega)
  have f3 := F 8 10 _ _ i.day rfl (x4_two_digits i.day (by omega)) (by omega)
  have f4 := F 11 13 _ _ i.hour rfl (x4_two_digits i.hour (by omega)) (by omega)
  have f5 := F 14 16 _ _ i.minute rfl (x4_two_digits i.minute (by omega)) (by omega)
  have f6 := F 17 19 _ _ i.second rfl (x4_two_digits i.second (by omega)) (by omega)
  have shape : ¬ (((((((Int.ofNat (Rs.bytes (String.ofList (x4_chars i))).size ≠ 20 ∨ Rs.idx (Rs.bytes (String.ofList (x4_chars i))) 4 ≠ 45) ∨ Rs.idx (Rs.bytes (String.ofList (x4_chars i))) 7 ≠ 45) ∨
      Rs.idx (Rs.bytes (String.ofList (x4_chars i))) 10 ≠ 84) ∨ Rs.idx (Rs.bytes (String.ofList (x4_chars i))) 13 ≠ 58) ∨ Rs.idx (Rs.bytes (String.ofList (x4_chars i))) 16 ≠ 58) ∨
      Rs.idx (Rs.bytes (String.ofList (x4_chars i))) 19 ≠ 90)) := by
    rw [x4_bytes _ ascii]
    push Not
    exact ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  unfold iso8601_to_decimal_year
  dsimp only
  rw [if_neg shape]
  simp only [Nat.cast_ofNat, Nat.cast_zero] at f1 f2 f3 f4 f5 f6
  simp only [Option.bind_eq_bind, f1, f2, f3, f4, f5, f6, Option.bind_some]
  have L : ((decide ((i.year : ℤ).tmod 4 = 0) && decide ((i.year : ℤ).tmod 100 ≠ 0)) || decide ((i.year : ℤ).tmod 400 = 0)) = decide (X4Leap i.year) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, X4Leap]
    have a : ∀ k : ℕ, ((i.year : ℤ).tmod k = 0) ↔ i.year % k = 0 := by
      intro k; rw [Int.tmod_eq_emod_of_nonneg (by omega)]; exact_mod_cast Iff.rfl
    have a4 := a 4; have a100 := a 100; have a400 := a 400
    push_cast at a4 a100 a400
    rw [a4, a400, Ne, a100]
  have R : ¬ ((((((i.year : ℤ) < 1582 ∨ ¬(decide (1 ≤ (i.month : ℤ)) && decide ((i.month : ℤ) ≤ 12)) = true) ∨ ¬(decide (1 ≤ (i.day : ℤ)) && decide ((i.day : ℤ) ≤ 31)) = true) ∨
      ¬(decide (0 ≤ (i.hour : ℤ)) && decide ((i.hour : ℤ) < 24)) = true) ∨ ¬(decide (0 ≤ (i.minute : ℤ)) && decide ((i.minute : ℤ) < 60)) = true) ∨
      ¬(decide (0 ≤ (i.second : ℤ)) && decide ((i.second : ℤ) < 61)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [if_neg R, if_pos (show 0 ≤ (i.month : ℤ) - 1 ∧ (i.month : ℤ) - 1 ≤ 2 ^ 64 - 1 by omega)]
  simp only [Except.toOption, Option.bind_some, L, decide_eq_true_eq]
  obtain ⟨t1, t2⟩ := x4_table i.year i.month vm.1 vm.2 _ rfl
  rw [t1, if_neg (by omega), t2]
  refine congrArg some (congrArg (fun r : ℝ => (i.year : ℝ) + r) ?_)
  have e1 : x4_start (i.year + 1) = x4_start i.year + 86400 * (if X4Leap i.year then 366 else 365) := by
    unfold x4_start; rw [Finset.sum_range_succ, x4_year]; ring
  rw [e1]
  unfold x4_time
  have dd : ((i.day - 1 : ℕ) : ℝ) = i.day - 1 := by rw [Nat.cast_sub vd.1, Nat.cast_one]
  simp only [num_ofInt]
  push_cast
  rw [dd]
  congr 1
  · norm_num; ring
  · split_ifs <;> norm_num

/-- The order of time is kept: of two dates of the calendar the later one has the greater number, across months, years and leap years alike. So a factor of time
never sees two dates in the wrong order, and two dates have one number only when they are the same instant. -/
theorem x4_order (i j : X4Instant) (vi : X4Valid i) (vj : X4Valid j) :
    ∃ a b : ℝ, iso8601_to_decimal_year (String.ofList (x4_chars i)) = some a ∧ iso8601_to_decimal_year (String.ofList (x4_chars j)) = some b ∧ (a < b ↔ x4_time i < x4_time j) ∧ (a = b ↔ x4_time i = x4_time j) := by
  refine ⟨_, _, x4_value i vi, x4_value j vj, ?_⟩
  have step : ∀ y, x4_start (y + 1) = x4_start y + 86400 * (if X4Leap y then 366 else 365) := by
    intro y; unfold x4_start; rw [Finset.sum_range_succ, x4_year]; ring
  have mono : Monotone x4_start := monotone_nat_of_le_succ fun y => by rw [step]; omega
  have inside : ∀ i, X4Valid i → x4_start i.year ≤ x4_time i ∧ x4_time i < x4_start (i.year + 1) := by
    intro i v
    have a := x4_inside i.year i.month i.day v.m.1 v.m.2 v.d.1 v.d.2
    have vh := v.h; have vn := v.n; have vs := v.s
    rw [x4_year] at a
    unfold x4_time
    rw [step]
    constructor <;> omega
  have part : ∀ i, X4Valid i → (0 : ℝ) ≤ ((x4_time i : ℝ) - x4_start i.year) / ((x4_start (i.year + 1) : ℝ) - x4_start i.year) ∧ ((x4_time i : ℝ) - x4_start i.year) / ((x4_start (i.year + 1) : ℝ) - x4_start i.year) < 1 := by
    intro i v
    obtain ⟨h1, h2⟩ := inside i v
    have h1 : (x4_start i.year : ℝ) ≤ x4_time i := by exact_mod_cast h1
    have h2 : (x4_time i : ℝ) < x4_start (i.year + 1) := by exact_mod_cast h2
    exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have lt : ∀ i j, X4Valid i → X4Valid j → x4_time i < x4_time j → (i.year : ℝ) + ((x4_time i : ℝ) - x4_start i.year) / ((x4_start (i.year + 1) : ℝ) - x4_start i.year) <
      (j.year : ℝ) + ((x4_time j : ℝ) - x4_start j.year) / ((x4_start (j.year + 1) : ℝ) - x4_start j.year) := by
    intro i j vi vj h
    have ii := inside i vi
    have ij := inside j vj
    have pi := part i vi
    have pj := part j vj
    rcases lt_trichotomy i.year j.year with c | c | c
    · have c : (i.year : ℝ) + 1 ≤ j.year := by exact_mod_cast c
      linarith [pi.2, pj.1]
    · rw [← c]
      have l : (x4_start i.year : ℝ) < x4_start (i.year + 1) := by exact_mod_cast lt_of_le_of_lt ii.1 ii.2
      have h : (x4_time i : ℝ) < x4_time j := by exact_mod_cast h
      have := div_lt_div_of_pos_right (show (x4_time i : ℝ) - x4_start i.year < x4_time j - x4_start i.year by linarith) (show (0 : ℝ) < x4_start (i.year + 1) - x4_start i.year by linarith)
      linarith
    · have := mono (show j.year + 1 ≤ i.year from c)
      omega
  have eq : ∀ i j, X4Valid i → X4Valid j → x4_time i = x4_time j → i.year = j.year := by
    intro i j vi vj h
    have ii := inside i vi
    have ij := inside j vj
    by_contra c
    rcases Nat.lt_or_gt_of_ne c with c | c
    · have := mono (show i.year + 1 ≤ j.year from c); omega
    · have := mono (show j.year + 1 ≤ i.year from c); omega
  rcases lt_trichotomy (x4_time i) (x4_time j) with c | c | c
  · have := lt i j vi vj c
    exact ⟨⟨fun _ => c, fun _ => this⟩, ⟨fun h => absurd h this.ne, fun h => absurd h c.ne⟩⟩
  · have e := eq i j vi vj c
    rw [c, e]
    exact ⟨by simp, by simp⟩
  · have := lt j i vj vi c
    exact ⟨⟨fun h => absurd h (not_lt.mpr this.le), fun h => absurd h (not_lt.mpr c.le)⟩, ⟨fun h => absurd h this.ne', fun h => absurd h c.ne'⟩⟩

end ProjModel.X4Date
