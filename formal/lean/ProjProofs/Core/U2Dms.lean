import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: an angle written in degrees, minutes and seconds -/

namespace ProjModel.U2Dms

open ProjModel Gen.bin.cs2cs

private theorem u2_trunc_nat (n : ℕ) : Real'.trunc (n : ℝ) = n := by
  unfold Real'.trunc
  rw [ite_eq_left (by positivity), Int.floor_natCast]; rfl

private theorem u2_rem_nat (n k : ℕ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < k) :
    (Num.rem ((k * n : ℕ) + r) (k : ℝ) : ℝ) = r := by
  change ((k * n : ℕ) + r : ℝ) - k * Real'.trunc (((k * n : ℕ) + r) / k) = r
  have hk : (0 : ℝ) < k := lt_of_le_of_lt h0 h1
  have hf : ⌊((k * n : ℕ) + r : ℝ) / k⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ hk]; linarith
    · rw [div_lt_iff₀ hk]; linarith
  unfold Real'.trunc
  rw [ite_eq_left (by positivity), hf]
  push_cast; ring

private theorem u2_i32 (n : ℕ) (h : n ≤ 2147483647) : float_to_i32 (α := ℝ) (n : ℝ) = n := by
  have hr : (n : ℝ) ≤ 2147483647 := by exact_mod_cast h
  have e : (Num.trunc (n : ℝ) : ℝ) = n := u2_trunc_nat n
  have i : (Num.toInt (n : ℝ) : Int) = n := by
    change (if (0 : ℝ) ≤ (n : ℝ) then ⌊(n : ℝ)⌋ else ⌈(n : ℝ)⌉) = (n : ℤ)
    rw [ite_eq_left (by positivity), Int.floor_natCast]
  unfold float_to_i32
  simp only [Id.run, num_isFinite, not_true_eq_false, ite_false, e, num_ofInt, ite_true]
  split_ifs with h1 h2
  · have : (2147483647 : ℝ) ≤ n := by push_cast at h1; linarith
    have : 2147483647 ≤ n := by exact_mod_cast this
    change (2 ^ 31 - 1 : Int) = n
    omega
  · exfalso
    push_cast at h2
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  · change Rs.satInt _ _ (n : ℝ) = _
    unfold Rs.satInt
    simp only [i]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The angle as a whole number of the last digit written: `10 ^ f` a second, the half rounded up. -/
noncomputable def u2_ticks (degrees : ℝ) (f : ℕ) : ℕ := ⌊|degrees| * 3600 * 10 ^ f + 1 / 2⌋₊

/-- The degrees, the minutes and what is left of a number of ticks, `10 ^ f` a second. -/
def u2_parts (ticks f : ℕ) : ℕ × ℕ × ℕ := (ticks / (3600 * 10 ^ f), ticks / (60 * 10 ^ f) % 60, ticks % (60 * 10 ^ f))

/-- Nothing is lost between the ticks and the three numbers that are written, and each is in its range. -/
theorem u2_parts_sum (ticks f : ℕ) :
    ((u2_parts ticks f).1 * 60 + (u2_parts ticks f).2.1) * (60 * 10 ^ f) + (u2_parts ticks f).2.2 = ticks ∧
      (u2_parts ticks f).2.1 < 60 ∧ (u2_parts ticks f).2.2 < 60 * 10 ^ f := by
  unfold u2_parts
  have hp : 0 < 10 ^ f := by positivity
  refine ⟨?_, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by positivity)⟩
  simp only
  have e : ticks / (3600 * 10 ^ f) = ticks / (60 * 10 ^ f) / 60 := by
    rw [Nat.div_div_eq_div_mul]; congr 1; ring
  rw [e]
  have h1 := Nat.div_add_mod (ticks / (60 * 10 ^ f)) 60
  have h2 := Nat.div_add_mod ticks (60 * 10 ^ f)
  have h3 : ticks / (60 * 10 ^ f) / 60 * 60 + ticks / (60 * 10 ^ f) % 60 = ticks / (60 * 10 ^ f) := by omega
  rw [h3, Nat.mul_comm]; exact h2

/-- The angle the ticks stand for is within half a tick of the one that was given. -/
theorem u2_ticks_near (degrees : ℝ) (f : ℕ) :
    abs ((u2_ticks degrees f : ℝ) / (3600 * 10 ^ f) - abs degrees) ≤ 1 / (7200 * 10 ^ f) := by
  have hp : (0 : ℝ) < 10 ^ f := by positivity
  have h0 : 0 ≤ |degrees| * 3600 * 10 ^ f + 1 / 2 := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (|degrees| * 3600 * 10 ^ f + 1 / 2)
  unfold u2_ticks
  generalize (⌊|degrees| * 3600 * 10 ^ f + 1 / 2⌋₊ : ℝ) = t at *
  have e : t / (3600 * 10 ^ f) - |degrees| = (t - |degrees| * 3600 * 10 ^ f) / (3600 * 10 ^ f) := by field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 3600 * 10 ^ f by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : abs (t - abs degrees * 3600 * 10 ^ f) ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  nlinarith

theorem u2_rtodms (degrees : ℝ) (pos neg : Char) (fract : Int) (form : SecondForm)
    (hd : (u2_parts (u2_ticks degrees (max 0 (min fract 8)).toNat) (max 0 (min fract 8)).toNat).1 ≤ 2147483647) :
    let f := (max 0 (min fract 8)).toNat
    let p := u2_parts (u2_ticks degrees f) f
    let seconds : ℝ := (p.2.2 : ℝ) / 10 ^ f
    let sign := if degrees < 0 then (if pos = '\x00' then '\x00' else neg) else pos
    rtodms (α := ℝ) degrees pos neg fract form =
      (if degrees < 0 ∧ pos = '\x00' then "-" else "") ++ (toString (p.1 : Int) ++ "d" ++
        (if form = .Fixed then
          Rs.padLeft 2 '0' (toString (p.2.1 : Int)) ++ "'" ++
            zero_pad (α := ℝ) (Num.fixed f seconds) (f + 2 + if 0 < f then 1 else 0) ++ "\""
        else if p.2.2 ≠ 0 then toString (p.2.1 : Int) ++ "'" ++ strip_fraction_zeros (α := ℝ) (Num.fixed f seconds) ++ "\""
        else if p.2.1 ≠ 0 then toString (p.2.1 : Int) ++ "'" else "") ++
        (if sign = '\x00' then "" else String.singleton sign)) := by
  intro f p seconds sign
  have hf8 : f ≤ 8 := by simp only [f]; omega
  have efr : Rs.imax 0 (Rs.imin fract 8) = (f : Int) := by simp only [f, Rs.imax, Rs.imin]; omega
  have hp : (0 : ℝ) < 10 ^ f := by positivity
  have hpow : (Num.powi (10.0 : ℝ) (f : Int) : ℝ) = 10 ^ f := by
    change (10.0 : ℝ) ^ (f : Int) = _
    rw [zpow_natCast]; norm_num
  have hrad : Rs.toRadians degrees < (0.0 : ℝ) ↔ degrees < 0 := by
    unfold Rs.toRadians
    simp only [num_pi]
    have e0 : (0.0 : ℝ) = 0 := by norm_num
    have : (0 : ℝ) < Real.pi / 180.0 := by have := Real.pi_pos; positivity
    rw [e0]
    constructor
    · intro h; by_contra hn; exact absurd (mul_nonneg (not_lt.mp hn) this.le) (not_le.mpr h)
    · intro h; exact mul_neg_of_neg_of_pos h this
  have habs : (if degrees < 0 then -Rs.toRadians degrees else Rs.toRadians degrees) = |degrees| * (Real.pi / 180) := by
    unfold Rs.toRadians
    simp only [num_pi]
    have e0 : (180.0 : ℝ) = 180 := by norm_num
    rw [e0]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]
  have hticks : (Num.floor (|degrees| * (Real.pi / 180) * ((((180.0 : ℝ) * 3600.0) * 10 ^ f) / Num.pi) + 0.5) : ℝ) = (u2_ticks degrees f : ℝ) := by
    have e : |degrees| * (Real.pi / 180) * ((((180.0 : ℝ) * 3600.0) * 10 ^ f) / Num.pi) + 0.5 = |degrees| * 3600 * 10 ^ f + 1 / 2 := by
      simp only [num_pi]
      have := Real.pi_ne_zero
      field_simp; norm_num; ring
    rw [e, num_floor, u2_ticks, ← Int.natCast_floor_eq_floor (by positivity)]; rfl
  have hdeg : (u2_parts (u2_ticks degrees f) f).1 ≤ 2147483647 := hd
  have hmin : (u2_parts (u2_ticks degrees f) f).2.1 < 60 := (u2_parts_sum _ f).2.1
  simp only [p, seconds]
  generalize u2_ticks degrees f = T at hticks hdeg hmin ⊢
  have fdiv : ∀ m k : ℕ, 0 < k → (Num.floor ((m : ℝ) / (k : ℝ)) : ℝ) = ((m / k : ℕ) : ℝ) := by
    intro m k hk
    have : ⌊(m : ℝ) / (k : ℝ)⌋ = ((m / k : ℕ) : ℤ) := by
      have := Nat.floor_div_eq_div (K := ℝ) m k
      rw [← this, Int.natCast_floor_eq_floor (by positivity)]
    rw [num_floor, this]; rfl
  set M := T / (60 * 10 ^ f) with hM
  have h60 : (60.0 : ℝ) = ((60 : ℕ) : ℝ) := by norm_num
  have hsec : (Num.rem ((T : ℝ) / 10 ^ f) (60.0 : ℝ) : ℝ) = ((T % (60 * 10 ^ f) : ℕ) : ℝ) / 10 ^ f := by
    have hdm := Nat.div_add_mod T (60 * 10 ^ f)
    have hlt : T % (60 * 10 ^ f) < 60 * 10 ^ f := Nat.mod_lt _ (by positivity)
    have e : (T : ℝ) / 10 ^ f = ((60 * M : ℕ) : ℝ) + ((T % (60 * 10 ^ f) : ℕ) : ℝ) / 10 ^ f := by
      conv_lhs => rw [← hdm, ← hM]
      push_cast
      field_simp
    rw [e, h60]
    refine u2_rem_nat M 60 _ (by positivity) ?_
    rw [div_lt_iff₀ hp]
    exact_mod_cast hlt
  have hfl1 : (Num.floor ((T : ℝ) / (10 ^ f * 60.0)) : ℝ) = (M : ℝ) := by
    have e : (10 ^ f * 60.0 : ℝ) = ((60 * 10 ^ f : ℕ) : ℝ) := by push_cast; norm_num; ring
    rw [e, fdiv _ _ (by positivity)]
  have hfl2 : (Num.floor ((M : ℝ) / 60.0) : ℝ) = ((M / 60 : ℕ) : ℝ) := by
    rw [h60, fdiv _ _ (by norm_num)]
  have hminute : (Num.rem (M : ℝ) (60.0 : ℝ) : ℝ) = ((M % 60 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod M 60
    have e : (M : ℝ) = ((60 * (M / 60) : ℕ) : ℝ) + ((M % 60 : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    conv_lhs => rw [e, h60]
    exact u2_rem_nat _ 60 _ (by positivity) (by exact_mod_cast Nat.mod_lt M (by norm_num : 0 < 60))
  have hdegree : M / 60 = T / (3600 * 10 ^ f) := by
    rw [hM, Nat.div_div_eq_div_mul]; congr 1; ring
  have parts : u2_parts T f = (T / (3600 * 10 ^ f), M % 60, T % (60 * 10 ^ f)) := rfl
  rw [parts] at hdeg hmin ⊢
  simp only at hdeg hmin ⊢
  have hzero : Num.eq (((T % (60 * 10 ^ f) : ℕ) : ℝ) / 10 ^ f) (0.0 : ℝ) ↔ T % (60 * 10 ^ f) = 0 := by
    rw [num_eq]
    have e0 : (0.0 : ℝ) = 0 := by norm_num
    rw [e0, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact_mod_cast h
      · exact absurd h hp.ne'
    · intro h; left; exact_mod_cast h
  have hfu : ((if 0 ≤ (f : Int) ∧ (f : Int) ≤ (2 ^ 64 - 1) then Except.ok (f : Int) else Except.error () : Except Unit Int).toOption.getD 0) = f := by
    rw [ite_eq_left (by constructor <;> omega)]; rfl
  unfold rtodms
  simp only [Id.run, efr, hpow, hfu, gt_iff_lt, Nat.cast_pos]
  have hx : (degrees < 0 → (Num.floor (-Rs.toRadians degrees * ((((180.0 : ℝ) * 3600.0) * 10 ^ f) / Num.pi) + 0.5) : ℝ) = (T : ℝ)) ∧
      (¬ degrees < 0 → (Num.floor (Rs.toRadians degrees * ((((180.0 : ℝ) * 3600.0) * 10 ^ f) / Num.pi) + 0.5) : ℝ) = (T : ℝ)) := by
    constructor <;> intro h
    · rw [ite_eq_left h] at habs; rw [habs, hticks]
    · rw [ite_eq_right h] at habs; rw [habs, hticks]
  have i1 : float_to_i32 (α := ℝ) ((M / 60 : ℕ) : ℝ) = ((M / 60 : ℕ) : Int) := u2_i32 _ (by rw [hdegree]; exact hdeg)
  have i2 : float_to_i32 (α := ℝ) ((M % 60 : ℕ) : ℝ) = ((M % 60 : ℕ) : Int) := u2_i32 _ (by omega)
  have hpush : "".push '-' = "-" := rfl
  have hmn : ((M % 60 : ℕ) : Int) ≠ 0 ↔ M % 60 ≠ 0 := by omega
  have hsd : degrees < 0 ∧ pos = '\x00' → sign = '\x00' := by rintro ⟨a, b⟩; simp only [sign, a, b, ite_true]
  have hsn : degrees < 0 ∧ ¬ pos = '\x00' → sign = neg := by rintro ⟨a, b⟩; simp only [sign, a, b, ite_true, ite_false]
  have hsp : ¬ degrees < 0 → sign = pos := by intro a; simp only [sign, a, ite_false]
  rw [← hdegree]
  simp only [hrad]
  by_cases h1 : degrees < 0
  · by_cases h2 : pos = '\x00'
    · rw [hsd ⟨h1, h2⟩]
      simp only [h1, h2, ite_true, hx.1 h1, hfl1, hfl2, hminute, hsec, hzero, i1, i2, Int.toNat_natCast, hpush, hmn, and_self]
      generalize T % (60 * 10 ^ f) = S
      generalize M % 60 = m
      cases form <;> by_cases h3 : S = 0 <;> by_cases h4 : m = 0 <;>
        simp [h3, h4, Id.run, String.append_assoc] <;> rfl
    · rw [hsn ⟨h1, h2⟩]
      simp only [h1, h2, ite_true, ite_false, hx.1 h1, hfl1, hfl2, hminute, hsec, hzero, i1, i2, Int.toNat_natCast, hmn, and_false]
      generalize T % (60 * 10 ^ f) = S
      generalize M % 60 = m
      cases form <;> by_cases h3 : S = 0 <;> by_cases h4 : m = 0 <;>
        simp [h3, h4, Id.run, String.append_assoc] <;> rfl
  · rw [hsp h1]
    simp only [h1, ite_false, hx.2 h1, hfl1, hfl2, hminute, hsec, hzero, i1, i2, Int.toNat_natCast, hmn, false_and]
    generalize T % (60 * 10 ^ f) = S
    generalize M % 60 = m
    cases form <;> by_cases h3 : S = 0 <;> by_cases h4 : m = 0 <;>
      simp [h3, h4, Id.run, String.append_assoc] <;> rfl

end ProjModel.U2Dms
