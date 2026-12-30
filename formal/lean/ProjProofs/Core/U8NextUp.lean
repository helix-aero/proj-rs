import ProjProofs.LemmasC
import ProjModel.Gen.compat
import ProjModel.Gen.proj.s01

/-! # The next double, and the texts of the errors of creation -/

namespace ProjModel.U8NextUp

open ProjModel LotC

/-- A bit pattern without a sign, as a whole number of the smallest positive double, `2^-1074`. -/
def u8_steps (n : ℕ) : ℕ := if n / 2 ^ 52 = 0 then n % 2 ^ 52 else (n % 2 ^ 52 + 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1)

private theorem u8_steps_mono : StrictMono u8_steps := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold u8_steps
  generalize hP : (2 : ℕ) ^ 52 = P
  have pos : 1 < P := by rw [← hP]; norm_num
  obtain ⟨e, m, hm, rfl⟩ : ∃ e m, m < P ∧ n = P * e + m := ⟨n / P, n % P, Nat.mod_lt _ (by omega), (Nat.div_add_mod n P).symm⟩
  have d : (P * e + m) / P = e := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, add_zero]
  have r : (P * e + m) % P = m := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  rw [d, r]
  by_cases last : m + 1 = P
  · have d' : (P * e + m + 1) / P = e + 1 := by
      rw [show P * e + m + 1 = P * (e + 1) by rw [mul_add]; omega, Nat.mul_div_cancel_left _ (by omega)]
    have r' : (P * e + m + 1) % P = 0 := by
      rw [show P * e + m + 1 = P * (e + 1) by rw [mul_add]; omega, Nat.mul_mod_right]
    rw [d', r']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_add, Nat.add_sub_cancel]
    by_cases z : e = 0
    · subst z; simp; omega
    · rw [ite_eq_right z]
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      have : 0 < 2 ^ k := by positivity
      nlinarith
  · have hm' : m + 1 < P := by omega
    have d' : (P * e + m + 1) / P = e := by rw [add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm', add_zero]
    have r' : (P * e + m + 1) % P = m + 1 := by rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hm']
    rw [d', r']
    split
    · omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

private theorem u8_value (n : ℕ) (h : n < 2047 * 2 ^ 52) :
    Real'.ofBits 52 1023 n = u8_steps n * (2 : ℝ) ^ (-1074 : ℤ) ∧
      Real'.ofBits 52 1023 (2 ^ 63 + (n : ℤ)) = -(u8_steps n * (2 : ℝ) ^ (-1074 : ℤ)) := by
  have e : n / 2 ^ 52 < 2047 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact h
  have mag : ∀ s : ℝ, (if n / 2 ^ 52 = 0 then s * ((n % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (1 - ((1023 : ℕ) : ℤ) - ((52 : ℕ) : ℤ))
      else s * (((n % 2 ^ 52 : ℕ) : ℝ) + 2 ^ 52) * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - ((1023 : ℕ) : ℤ) - ((52 : ℕ) : ℤ))) =
      s * (u8_steps n * (2 : ℝ) ^ (-1074 : ℤ)) := by
    intro s
    unfold u8_steps
    split
    · norm_num; ring
    · next z =>
      obtain ⟨k, hk⟩ : ∃ k, n / 2 ^ 52 = k + 1 := ⟨n / 2 ^ 52 - 1, by omega⟩
      rw [hk]
      push_cast
      rw [show ((k : ℤ) + 1 - 1023 - 52) = (k : ℤ) + (-1074) by ring, zpow_add₀ (by norm_num), zpow_natCast]
      ring
  constructor
  · unfold Real'.ofBits
    have d1 : n / 2 ^ 52 % 2048 = n / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have d2 : n / 2 ^ 52 / 2048 = 0 := Nat.div_eq_of_lt (by omega)
    simp only [Int.toNat_natCast, show 2 * 1023 + 2 = 2048 from rfl, d1, d2, show ¬ (0 % 2 = 1) by omega, ite_false]
    rw [mag 1, one_mul]
  · unfold Real'.ofBits
    have t : ((2 : ℤ) ^ 63 + (n : ℤ)).toNat = 2 ^ 63 + n := by omega
    have q : (2 ^ 63 + n) / 2 ^ 52 = 2048 + n / 2 ^ 52 := by omega
    have r : (2 ^ 63 + n) % 2 ^ 52 = n % 2 ^ 52 := by omega
    have q1 : (2048 + n / 2 ^ 52) % 2048 = n / 2 ^ 52 := by omega
    have q2 : (2048 + n / 2 ^ 52) / 2048 = 1 := by omega
    simp only [t, q, r, show 2 * 1023 + 2 = 2048 from rfl, q1, q2, show 1 % 2 = 1 from rfl, ite_true]
    rw [mag (-1)]; ring

/-- The step of `next_up` over the reals, where the bits of a number are not known but the number of a bit pattern is. A positive number goes to the
pattern after its own and a negative one to the pattern before. And the finite patterns are in the order of their numbers: `2^63` more is the
opposite, a pattern without a sign is below another exactly when its number is. So the pattern after is the next double: no finite one is
between the two. -/
theorem u8_next_up_written :
    (∀ x : ℝ, x ≠ Num.infinity → 0 < x → Gen.compat.next_up_written x = Real'.ofBits 52 1023 (Num.toBits x + 1)) ∧
    (∀ x : ℝ, x ≠ Num.infinity → x < 0 → Gen.compat.next_up_written x = Real'.ofBits 52 1023 (Num.toBits x - 1)) ∧
    (∀ n m : ℕ, n < 2047 * 2 ^ 52 → m < 2047 * 2 ^ 52 → (Real'.ofBits 52 1023 n < Real'.ofBits 52 1023 m ↔ n < m) ∧
      Real'.ofBits 52 1023 (2 ^ 63 + (n : ℤ)) = -Real'.ofBits 52 1023 n) ∧
    (∀ n : ℕ, n + 1 < 2047 * 2 ^ 52 → Real'.ofBits 52 1023 n < Real'.ofBits 52 1023 (n + 1) ∧
      ∀ m : ℕ, m < 2047 * 2 ^ 52 → ¬ (Real'.ofBits 52 1023 n < Real'.ofBits 52 1023 m ∧ Real'.ofBits 52 1023 m < Real'.ofBits 52 1023 (n + 1))) := by
  have step : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have order : ∀ n m : ℕ, n < 2047 * 2 ^ 52 → m < 2047 * 2 ^ 52 → (Real'.ofBits 52 1023 n < Real'.ofBits 52 1023 m ↔ n < m) := by
    intro n m hn hm
    rw [(u8_value n hn).1, (u8_value m hm).1, mul_lt_mul_iff_left₀ step, Nat.cast_lt, u8_steps_mono.lt_iff_lt]
  have z : (0.0 : ℝ) = 0 := zero_lit
  refine ⟨fun x h0 h1 => ?_, fun x h0 h1 => ?_, fun n m hn hm => ⟨order n m hn hm, by rw [(u8_value n hn).2, (u8_value n hn).1]⟩, fun n hn => ?_⟩
  · unfold Gen.compat.next_up_written
    simp only [id_run, id_pure]
    rw [ite_eq_right (by rintro (h | h); exacts [absurd h Bool.false_ne_true, h0 h]), ite_eq_right (by rw [z]; exact h1.ne'),
      ite_eq_left (by rw [z]; exact h1)]
    rfl
  · unfold Gen.compat.next_up_written
    simp only [id_run, id_pure]
    rw [ite_eq_right (by rintro (h | h); exacts [absurd h Bool.false_ne_true, h0 h]), ite_eq_right (by rw [z]; exact h1.ne),
      ite_eq_right (by rw [z]; exact not_lt.2 h1.le)]
    rfl
  · have c : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [c]
    refine ⟨(order n (n + 1) (by omega) hn).2 (by omega), fun m hm => ?_⟩
    rw [order n m (by omega) hm, order m (n + 1) hm hn]
    omega

end ProjModel.U8NextUp
