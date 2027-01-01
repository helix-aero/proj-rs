import ProjProofs.Core.Z2WrapFrame
import ProjProofs.Core.X3Bowring

/-! # `cart` there and back for every longitude it accepts -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- Every longitude has a name in `(-π, π]`. -/
theorem z2_wrap_name (l : ℝ) : ∃ k : ℤ, -π < l + 2 * π * k ∧ l + 2 * π * k ≤ π := by
  have hp := pi_pos
  refine ⟨-⌈(l - π) / (2 * π)⌉, ?_, ?_⟩
  · have h := Int.ceil_lt_add_one ((l - π) / (2 * π))
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h
    push_cast; linarith
  · have h := Int.le_ceil ((l - π) / (2 * π))
    rw [div_le_iff₀ (by positivity)] at h
    push_cast; linarith

/-- `cart` with or without `+over`, for every longitude up to 10 rad, on an ellipsoid like the Earth, off the poles and above `-a/100`: the
longitude comes back exactly, a whole number of turns away, the latitude and the height within the error of one round of Bowring. -/
theorem z2_wrap_cart (s : CartStep ℝ) (hE : X3Bowring.Earthlike s.frame.earth) (hr : s.frame.prepare = .Run)
    (hu : s.frame.fr_meter * s.frame.to_meter = 1) (hg : s.frame.geoc = false) (c q : Coord ℝ) (hy : |c.y| < π / 2)
    (hh : -(s.frame.earth.a / 100) ≤ c.z) (ok : s.forward c = .ok q) :
    ∃ d, ∃ k : ℤ, s.inverse q = .ok d ∧ d.x = c.x + 2 * π * k ∧ (s.frame.over = false → |d.x| < π + 1.0e-12) ∧
      (s.frame.over = false ∧ |c.x| < π - 1.0e-12 ∨
        s.frame.over = true ∧ -π < c.x - s.frame.from_greenwich - s.frame.lam0 ∧ c.x - s.frame.from_greenwich - s.frame.lam0 ≤ π → d.x = c.x) ∧
      |d.y - c.y| ≤ s.frame.earth.es ^ 3 * c.z ^ 2 * s.frame.earth.a / (s.frame.earth.a + c.z) ^ 3 ∧
      (2.0e-6 ≤ cos c.y → |d.z - c.z| ≤ 4 * s.frame.earth.es ^ 3 * c.z ^ 2 * s.frame.earth.a / (s.frame.earth.a + c.z) ^ 2) ∧ d.t = c.t := by
  unfold CartStep.forward at ok
  cases hp : prepare_forward s.frame c.x c.y with
  | error e => rw [hp] at ok; cases ok
  | ok p =>
  obtain ⟨lam, phi⟩ := p
  obtain ⟨-, ⟨k, hk, k0⟩, -, t, ht, hphi⟩ := z2_wrap_enter s.frame c.x c.y lam phi hr hp
  rw [latitude_gate_ok c.y hy.le] at ht
  cases ht
  have hphi : phi = c.y := by rw [hphi]; simp [z2_wrap_lat_in, hg]
  subst hphi
  obtain ⟨i, i1, i2⟩ := z2_wrap_name lam
  have turn : geodetic_to_cartesian s.frame.earth lam c.y c.z = geodetic_to_cartesian s.frame.earth (lam + 2 * π * i) c.y c.z := by
    have e : lam + 2 * π * i = lam + i * (2 * π) := by ring
    unfold geodetic_to_cartesian
    simp only [num_sin, num_cos, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have back := X3Bowring.x3_cart_any_height s.frame.earth hE (lam + 2 * π * i) c.y c.z i1 i2 hy hh
  rw [← turn] at back
  obtain ⟨X, Y, Z, hG⟩ : ∃ X Y Z, geodetic_to_cartesian s.frame.earth lam c.y c.z = (X, Y, Z) := ⟨_, _, _, rfl⟩
  rw [hG] at back
  obtain ⟨l', p', z', hB⟩ : ∃ l' p' z', cartesian_to_geodetic s.frame.earth X Y Z = (l', p', z') := ⟨_, _, _, rfl⟩
  simp only [hB] at back
  obtain ⟨b1, b2, b3⟩ := back
  simp only [hp, hG, bind, Except.bind, pure, Except.pure] at ok
  cases ok
  have cu (v : ℝ) : s.frame.to_meter * (s.frame.fr_meter * v) = v := by rw [← mul_assoc, mul_comm s.frame.to_meter, hu, one_mul]
  obtain ⟨j, hj, j1, j2⟩ := z2_wrap_leave s.frame c.x p' (k + i)
  have e : c.x - s.frame.from_greenwich - s.frame.lam0 + 2 * π * ((k + i : ℤ) : ℝ) = l' := by rw [b1, hk]; push_cast; ring
  rw [e, show z2_wrap_lat_out s.frame p' = p' by simp [z2_wrap_lat_out, hg]] at hj
  refine ⟨⟨c.x + 2 * π * j, p', z', c.t⟩, j, ?_, rfl, j2, ?_, b2, b3, rfl⟩
  · unfold CartStep.inverse
    unfold finish_angular at hj
    simp only [num_mul, num_add, cu, hB, hg, Bool.false_eq_true, if_false, id_run, id_pure, pure, Except.pure] at hj ⊢
    by_cases ho : s.frame.over = true
    · simp only [ho, not_true_eq_false, if_false] at hj ⊢
      injection hj with h1 _
      rw [h1]
    · have ho' : s.frame.over = false := by simpa using ho
      simp only [ho', Bool.false_eq_true, not_false_eq_true, if_true] at hj ⊢
      injection hj with h1 _
      rw [h1]
  · rintro (⟨ho, h⟩ | ⟨ho, h1, h2⟩)
    · rw [z2_wrap_zero_turns 0 c.x j (by simpa using h) (by simpa using j2 ho)]; simp
    · have l0 : lam = c.x - s.frame.from_greenwich - s.frame.lam0 := by rw [hk, k0 ho]; simp
      rw [← l0] at h1 h2
      have hpi := pi_pos
      have up : (i : ℝ) < 1 := by nlinarith
      have lo : (-1 : ℝ) < i := by nlinarith
      have a1 : i < 1 := by exact_mod_cast up
      have a2 : -1 < i := by exact_mod_cast lo
      have : j = 0 := by rw [j1 ho, k0 ho]; omega
      simp [this]

end ProjModel
