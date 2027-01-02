import ProjProofs.LemmasC
import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere3.s02

/-! # `euler`, `murd*`, `pconic`, `tissot`, `vitk1`: what `build` checks and stores; `aitoff` symmetries -/

namespace ProjModel.Gen.projections.sphere3

open Real ProjModel.LotA

/-- The two standard parallels are accepted only when both are given and neither half difference nor half sum is
below `1e-10`; the result is that half difference and half sum. -/
theorem standard_parallels_ok (params : Gen.engine.Params) (del sig : ℝ)
    (h : standard_parallels (α := ℝ) params = .ok (del, sig)) :
    ∃ l1 l2, Gen.engine.Params.radians (α := ℝ) params "lat_1" = .ok (some l1) ∧
      Gen.engine.Params.radians (α := ℝ) params "lat_2" = .ok (some l2) ∧ del = 1 / 2 * (l2 - l1) ∧
      sig = 1 / 2 * (l2 + l1) ∧ 1e-10 ≤ |del| ∧ 1e-10 ≤ |sig| := by
  unfold standard_parallels at h
  match e1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" with
  | .error e => rw [e1] at h; cases h
  | .ok none => rw [e1] at h; cases h
  | .ok (some l1) =>
  match e2 : Gen.engine.Params.radians (α := ℝ) params "lat_2" with
  | .error e => rw [e1, e2] at h; cases h
  | .ok none => rw [e1, e2] at h; cases h
  | .ok (some l2) =>
  rw [e1, e2] at h
  simp only [ok_bind, pure_ok, litHalf, num_abs] at h
  split at h
  · cases h
  rename_i c
  obtain ⟨c1, c2⟩ := not_or.mp c
  injection h with h
  injection h with h1 h2
  refine ⟨l1, l2, rfl, rfl, h1.symm, h2.symm, ?_, ?_⟩
  · rw [← h1]; exact le_trans (by norm_num) (not_lt.mp c1)
  · rw [← h2]; exact le_trans (by norm_num) (not_lt.mp c2)

theorem sin_ne_of {t : ℝ} (h0 : t ≠ 0) (h : |t| < π) : sin t ≠ 0 := by
  have := abs_lt.mp h
  exact fun e => h0 ((sin_eq_zero_iff_of_lt_of_lt this.1 this.2).mp e)

theorem tan_ne_of {t : ℝ} (h0 : t ≠ 0) (h : |t| < π / 2) : tan t ≠ 0 := by
  rw [tan_eq_sin_div_cos]
  exact div_ne_zero (sin_ne_of h0 (by linarith [pi_pos])) (cos_pos_of_abs h).ne'

/-- For latitudes in `[-90°, 90°]` the cone constant of every conic of this family is not 0, which the round trips
assume; the kind and the half sum are stored as given. -/
theorem sconic_cone (frame : Gen.engine.Frame ℝ) (params : Gen.engine.Params) (kind : ConicKind) (s : Sconic ℝ)
    (l1 l2 : ℝ) (e1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" = .ok (some l1))
    (e2 : Gen.engine.Params.radians (α := ℝ) params "lat_2" = .ok (some l2)) (b1 : |l1| ≤ π / 2) (b2 : |l2| ≤ π / 2)
    (h : sconic (α := ℝ) frame params kind = .ok s) :
    s.kind = kind ∧ s.sig = 1 / 2 * (l2 + l1) ∧ s.n ≠ 0 := by
  unfold sconic at h
  match e : standard_parallels (α := ℝ) params with
  | .error x => rw [e] at h; cases h
  | .ok (del, sig) =>
  obtain ⟨m1, m2, f1, f2, hd, hs, nd, ns⟩ := standard_parallels_ok params del sig e
  rw [e1] at f1; rw [e2] at f2
  injection f1 with f1; injection f1 with f1; injection f2 with f2; injection f2 with f2
  subst f1 f2
  rw [e] at h
  have d0 : del ≠ 0 := by intro z; rw [z, abs_zero] at nd; norm_num at nd
  have s0 : sig ≠ 0 := by intro z; rw [z, abs_zero] at ns; norm_num at ns
  have dpos : 0 < |del| := abs_pos.mpr d0
  have spos : 0 < |sig| := abs_pos.mpr s0
  have sum : |del| + |sig| ≤ π / 2 := by
    have a := abs_le.mp b1
    have b := abs_le.mp b2
    rcases abs_cases del with ⟨p, _⟩ | ⟨p, _⟩ <;> rcases abs_cases sig with ⟨q, _⟩ | ⟨q, _⟩ <;>
      rw [p, q, hd, hs] <;> linarith [a.1, a.2, b.1, b.2]
  have dlt : |del| < π / 2 := by linarith
  have slt : |sig| < π / 2 := by linarith
  have hp := pi_pos
  have ss : sin sig ≠ 0 := sin_ne_of s0 (by linarith)
  have sd : sin del ≠ 0 := sin_ne_of d0 (by linarith)
  have td : tan del ≠ 0 := tan_ne_of d0 dlt
  have cd : 0 < cos del := cos_pos_of_abs dlt
  cases kind <;>
    simp only [ok_bind, pure_ok, lit0, lit1, lit2, litHalf, num_sin, num_cos, num_tan, num_sqrt, num_abs, fracPi2_real] at h
  case Pconic =>
    split at h
    · cases h
    injection h with h
    subst h
    exact ⟨rfl, hs, ss⟩
  case Tissot =>
    obtain ⟨_, -, h⟩ := LotC.bind_eq_ok h
    injection h with h
    subst h
    exact ⟨rfl, hs, ss⟩
  all_goals
    injection h with h
    subst h
    refine ⟨rfl, hs, ?_⟩
  · exact div_ne_zero (mul_ne_zero ss sd) d0
  · exact ss
  · exact mul_ne_zero ss (sqrt_ne_zero'.mpr cd)
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero ss sd) td) (mul_ne_zero d0 d0)
  · exact div_ne_zero (mul_ne_zero td ss) d0

/-- Aitoff mirrors east and west. -/
theorem aitoff_forward_neg_lam (lam phi : ℝ) :
    aitoff_forward (-lam) phi = (-(aitoff_forward lam phi).1, (aitoff_forward lam phi).2) := by
  unfold aitoff_forward
  simp only [litHalf, lit0, lit1, lit2, mul_neg, num_sin, num_cos, sin_neg, cos_neg, num_hypot, num_atan2, neg_sq,
    neg_mul]

/-- On the equator, for a longitude in `[0, 2π)`, Aitoff is true to scale: `x = lam`. -/
theorem aitoff_forward_equator (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 2 * π) : aitoff_forward lam 0 = (lam, 0) := by
  have hp := pi_pos
  have s0 : 0 ≤ sin (1 / 2 * lam) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs : √(sin (1 / 2 * lam) ^ 2 + 0 ^ 2) = sin (1 / 2 * lam) := by
    norm_num [sqrt_sq s0]
  unfold aitoff_forward
  simp only [litHalf, lit0, lit1, lit2, num_sin, num_cos, sin_zero, cos_zero, num_hypot, num_atan2, num_eq, zero_mul,
    one_mul, hs]
  by_cases z : sin (1 / 2 * lam) = 0
  · have : 1 / 2 * lam = 0 :=
      (sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp z
    have l0 : lam = 0 := by linarith
    subst l0
    simp
  · have a : Complex.arg ⟨cos (1 / 2 * lam), sin (1 / 2 * lam)⟩ = 1 / 2 * lam := by
      have := arg_polar (r := 1) (t := 1 / 2 * lam) one_pos (by linarith) (by linarith)
      simpa only [one_mul] using this
    rw [ite_eq_right z, a]
    congr 1
    rw [show (1 / 2 * lam) = lam / 2 by ring] at z ⊢
    field_simp

end ProjModel.Gen.projections.sphere3
