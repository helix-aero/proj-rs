import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.projections.peirce.s02

/-! # `peirce_q`: the scroll parameters are bounded, and scrolling stays in the frame -/

namespace ProjModel.Gen.projections.peirce

open Real ProjModel.LotA

/-- An accepted `scrollx` / `scrolly` lies in `[-1, 1]`. -/
theorem scroll_shift_ok (params : Gen.engine.Params) (key : String) (v : ℝ)
    (h : scroll_shift (α := ℝ) params key = .ok v) : |v| ≤ 1 := by
  unfold scroll_shift at h
  by_cases f : Gen.engine.Params.flag (α := ℝ) params key = true
  · rw [ite_eq_right (not_not.mpr f)] at h
    simp only [pure_ok, ok_bind] at h
    match e : Gen.engine.Params.number (α := ℝ) params key with
    | .error x => rw [e] at h; cases h
    | .ok o =>
      rw [e] at h
      simp only [ok_bind, lit0, lit1] at h
      split at h
      · cases h
      rename_i c
      obtain ⟨c1, c2⟩ := not_or.mp c
      injection h with h
      rw [← h, abs_le]
      exact ⟨not_lt.mp c2, not_lt.mp c1⟩
  · rw [ite_eq_left f] at h
    injection h with h
    rw [← h]; norm_num

/-- What `build` stores: each scroll is in `[-1, 1]`, and is 0 unless the shape is the matching one. -/
theorem build_scrolls (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build (α := ℝ) "peirce_q" params frame = .ok (some st)) :
    ∃ (self : PeirceQ ℝ) (placed : Gen.engine.Frame ℝ), st = Gen.engine.classic_step placed self.toKernel ∧
      |self.scrollx| ≤ 1 ∧ |self.scrolly| ≤ 1 ∧ (self.shape ≠ .Horizontal → self.scrollx = 0) ∧
      (self.shape ≠ .Vertical → self.scrolly = 0) := by
  unfold build at h
  rw [ite_eq_right (by simp)] at h
  simp only [pure_ok, ok_bind] at h
  split at h
  · cases h
  have z : |(0.0 : ℝ)| ≤ 1 := by rw [lit0]; norm_num
  split at h
  case h_8 => cases h
  case h_6 =>
    simp only [reduceCtorEq, ↓reduceIte, ok_bind] at h
    obtain ⟨sx, hx, h⟩ := ProjModel.LotC.bind_eq_ok h
    obtain ⟨el, -, h⟩ := ProjModel.LotC.bind_eq_ok h
    simp only [Except.ok.injEq, Option.some.injEq] at h
    exact ⟨_, _, h.symm, scroll_shift_ok _ _ _ hx, z, fun n => absurd rfl n, fun _ => lit0⟩
  case h_7 =>
    simp only [reduceCtorEq, ↓reduceIte, ok_bind] at h
    obtain ⟨sy, hy, h⟩ := ProjModel.LotC.bind_eq_ok h
    obtain ⟨el, -, h⟩ := ProjModel.LotC.bind_eq_ok h
    simp only [Except.ok.injEq, Option.some.injEq] at h
    exact ⟨_, _, h.symm, z, scroll_shift_ok _ _ _ hy, fun _ => lit0, fun n => absurd rfl n⟩
  all_goals
    simp only [reduceCtorEq, ↓reduceIte, ok_bind] at h
    obtain ⟨el, -, h⟩ := ProjModel.LotC.bind_eq_ok h
    simp only [Except.ok.injEq, Option.some.injEq] at h
    exact ⟨_, _, h.symm, z, z, fun _ => lit0, fun _ => lit0⟩

/-- A scroll of at most one, then one wrap, keeps a coordinate of `[-s, s]` in `[-2s, 2s]` of period `4s`. -/
theorem wrap_range (s c x : ℝ) (hs : 0 ≤ s) (hc : |c| ≤ 1) (hx : |x| ≤ 2 * s) :
    |if s * 2 ≤ x + c * (s * 2 * 2) then x + c * (s * 2 * 2) - s * 2 * 2
      else if x + c * (s * 2 * 2) < -(s * 2) then x + c * (s * 2 * 2) + s * 2 * 2 else x + c * (s * 2 * 2)| ≤ 2 * s := by
  obtain ⟨a, b⟩ := abs_le.mp hx
  obtain ⟨d, e⟩ := abs_le.mp hc
  have p : c * (s * 2 * 2) ≤ 1 * (s * 2 * 2) := mul_le_mul_of_nonneg_right e (by positivity)
  have q : -1 * (s * 2 * 2) ≤ c * (s * 2 * 2) := mul_le_mul_of_nonneg_right d (by positivity)
  split_ifs with h1 h2 <;> rw [abs_le] <;> constructor <;> linarith

/-- Horizontal shape, scroll in `[-1, 1]`: if the recentred abscissa is within `±2E` (`E = 1.854…`), so is the
scrolled and wrapped one, and the ordinate is not touched. Same bound whatever the scroll. -/
theorem arrange_horizontal_range (self : PeirceQ ℝ) (lam phi x y : ℝ) (hs : self.shape = .Horizontal)
    (hc : |self.scrollx| ≤ 1)
    (hx : |(if phi < 0 then 1.8540746773013719 * 2 - x else x) - 1.8540746773013719| ≤ 2 * 1.8540746773013719) :
    |(PeirceQ.arrange self lam phi x y).1| ≤ 2 * 1.8540746773013719 ∧ (PeirceQ.arrange self lam phi x y).2 = y := by
  have E0 : (0 : ℝ) ≤ 1.8540746773013719 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  have half : (1.8540746773013719 : ℝ) * 2 / 2 = 1.8540746773013719 := by ring
  have w := wrap_range 1.8540746773013719 self.scrollx _ E0 hc hx
  unfold PeirceQ.arrange ELLIPTIC_SHIFT
  simp only [hs, lit0, two, half, reduceCtorEq, Bool.false_eq_true, false_and, ↓reduceIte, and_true, and_false,
    pure_bind]
  by_cases hp : phi < 0 <;> by_cases he : Num.eq self.scrollx (0 : ℝ) <;>
    simp only [hp, he, not_true_eq_false, not_false_eq_true, ↓reduceIte, ge_iff_le] at hx w ⊢
  · exact ⟨hx, rfl⟩
  · split_ifs at w ⊢ <;> exact ⟨w, rfl⟩
  · exact ⟨hx, rfl⟩
  · split_ifs at w ⊢ <;> exact ⟨w, rfl⟩

end ProjModel.Gen.projections.peirce
