import ProjProofs.Reals
import ProjModel.Gen.geodesic.s00

/-! # `geodesic`: the series `C3` and `C4` in `eps` -/

namespace ProjModel.Gen.geodesic

open Real

private theorem one : (1.0 : ℝ) = 1 := by norm_num

private theorem while_inv {σ : Type} (n : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (P Q : σ → Prop) (m : σ → Nat)
    (h0 : P init) (hm : m init < n)
    (step : ∀ i s, P s → (∃ s', f i s = .done s' ∧ Q s') ∨ (∃ s', f i s = .yield s' ∧ P s' ∧ m s' < m s)) :
    Q (Id.run (forIn [0:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  have : ∀ (l : List Nat) (s : σ), P s → m s < l.length → Q (Id.run (forIn l s f)) := by
    intro l
    induction l with
    | nil => intro s _ h; simp at h
    | cons a l ih =>
      intro s hs hl
      rw [List.forIn_cons]
      rcases step a s hs with ⟨s', h, hq⟩ | ⟨s', h, hp, hlt⟩
      · rw [h]; exact hq
      · rw [h]; exact ih s' hp (by simp at hl; omega)
  exact this _ _ h0 (by simpa using hm)

private noncomputable def horner (p : Array ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => Rs.idx p 0
  | n + 1 => horner p x n * x + Rs.idx p (n + 1 : ℕ)

private theorem poly (n : ℕ) (hn : n < 9) (p : Array ℝ) (x : ℝ) : polyvalx (n : ℤ) p x = horner p x n := by
  unfold polyvalx
  have h0 : ¬ (n : ℤ) < 0 := by omega
  simp only [h0, ite_false]
  refine while_inv Rs.loopFuel _ _ (fun s : ℤ × ℝ × ℤ => ∃ k : ℕ, k ≤ n ∧ s = (((k : ℤ) + 1), horner p x k, (n : ℤ) - k))
    (fun s => s.2.1 = horner p x n) (fun s => (s.2.2 + 1).toNat) ⟨0, by omega, by simp [horner]⟩
    (by show ((n : ℤ) + 1).toNat < Rs.loopFuel; have : 10 < Rs.loopFuel := by decide
        omega) ?_
  rintro _ s ⟨k, hk, rfl⟩
  dsimp only
  by_cases h : (n : ℤ) - k - 1 < 0
  · refine Or.inl ⟨_, ite_eq_left h, ?_⟩
    have : k = n := by omega
    simp [this]
  · refine Or.inr ⟨_, ite_eq_right h, ⟨k + 1, by omega, ?_⟩, by dsimp only; omega⟩
    have e : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine Prod.ext (by push_cast; ring) (Prod.ext ?_ (by push_cast; ring))
    dsimp only
    rw [horner, ← e]

private theorem poly0 (p : Array ℝ) (x : ℝ) : polyvalx 0 p x = horner p x 0 := poly 0 (by norm_num) p x
private theorem poly1 (p : Array ℝ) (x : ℝ) : polyvalx 1 p x = horner p x 1 := poly 1 (by norm_num) p x
private theorem poly2 (p : Array ℝ) (x : ℝ) : polyvalx 2 p x = horner p x 2 := poly 2 (by norm_num) p x
private theorem poly3 (p : Array ℝ) (x : ℝ) : polyvalx 3 p x = horner p x 3 := poly 3 (by norm_num) p x
private theorem poly4 (p : Array ℝ) (x : ℝ) : polyvalx 4 p x = horner p x 4 := poly 4 (by norm_num) p x
private theorem poly5 (p : Array ℝ) (x : ℝ) : polyvalx 5 p x = horner p x 5 := poly 5 (by norm_num) p x

/-- `c3f` writes the five coefficients `C3_l = eps^l P_l(eps)`, `P_l` of degree `5 - l` read in `c3x` one after the other,
highest power first; entry 0 is kept. -/
theorem Geodesic.pb_c3f (g : Geodesic ℝ) (e x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 c0 c1 c2 c3 c4 c5 : ℝ)
    (h : g.c3x = #[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14]) :
    g.c3f e #[c0, c1, c2, c3, c4, c5] =
      #[c0,
        e ^ 1 * ((((x0 * e + x1) * e + x2) * e + x3) * e + x4),
        e ^ 2 * (((x5 * e + x6) * e + x7) * e + x8),
        e ^ 3 * ((x9 * e + x10) * e + x11),
        e ^ 4 * (x12 * e + x13),
        e ^ 5 * x14] := by
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  have r : (Rs.rangeI 1 6).toList = [1, 2, 3, 4, 5] := by simp [Rs.rangeI, List.range_succ]
  unfold Geodesic.c3f
  simp only [n, one, ← Array.forIn_toList, r, List.forIn_cons, List.forIn_nil]
  simp [h, Rs.slice, Rs.idx, Rs.setIdx, poly0, poly1, poly2, poly3, poly4, horner, Id.run, bind, pure, Except.toOption]
  repeat' apply And.intro
  all_goals (left; ring1)

/-- `c4f` writes the six coefficients `C4_l = eps^l P_l(eps)`, `P_l` of degree `5 - l` read in `c4x` one after the other,
highest power first. -/
theorem Geodesic.pb_c4f (g : Geodesic ℝ) (e x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 c0 c1 c2 c3 c4 c5 : ℝ)
    (h : g.c4x = #[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20]) :
    g.c4f e #[c0, c1, c2, c3, c4, c5] =
      #[e ^ 0 * (((((x0 * e + x1) * e + x2) * e + x3) * e + x4) * e + x5),
        e ^ 1 * ((((x6 * e + x7) * e + x8) * e + x9) * e + x10),
        e ^ 2 * (((x11 * e + x12) * e + x13) * e + x14),
        e ^ 3 * ((x15 * e + x16) * e + x17),
        e ^ 4 * (x18 * e + x19),
        e ^ 5 * x20] := by
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  have r : (Rs.rangeI 0 6).toList = [0, 1, 2, 3, 4, 5] := by simp [Rs.rangeI, List.range_succ]
  unfold Geodesic.c4f
  simp only [n, one, ← Array.forIn_toList, r, List.forIn_cons, List.forIn_nil]
  simp [h, Rs.slice, Rs.idx, Rs.setIdx, poly0, poly1, poly2, poly3, poly4, poly5, horner, Id.run, bind, pure, Except.toOption]
  repeat' apply And.intro
  all_goals (left; ring1)

end ProjModel.Gen.geodesic
