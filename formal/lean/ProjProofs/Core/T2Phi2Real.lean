import ProjProofs.Core.T2Phi2

/-!
# Over the reals, the lanes of `phi2` never meet
-/

namespace ProjModel.T2Kernels
open Gen.outside Gen.simd.kernels Gen.simd.math

noncomputable section

def t2_num (z : ℝ) : ℝ :=
  z * z * (z * z * -8.750608600031904122785e-1 + (z * -1.615753718733365076637e1 + -7.500855792314704667340e1)) +
    (z * -1.228866684490136173410e2 + -6.485021904942025371773e1)

def t2_den (z : ℝ) : ℝ :=
  z * z * (z * z) * (z + 2.485846490142306297962e1) +
    (z * z * (z * 1.650270098316988542046e2 + 4.328810604912902668951e2) +
      (z * 4.853903996359136964868e2 + 1.945506571482613964425e2))

/-- The fraction `atan` uses near zero. -/
def t2_rat (x : ℝ) : ℝ := t2_num (x * x) / t2_den (x * x) * (x * (x * x)) + x

theorem t2_rat_neg (x : ℝ) : t2_rat (-x) = -t2_rat x := by
  simp only [t2_rat, neg_mul_neg]
  ring

theorem t2_rat_nonneg (x : ℝ) (h0 : 0 ≤ x) : 0 ≤ t2_rat x := by
  have hz : 0 ≤ x * x := mul_nonneg h0 h0
  have hd : 0 < t2_den (x * x) := by unfold t2_den; positivity
  have hs : 0 ≤ t2_den (x * x) + t2_num (x * x) * (x * x) := by
    generalize x * x = z at *
    have : t2_den z + t2_num z * z = 1.945506571482613964425e2 + (4.853903996359136964868e2 - 6.485021904942025371773e1) * z +
        (4.328810604912902668951e2 - 1.228866684490136173410e2) * z ^ 2 +
        (1.650270098316988542046e2 - 7.500855792314704667340e1) * z ^ 3 +
        (2.485846490142306297962e1 - 1.615753718733365076637e1) * z ^ 4 + (1 - 8.750608600031904122785e-1) * z ^ 5 := by
      unfold t2_den t2_num; ring
    rw [this]
    norm_num
    positivity
  have : t2_rat x = x * ((t2_den (x * x) + t2_num (x * x) * (x * x)) / t2_den (x * x)) := by
    unfold t2_rat
    generalize t2_den (x * x) = d at *
    generalize t2_num (x * x) = n at *
    have := hd.ne'
    field_simp
    ring
  rw [this]
  positivity

theorem t2_rational {ι : Type} (l : Array ι) (f : ι → ℝ) :
    atan_rational (⟨l.map f⟩ : Packet ℝ) = ⟨l.map fun x => t2_rat (f x)⟩ := by
  simp only [atan_rational, estrin4, estrin5_monic]
  t2_inside
  rfl

/-- Over the reals the two ways of the vector `atan` agree near zero, so that each lane stands alone. -/
theorem t2_atan_lanes : ∃ g : ℝ → ℝ, ∀ l : Array ℝ, Packet.atan ⟨l⟩ = ⟨l.map g⟩ := by
  obtain ⟨G, hG, hs⟩ : ∃ G : ℝ → ℝ, (∀ l : Array ℝ, ¬ (∀ y ∈ l, |y| < (ATAN_SMALL : ℝ)) → Packet.atan ⟨l⟩ = ⟨l.map G⟩) ∧
      ∀ x : ℝ, |x| < ATAN_SMALL → G x = t2_rat x := by
    apply Exists.intro
    constructor
    · intro l h
      conv_lhs => rw [t2_id l]
      simp only [Packet.atan]
      t2_inside
      rw [ite_eq_right fun c => h (by rw [t2_all] at c; simpa using c), t2_rational]
      t2_inside
      rfl
    · intro x hx
      have n1 : ¬ (|x| ≥ (ATAN_SMALL : ℝ)) := not_le.mpr hx
      simp only [num_abs, n1, decide_false, Bool.false_eq_true, ite_false, num_copysign]
      have z0 : ((0.0 : ℝ)) = 0 := by norm_num
      have z1 : ((1.0 : ℝ)) = 1 := by norm_num
      have r0 := t2_rat_nonneg |x| (abs_nonneg x)
      show (if x < 0 then -|t2_rat (|x| / (1.0 : ℝ)) + (0.0 : ℝ) + (0.0 : ℝ)| else |t2_rat (|x| / (1.0 : ℝ)) + (0.0 : ℝ) + (0.0 : ℝ)|) = _
      rw [z0, z1, div_one, add_zero, add_zero, abs_of_nonneg r0]
      split
      · rw [abs_of_neg ‹x < 0›, t2_rat_neg, neg_neg]
      · rw [abs_of_nonneg (not_lt.mp ‹_›)]
  refine ⟨G, fun l => ?_⟩
  by_cases h : ∀ y ∈ l, |y| < (ATAN_SMALL : ℝ)
  · conv_lhs => rw [t2_id l]
    simp only [Packet.atan]
    t2_inside
    rw [ite_eq_left (by rw [t2_all]; simpa using h), t2_rational]
    simp only [Id.run]
    show (⟨l.map fun x => t2_rat x⟩ : Packet ℝ) = _
    congr 1
    exact Array.map_congr_left fun x hx => (hs x (h x hx)).symm
  · exact hG l h

theorem t2_small_ratio (e t : ℝ) (he : |e| < 0.15) : |e * t / √(t * t + 1)| < 0.15 := by
  have h1 : 0 < √(t * t + 1) := Real.sqrt_pos.mpr (by nlinarith [mul_self_nonneg t])
  have h2 : |t| ≤ √(t * t + 1) := by
    rw [← Real.sqrt_mul_self_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_div, abs_of_pos h1, abs_mul, div_lt_iff₀ h1]
  calc |e| * |t| ≤ |e| * √(t * t + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg e)
    _ < 0.15 * √(t * t + 1) := mul_lt_mul_of_pos_right he h1

theorem t2_round_real (e : ℝ) (he : |e| < 0.15) (tp st t : ℝ → ℝ) (a : ℝ → Bool) : ∃ (t' : ℝ → ℝ) (a' : ℝ → Bool),
    ∀ (tok : PacketToken) (l : Array ℝ), (l.size : Int) = tok.width →
    t2_round tok ⟨l.map tp⟩ ⟨l.map st⟩ e (⟨l.map t⟩, ⟨l.map a⟩) = (⟨l.map t'⟩, ⟨l.map a'⟩) := by
  obtain ⟨S, hS⟩ := t2_sinh_lanes (α := ℝ)
  obtain ⟨A0, A1, hA⟩ := t2_atanh_lanes (α := ℝ)
  apply Exists.intro
  apply Exists.intro
  intro tok l h
  simp only [t2_round, t2_splat tok l h]
  t2_inside
  have near : ∀ y ∈ l.map fun x => e * t x / Num.sqrt (Num.fma (t x) (t x) (1.0 : ℝ)), Num.abs y < (0.15 : ℝ) := by
    refine (t2_mem_map l _ _).2 fun x _ => ?_
    have := t2_small_ratio e (t x) he
    show |e * t x / √(t x * t x + (1.0 : ℝ))| < (0.15 : ℝ)
    rw [show ((1.0 : ℝ)) = 1 by norm_num]
    exact this
  rw [(hA _).1 near]
  simp only [Array.map_map, Function.comp_def]
  t2_inside
  rw [hS]
  simp only [Array.map_map, Function.comp_def]
  t2_inside
  rfl

/-- **`phi2`, one lane**: over the reals, with an eccentricity under 0.15 (the Earth's is 0.082), the latitude of lane
`i` is what `phi2` gives alone on the `ts` of lane `i`, whatever the other lanes hold and however many rounds they take. -/
theorem t2_phi2_earth (tok : PacketToken) (ts : Array ℝ) (e : ℝ) (he : |e| < 0.15) (h : (ts.size : Int) = tok.width)
    (i : ℕ) (hi : i < ts.size) :
    (phi2 tok ⟨ts⟩ e).lanes.size = ts.size ∧
    (phi2 tok ⟨ts⟩ e).lanes[i]? = (phi2 ⟨1⟩ ⟨#[ts[i]]⟩ e).lanes[0]? := by
  obtain ⟨tp, st, t0, a0, hp⟩ := t2_phi2_start (α := ℝ) e
  obtain ⟨g, hg⟩ := t2_atan_lanes
  have form : ∀ n, ∃ (t : ℝ → ℝ) (a : ℝ → Bool), ∀ (tok : PacketToken) (l : Array ℝ), (l.size : Int) = tok.width →
      (t2_round tok ⟨l.map tp⟩ ⟨l.map st⟩ e)^[n] (⟨l.map t0⟩, ⟨l.map a0⟩) = (⟨l.map t⟩, ⟨l.map a⟩) := by
    intro n
    induction n with
    | zero => exact ⟨t0, a0, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨t, a, ih⟩ := ih
      obtain ⟨t', a', hr⟩ := t2_round_real e he tp st t a
      exact ⟨t', a', fun tok l hl => by rw [Function.iterate_succ_apply', ih tok l hl, hr tok l hl]⟩
  obtain ⟨t, a, hf⟩ := form 5
  have all : ∀ (tok : PacketToken) (l : Array ℝ), (l.size : Int) = tok.width → phi2 tok ⟨l⟩ e = ⟨l.map fun x => g (t x)⟩ := by
    intro tok l hl
    rw [hp tok l hl, hf tok l hl, hg, Array.map_map]
    rfl
  rw [all tok ts h, all ⟨1⟩ #[ts[i]] rfl]
  simp [hi]

end

end ProjModel.T2Kernels
