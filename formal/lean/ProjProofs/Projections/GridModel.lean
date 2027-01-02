import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.grid.s00

/-! # `models/grid`: the grids of `deformation` and `defmodel` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.grid

open LotC

/-- A grid with `width * height * samples` values holds every node: `value` never misses one of its own. -/
theorem Grid.value_total (g : Grid ℝ) (hsz : (g.values.size : ℤ) = g.width * g.height * g.samples) (x y s : ℤ)
    (hx : 0 ≤ x) (hxw : x < g.width) (hy : 0 ≤ y) (hyh : y < g.height) (hs : 0 ≤ s) (hss : s < g.samples) :
    ∃ v, g.value x y s = some v ∧ g.values[((y * g.width + x) * g.samples + s).toNat]? = some v := by
  have k0 : 0 ≤ (y * g.width + x) * g.samples + s := by
    have : 0 ≤ y * g.width := mul_nonneg hy (by omega)
    have : 0 ≤ (y * g.width + x) * g.samples := mul_nonneg (by omega) (by omega)
    omega
  have k1 : (y * g.width + x) * g.samples + s < (g.values.size : ℤ) := by
    have h1 : y * g.width + x + 1 ≤ g.width * g.height := by
      have := mul_le_mul_of_nonneg_left (show y + 1 ≤ g.height by omega) (show 0 ≤ g.width by omega)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ g.samples by omega)
    rw [hsz]; nlinarith
  have k2 : ((y * g.width + x) * g.samples + s).toNat < g.values.size := by omega
  refine ⟨g.values[((y * g.width + x) * g.samples + s).toNat], ?_, by simp [k2]⟩
  unfold Grid.value
  rw [if_neg (by omega)]
  simp only [id_run, id_pure, Rs.getO]
  simp [k0, k2]

/-- `contains` says yes only for a point that is in the extent within `eps`, after at most one turn of longitude on a
geographic grid. -/
theorem Grid.contains_sound (g : Grid ℝ) (x y eps : ℝ) (h : g.contains x y eps = true) :
    g.south ≤ y + eps ∧ y - eps ≤ g.north ∧ ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ (g.geographic = false → k = 0) ∧
      g.west ≤ x + 2 * Real.pi * k + eps ∧ x + 2 * Real.pi * k - eps ≤ g.east := by
  unfold Grid.contains at h
  simp only [num_add, num_sub, num_mul, num_ge, num_le, num_lt, num_gt, num_pi, id_run, id_pure,
    show (2.0 : ℝ) = 2 by norm_num] at h
  by_cases h1 : g.south ≤ y + eps ∧ y - eps ≤ g.north
  swap
  · rw [if_pos h1] at h; cases h
  rw [if_neg (not_not.mpr h1)] at h
  refine ⟨h1.1, h1.2, ?_⟩
  split_ifs at h with hg h2 h3 <;> rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  · exact ⟨1, by norm_num, le_refl _, by simp [hg], by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
  · exact ⟨-1, le_refl _, by norm_num, by simp [hg], by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
  · exact ⟨0, by norm_num, by norm_num, fun _ => rfl, by simp; linarith [h.1], by simp; linarith [h.2]⟩
  · exact ⟨0, by norm_num, by norm_num, fun _ => rfl, by simp; linarith [h.1], by simp; linarith [h.2]⟩

/-- Every point of the extent is contained. -/
theorem Grid.contains_of_mem (g : Grid ℝ) (x y eps : ℝ) (he : 0 ≤ eps) (h1 : g.south ≤ y) (h2 : y ≤ g.north) (h3 : g.west ≤ x)
    (h4 : x ≤ g.east) : g.contains x y eps = true := by
  unfold Grid.contains
  simp only [num_add, num_sub, num_mul, num_ge, num_le, num_lt, num_gt, num_pi, id_run, id_pure]
  rw [if_neg (not_not.mpr ⟨by linarith, by linarith⟩), if_neg (by linarith : ¬ x + eps < g.west), if_neg (by linarith : ¬ g.east < x - eps)]
  have : (decide (g.west ≤ x + eps) && decide (x - eps ≤ g.east)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> linarith
  split_ifs <;> exact this

/-- A GTX file that opens gives a geographic grid of one sample with exactly `width * height` values (so that
`value_total` applies), at least one node each way, steps above 0, its east and north on the last nodes, and all its values inside
the file. -/
theorem open_gtx_spec (bytes : Array ℤ) (g : Grid ℝ) (h : open_gtx bytes = some g) :
    (g.values.size : ℤ) = g.width * g.height * g.samples ∧ g.samples = 1 ∧ 0 < g.width ∧ 0 < g.height ∧ g.geographic = true ∧ 0 < g.res_x ∧ 0 < g.res_y ∧
    g.east = g.west + g.res_x * (g.width - 1) ∧ g.north = g.south + g.res_y * (g.height - 1) ∧
    40 + g.width * g.height * 4 ≤ (bytes.size : ℤ) := by
  unfold open_gtx at h
  by_cases h0 : Int.ofNat bytes.size < 40
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  have ob : ∀ {β γ : Type} {x : Option β} {k : β → Option γ} {r : γ}, (x >>= k) = some r → ∃ a, x = some a ∧ k a = some r := by
    intro β γ x k r hx; cases x with
    | none => cases hx
    | some a => exact ⟨a, rfl, hx⟩
  obtain ⟨yo, -, h⟩ := ob h
  obtain ⟨xo, -, h⟩ := ob h
  obtain ⟨ys, -, h⟩ := ob h
  obtain ⟨xs, -, h⟩ := ob h
  obtain ⟨rows, -, h⟩ := ob h
  obtain ⟨cols, -, h⟩ := ob h
  dsimp only at h
  split_ifs at h with c c2
  all_goals (
    obtain ⟨w, hw, h⟩ := ob h
    obtain ⟨hh, hhh, h⟩ := ob h
    obtain ⟨cnt, hc, h⟩ := ob h
    obtain ⟨len, hl, h⟩ := ob h
    obtain ⟨stop, hs, h⟩ := ob h
    rcases ite_eq_iff.mp h with ⟨q, h⟩ | ⟨-, h⟩
    swap
    · obtain ⟨_, e, -⟩ := ob h
      cases e
    obtain ⟨data, -, h⟩ := ob h
    obtain ⟨vals, hv, h⟩ := ob h
    have c1 : 0 < cols ∧ 0 < rows := by
      constructor
      · by_contra x; exact c (Or.inl (Or.inl (Or.inl (Or.inl (by omega)))))
      · by_contra x; exact c (Or.inl (Or.inl (Or.inl (Or.inr (by omega)))))
    have c3 : (0 : ℝ) < xs ∧ (0 : ℝ) < ys := by
      by_contra x
      refine c (Or.inr fun y => x ?_)
      simpa only [num_gt, show (0.0 : ℝ) = 0 by norm_num] using y
    have ew : w = cols := by (try split_ifs at hw) <;> simp [Except.toOption] at hw <;> exact hw.symm
    have eh : hh = rows := by (try split_ifs at hhh) <;> simp [Except.toOption] at hhh <;> exact hhh.symm
    have ec : cnt = w * hh := by unfold Rs.checkedI at hc; split_ifs at hc; cases hc; rfl
    have el : len = cnt * 4 := by unfold Rs.checkedI at hl; split_ifs at hl; cases hl; rfl
    have es : stop = len + 40 := by unfold Rs.checkedI at hs; split_ifs at hs; cases hs; rfl
    have fit : 40 + cnt * 4 ≤ (bytes.size : ℤ) := by have := q.2; simp only [Int.ofNat_eq_natCast] at this; omega
    have cnt0 : 0 ≤ cnt := by rw [ec, ew, eh]; exact mul_nonneg c1.1.le c1.2.le
    have sz : (vals.size : ℤ) = cnt := by
      rw [← Array.forIn_toList] at hv
      have key : ∀ (l : List ℤ) (a r : Array ℝ) (f : ℤ → Array ℝ → Option (ForInStep (Array ℝ))),
          (∀ i a t, f i a = some t → ∃ v, t = .yield (a.push v)) → forIn l a f = some r → r.size = a.size + l.length := by
        intro l
        induction l with
        | nil => intro a r f _ hf; simp at hf; subst hf; simp
        | cons i l ih =>
          intro a r f hstep hf
          rw [List.forIn_cons] at hf
          rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
          obtain ⟨t, ht, hf⟩ := hf
          obtain ⟨v, rfl⟩ := hstep _ _ _ ht
          have := ih _ _ f hstep hf
          simp at this ⊢; omega
      have := key _ _ _ _ (by
        intro i a t ht
        obtain ⟨v, -, ht⟩ := ob ht
        cases ht; exact ⟨v, rfl⟩) hv
      rw [this]
      simp [Rs.rangeI]
      omega
    cases h
    refine ⟨by simp only; rw [sz, ec]; ring, rfl, by simp only; omega, by simp only; omega, rfl, ?_, ?_, ?_, ?_, by simp only; rw [← ec]; exact fit⟩
    · exact mul_pos c3.1 (by simp only [DEG_TO_RAD, num_pi]; norm_num [Real.pi_pos])
    · exact mul_pos c3.2 (by simp only [DEG_TO_RAD, num_pi]; norm_num [Real.pi_pos])
    all_goals simp only [dim, num_ofInt, num_add, num_mul, Int.cast_sub, Int.cast_one])

end ProjModel.Gen.projections.models.grid
