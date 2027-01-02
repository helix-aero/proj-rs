import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.projections.interrupted.s01
import ProjModel.Gen.projections.interrupt.s02
import ProjModel.Gen.projections.ob_tran.s01

/-! # Gore counts, lobe seams and the arcsines of `ob_tran` -/

namespace ProjModel.Gen.projections

open Real LemmasB

set_option linter.all false

/-- `+gores=N` is accepted exactly for `0 ≤ N` with `⌊N⌋ ≤ 10^6`, and gives `⌊N⌋` gores. -/
theorem interrupted.equal_gore_count_iff (v : ℝ) (n : Int) :
    interrupted.equal_gore_count v = .ok n ↔ 0 ≤ v ∧ ⌊v⌋ ≤ 1000000 ∧ n = ⌊v⌋ := by
  unfold interrupted.equal_gore_count
  num_goal
  have mil : (1000000.0 : ℝ) = 1000000 := by norm_num
  have zero : (0.0 : ℝ) = 0 := by norm_num
  rw [mil]
  by_cases h0 : v < 0
  · simp only [not_true_eq_false, false_or, zero, if_pos h0]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; exact absurd h (not_le.2 h0)
  have h0' := not_lt.1 h0
  have tr : (Num.trunc v : ℝ) = ⌊v⌋ := by
    show (if 0 ≤ v then (⌊v⌋ : ℝ) else (⌈v⌉ : ℝ)) = _
    rw [if_pos h0']
  have f0 : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0'
  simp only [not_true_eq_false, false_or, zero, if_neg h0, tr]
  by_cases h1 : ⌊v⌋ ≤ 1000000
  · have h1' : ¬ (1000000 : ℝ) < ⌊v⌋ := by exact_mod_cast not_lt.2 h1
    have sat : Rs.satInt 0 (2 ^ 64 - 1) (⌊v⌋ : ℝ) = ⌊v⌋ := by
      have ht : Num.toInt (⌊v⌋ : ℝ) = ⌊v⌋ := by
        show (if (0 : ℝ) ≤ ⌊v⌋ then ⌊(⌊v⌋ : ℝ)⌋ else ⌈(⌊v⌋ : ℝ)⌉) = _
        rw [if_pos (by exact_mod_cast f0), Int.floor_intCast]
      unfold Rs.satInt
      simp only [ht]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [if_neg h1', sat]
    constructor
    · intro h; cases h; exact ⟨h0', h1, rfl⟩
    · rintro ⟨-, -, rfl⟩; rfl
  · have h1' : (1000000 : ℝ) < ⌊v⌋ := by exact_mod_cast not_le.1 h1
    rw [if_pos h1']
    constructor
    · intro h; cases h
    · rintro ⟨-, h, -⟩; exact absurd h h1

/-- `shift_to` moves one lobe so that both sides of the seam agree: afterwards the point `(lam, phi_from)` of the moved
lobe has the abscissa of the point `(lam, phi_onto)` of the lobe it is glued to. -/
theorem interrupt.shift_to_glues (zones : Array (interrupt.Zone ℝ)) (i j : ℕ) (hi : i < zones.size)
    (hj : j < zones.size) (hij : i ≠ j) (lam pf po : ℝ) :
    (interrupt.zone_forward (Rs.idx (interrupt.shift_to zones i j lam pf po) i) lam pf).1 =
      (interrupt.zone_forward (Rs.idx (interrupt.shift_to zones i j lam pf po) j) lam po).1 := by
  have shift : ∀ (z : interrupt.Zone ℝ) (d p : ℝ),
      (interrupt.zone_forward ({ z with x0 := z.x0 + d } : interrupt.Zone ℝ) lam p).1 =
        (interrupt.zone_forward z lam p).1 + d := by
    intro z d p
    unfold interrupt.zone_forward
    dsimp only
    split <;> exact (add_assoc _ _ _).symm
  have res : interrupt.shift_to zones i j lam pf po =
      Rs.setIdx zones i { Rs.idx zones i with x0 := (Rs.idx zones i).x0 +
        ((interrupt.zone_forward (Rs.idx zones j) lam po).1 - (interrupt.zone_forward (Rs.idx zones i) lam pf).1) } := rfl
  have get : ∀ (w : interrupt.Zone ℝ), Rs.idx (Rs.setIdx zones i w) i = w ∧
      Rs.idx (Rs.setIdx zones i w) j = Rs.idx zones j := by
    intro w
    unfold Rs.idx Rs.setIdx
    simp [hi, hj, hij, Array.getD_eq_getD_getElem?]
  rw [res, (get _).1, (get _).2, shift]
  ring

/-- `asin` of `ob_tran` refuses exactly the values beyond the tolerance. -/
theorem ob_tran.asin_checked_refusal (v : ℝ) :
    ob_tran.asin_checked v = .error engine.TransformError.OutsideDomain ↔ 1.00000000000001 < |v| := by
  unfold ob_tran.asin_checked ob_tran.ONE_TOL
  num_goal
  by_cases h : 1.00000000000001 < |v|
  · have h1 : (1 : ℝ) ≤ |v| := le_trans (by norm_num) h.le
    have one : (1.0 : ℝ) = 1 := by norm_num
    simp only [one, if_pos h1, if_pos h, iff_true_intro h, iff_true, if_true]
  · simp only [if_neg h, iff_false_intro h, iff_false]
    split <;> intro k <;> cases k

/-- The clamp before `asin_clamped` makes it total: `+o_alpha` cannot fail at this arcsine, and the pole latitude is
the arcsine of the clamped value. -/
theorem ob_tran.asin_clamped_of_clamp (v : ℝ) :
    ob_tran.asin_clamped (Rs.clampF v (-1.0 : ℝ) 1.0) = .ok (arcsin (Rs.clampF v (-1) 1)) := by
  have m1 : (-1.0 : ℝ) = -1 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  rw [m1, one]
  have h : |Rs.clampF v (-1 : ℝ) 1| ≤ 1 := LotA.abs_clampF_le v zero_le_one
  generalize Rs.clampF v (-1 : ℝ) 1 = w at h ⊢
  have tol : ¬ (1.00000000000001 : ℝ) < |w| := not_lt.2 (le_trans h (by norm_num))
  have key : ob_tran.asin_checked w = .ok (arcsin w) := by
    unfold ob_tran.asin_checked ob_tran.ONE_TOL
    num_goal
    by_cases h1 : (1 : ℝ) ≤ |w|
    · have e : |w| = 1 := le_antisymm h h1
      rw [if_pos h1, if_neg tol]
      rcases (abs_eq zero_le_one).1 e with rfl | rfl
      · rw [if_neg (by norm_num : ¬ (1 : ℝ) < 0), arcsin_one]
      · rw [if_pos (by norm_num : (-1 : ℝ) < 0), arcsin_neg_one]
    · rw [if_neg h1]
  unfold ob_tran.asin_clamped
  rw [key]
  rfl

/-- `atan2_small` of `ob_tran` is 0 near the origin, and elsewhere an angle in `(-π, π]`. -/
theorem ob_tran.atan2_small_range (y x : ℝ) : -π < ob_tran.atan2_small y x ∧ ob_tran.atan2_small y x ≤ π := by
  unfold ob_tran.atan2_small
  num_goal
  split
  · exact ⟨by linarith [pi_pos], pi_pos.le⟩
  · exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

end ProjModel.Gen.projections

namespace ProjModel.Gen.projections

/-- A list of gores that the port accepts is never empty, so the lobes always have at least one gore. -/
theorem interrupted.gore_sizes_nonempty (params : engine.Params) (sizes : Array ℝ)
    (ok : interrupted.gore_sizes params = .ok sizes) : sizes.isEmpty = false := by
  unfold interrupted.gore_sizes at ok
  by_contra h
  rw [Bool.not_eq_false] at h
  revert ok
  have key : ∀ (s : Array ℝ), (if s.isEmpty = true then
      (Except.error (engine.CreateError.IllegalValue "gores") : Except engine.CreateError (Array ℝ))
      else .ok s) = .ok sizes → False := by
    intro s e
    split at e
    · cases e
    · cases e; contradiction
  intro ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | (cases ok; done) | (cases ok; simp_all)

end ProjModel.Gen.projections
