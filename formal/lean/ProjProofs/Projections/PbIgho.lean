import ProjProofs.Reals
import ProjModel.Gen.projections.interrupt.s02

/-! # `igh_o`: the lobes of the oceanic view, the exact round trip of its sinusoidal part, the south pole -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.interrupt

open Real ProjModel.Gen.engine

private theorem z0 : (0.0 : ℝ) = 0 := by norm_num
private theorem z1 : (1.0 : ℝ) = 1 := by norm_num
private theorem z2 : (2.0 : ℝ) = 2 := by norm_num

/-- The twelve lobes `IghO::new` stores: each puts its central meridian at its own longitude, the Mollweide ones carry `dy0` to
the north or to the south, the sinusoidal ones nothing. -/
theorem IghO.pb_new : (IghO.new : IghO ℝ).dy0 = raw_y_gap ∧ (IghO.new : IghO ℝ).zones.size = 12 ∧
    ∀ z ∈ (IghO.new : IghO ℝ).zones, z.x0 = z.lam0 ∧
      (z.moll = false → z.y0 = 0) ∧ (z.moll = true → z.y0 = raw_y_gap ∨ z.y0 = -raw_y_gap) := by
  refine ⟨rfl, rfl, fun z hz => ?_⟩
  unfold IghO.new at hz
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, ?_, ?_⟩ <;> intro h <;>
    first
    | (cases h; done)
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact z0

private theorem loop_ok {ε σ : Type} (n : ℕ) (f : ℕ → σ → Except ε (ForInStep σ)) (h : ∀ a s, ∃ t, f a s = .ok t) (s : σ) :
    ∃ r, forIn [0:n] s f = .ok r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = l
  induction l generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons a l ih =>
    obtain ⟨t, ht⟩ := h a s
    rw [List.forIn_cons, ht]
    cases t with
    | done s' => exact ⟨s', rfl⟩
    | yield s' => exact ih s'

/-- The Mollweide ordinate stays within `√2`. -/
private theorem moll_le (lam phi : ℝ) : |(sphere2.mollweide_forward lam phi).2| ≤ √2 := by
  unfold sphere2.mollweide_forward sphere2.Moll.forward
  simp only [num_sin, num_cos, num_abs, num_sqrt, num_pi, z0, z1, z2, fracPi2_real, sin_pi_div_two, add_halves, sin_pi, add_zero,
    mul_one, div_one]
  have h2 : √(2 * π / π) = √2 := by congr 1; field_simp
  have key : ∀ t : ℝ, |√2 * sin t| ≤ √2 := fun t => by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one t)
  generalize hf : (forIn (m := Except TransformError) [0:Rs.loopFuel] _ _) = L
  obtain ⟨r, hr⟩ : ∃ r, L = .ok r := by
    rw [← hf]
    refine loop_ok _ _ (fun a s => ?_) _
    split_ifs <;> exact ⟨_, rfl⟩
  rw [hr, h2]
  simp only [bind, Except.bind]
  split_ifs <;> simp only [pure, Except.pure, Except.toOption, Option.getD_some] <;> exact key _

private theorem gap_ge : (PHI_B : ℝ) - √2 ≤ raw_y_gap := by
  unfold raw_y_gap
  dsimp only
  linarith [(abs_le.mp (moll_le 0.0 PHI_B)).2]

private theorem covers_ok (lam lo hi : ℝ) (h1 : lo ≤ lam) (h2 : lam ≤ hi) : covers lam lo hi = true := by
  unfold covers EPS
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> norm_num <;> linarith

private theorem sinu (c lam phi : ℝ) (hc : cos phi ≠ 0) :
    zone_forward (lobe false c 0.0) lam phi = ((lam - deg c) * cos phi + deg c, phi) ∧
      zone_inverse (lobe false c 0.0) ((lam - deg c) * cos phi + deg c) phi = .ok (lam, phi) := by
  constructor
  · unfold zone_forward lobe
    simp only [Bool.false_eq_true, ite_false, num_cos, z0, add_zero]
  · unfold zone_inverse lobe
    simp only [Bool.false_eq_true, ite_false, num_cos, z0, sub_zero, add_sub_cancel_right, mul_div_cancel_right₀ _ hc]
    show Except.ok (lam - deg c + deg c, phi) = _
    rw [sub_add_cancel]

/-- `igh_o` is exact on its sinusoidal part, below 40 degrees 44 minutes: the inverse finds the lobe the forward chose. -/
theorem IghO.pb_round_trip_low (lam phi x y : ℝ) (h : |phi| ≤ PHI_B - 1.0e-9) (hl : |lam| ≤ deg 180.0)
    (ok : IghO.forward (IghO.new : IghO ℝ) lam phi = .ok (x, y)) : IghO.inverse IghO.new x y = .ok (lam, phi) := by
  have hB : (0.7 : ℝ) < PHI_B ∧ (PHI_B : ℝ) < 0.72 := by unfold PHI_B DEG; norm_num
  have hph := abs_le.mp h
  have hll := abs_le.mp hl
  have hD : (0 : ℝ) < DEG := by unfold DEG; norm_num
  have hpi := pi_gt_three
  norm_num at hB hph
  have hc : 0 < cos phi := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc1 := cos_le_one phi
  have hgap := gap_ge
  have hdy : (IghO.new : IghO ℝ).dy0 = raw_y_gap := rfl
  have n1 : ¬ (phi > (IghO.new : IghO ℝ).dy0 + √2 + EPS ∨ phi < -((IghO.new : IghO ℝ).dy0 + √2) - EPS) := by
    unfold EPS
    rw [hdy, not_or, not_lt, not_lt]; norm_num; constructor <;> linarith
  have n2 : ¬ phi ≥ PHI_B := by rw [not_le]; linarith
  have n3 : phi ≥ -PHI_B := by linarith
  have mono : ∀ a b : ℝ, a < b → deg a < deg b := fun a b hab => by unfold deg; exact mul_lt_mul_of_pos_right hab hD
  unfold IghO.forward at ok
  simp only [n2, n3, ite_true, ite_false, z0] at ok
  by_cases p0 : phi ≥ 0
  · simp only [p0, ite_true] at ok
    by_cases l1 : lam ≤ deg (-90.0)
    · simp only [l1, ite_true] at ok
      rw [show Rs.idx (IghO.new : IghO ℝ).zones (3) = lobe false (-140.0) 0.0 from rfl, (sinu _ _ _ hc.ne').1] at ok
      cases ok
      have x0 : (lam - deg (-140.0)) * cos phi + deg (-140.0) ≤ deg (-90.0) := by have := mono (-140.0) (-90.0); have := mono (-90.0) (-140.0); norm_num at *; nlinarith
      unfold IghO.inverse
      simp only [num_sqrt, z2, n1, n2, n3, p0, z0, x0, ite_true, ite_false]
      rw [show Rs.idx (IghO.new : IghO ℝ).zones (3) = lobe false (-140.0) 0.0 from rfl, (sinu _ _ _ hc.ne').2]
      exact ite_eq_left (covers_ok lam _ _ (by linarith) (by linarith))
    · have g1 := not_le.mp l1
      by_cases l2 : lam ≥ deg (60.0)
      · simp only [l1, l2, ite_true, ite_false] at ok
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (5) = lobe false (130.0) 0.0 from rfl, (sinu _ _ _ hc.ne').1] at ok
        cases ok
        have x0 : ¬ (lam - deg (130.0)) * cos phi + deg (130.0) ≤ deg (-90.0) := by have := mono (130.0) (-90.0); have := mono (-90.0) (130.0); norm_num at *; nlinarith
        have x1 : (lam - deg (130.0)) * cos phi + deg (130.0) ≥ deg (60.0) := by have := mono (130.0) (60.0); have := mono (60.0) (130.0); norm_num at *; nlinarith
        unfold IghO.inverse
        simp only [num_sqrt, z2, n1, n2, n3, p0, z0, x0, x1, ite_true, ite_false]
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (5) = lobe false (130.0) 0.0 from rfl, (sinu _ _ _ hc.ne').2]
        exact ite_eq_left (covers_ok lam _ _ (by linarith) (by linarith))
      · have g2 := not_le.mp l2
        simp only [l1, l2, ite_false] at ok
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (4) = lobe false (-10.0) 0.0 from rfl, (sinu _ _ _ hc.ne').1] at ok
        cases ok
        have x0 : ¬ (lam - deg (-10.0)) * cos phi + deg (-10.0) ≤ deg (-90.0) := by have := mono (-10.0) (-90.0); have := mono (-90.0) (-10.0); norm_num at *; nlinarith
        have x1 : ¬ (lam - deg (-10.0)) * cos phi + deg (-10.0) ≥ deg (60.0) := by have := mono (-10.0) (60.0); have := mono (60.0) (-10.0); norm_num at *; nlinarith
        unfold IghO.inverse
        simp only [num_sqrt, z2, n1, n2, n3, p0, z0, x0, x1, ite_true, ite_false]
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (4) = lobe false (-10.0) 0.0 from rfl, (sinu _ _ _ hc.ne').2]
        exact ite_eq_left (covers_ok lam _ _ (by linarith) (by linarith))
  · simp only [p0, ite_false] at ok
    by_cases l1 : lam ≤ deg (-60.0)
    · simp only [l1, ite_true] at ok
      rw [show Rs.idx (IghO.new : IghO ℝ).zones (6) = lobe false (-110.0) 0.0 from rfl, (sinu _ _ _ hc.ne').1] at ok
      cases ok
      have x0 : (lam - deg (-110.0)) * cos phi + deg (-110.0) ≤ deg (-60.0) := by have := mono (-110.0) (-60.0); have := mono (-60.0) (-110.0); norm_num at *; nlinarith
      unfold IghO.inverse
      simp only [num_sqrt, z2, n1, n2, n3, p0, z0, x0, ite_true, ite_false]
      rw [show Rs.idx (IghO.new : IghO ℝ).zones (6) = lobe false (-110.0) 0.0 from rfl, (sinu _ _ _ hc.ne').2]
      exact ite_eq_left (covers_ok lam _ _ (by linarith) (by linarith))
    · have g1 := not_le.mp l1
      by_cases l2 : lam ≥ deg (90.0)
      · simp only [l1, l2, ite_true, ite_false] at ok
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (8) = lobe false (150.0) 0.0 from rfl, (sinu _ _ _ hc.ne').1] at ok
        cases ok
        have x0 : ¬ (lam - deg (150.0)) * cos phi + deg (150.0) ≤ deg (-60.0) := by have := mono (150.0) (-60.0); have := mono (-60.0) (150.0); norm_num at *; nlinarith
        have x1 : (lam - deg (150.0)) * cos phi + deg (150.0) ≥ deg (90.0) := by have := mono (150.0) (90.0); have := mono (90.0) (150.0); norm_num at *; nlinarith
        unfold IghO.inverse
        simp only [num_sqrt, z2, n1, n2, n3, p0, z0, x0, x1, ite_true, ite_false]
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (8) = lobe false (150.0) 0.0 from rfl, (sinu _ _ _ hc.ne').2]
        exact ite_eq_left (covers_ok lam _ _ (by linarith) (by linarith))
      · have g2 := not_le.mp l2
        simp only [l1, l2, ite_false] at ok
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (7) = lobe false (20.0) 0.0 from rfl, (sinu _ _ _ hc.ne').1] at ok
        cases ok
        have x0 : ¬ (lam - deg (20.0)) * cos phi + deg (20.0) ≤ deg (-60.0) := by have := mono (20.0) (-60.0); have := mono (-60.0) (20.0); norm_num at *; nlinarith
        have x1 : ¬ (lam - deg (20.0)) * cos phi + deg (20.0) ≥ deg (90.0) := by have := mono (20.0) (90.0); have := mono (90.0) (20.0); norm_num at *; nlinarith
        unfold IghO.inverse
        simp only [num_sqrt, z2, n1, n2, n3, p0, z0, x0, x1, ite_true, ite_false]
        rw [show Rs.idx (IghO.new : IghO ℝ).zones (7) = lobe false (20.0) 0.0 from rfl, (sinu _ _ _ hc.ne').2]
        exact ite_eq_left (covers_ok lam _ _ (by linarith) (by linarith))

end ProjModel.Gen.projections.interrupt
