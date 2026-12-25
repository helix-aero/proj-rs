import ProjProofs.LemmasA
import ProjModel.Gen.projections.interrupt.s02

/-! # `interrupt`: `igh`, `igh_o`, `imoll`, `imoll_o` -/

namespace ProjModel.Gen.projections.interrupt

open Real ProjModel.LotA

/-- The lobe that is chosen is one of the twelve. -/
theorem Igh.pick_forward_range (lam phi : ℝ) : 0 ≤ Igh.pick_forward lam phi ∧ Igh.pick_forward lam phi < 12 := by
  unfold Igh.pick_forward
  simp only []
  split_ifs <;> norm_num

theorem Igh.zones_size : (Igh.new : Igh ℝ).zones.size = 12 := rfl

/-- A sinusoidal lobe is undone exactly, wherever its centre is. -/
theorem zone_round_trip (z : Zone ℝ) (lam phi : ℝ) (hz : z.moll = false) (hc : cos phi ≠ 0) :
    zone_inverse z (zone_forward z lam phi).1 (zone_forward z lam phi).2 = .ok (lam, phi) := by
  unfold zone_inverse zone_forward
  simp only [hz, Bool.false_eq_true, ite_false, num_cos, add_sub_cancel_right, pure_ok]
  congr 2; field_simp; ring

theorem covers_iff (lam lo hi : ℝ) : covers lam lo hi = true ↔ lo - 1.0e-10 ≤ lam ∧ lam ≤ hi + 1.0e-10 := by
  unfold covers EPS
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]

theorem raw_y_gap_ge : (PHI_B : ℝ) - √2 ≤ raw_y_gap := by
  unfold raw_y_gap sphere2.mollweide_forward sphere2.Moll.forward
  simp only [num_sin, num_cos, num_abs, num_sqrt, num_pi, lit0, lit1, lit2, fracPi2_real, pure_ok, sin_pi_div_two, add_halves, sin_pi, add_zero, mul_one, div_one]
  obtain ⟨r, hr, -, -⟩ := guard_loop (ε := Gen.engine.TransformError)
    (fun z => (z + sin z - π * sin PHI_B) / (1 + cos z)) (tol := 1.0e-7)
    (n := 30) (z0 := PHI_B) (fun a s => rfl) (by norm_num) (by norm_num) (I := Set.univ) trivial (fun _ _ => trivial)
  rw [hr]
  have h2 : √(2 * π / π) = √2 := by congr 1; field_simp
  have key : ∀ t : ℝ, √2 * sin t ≤ √2 := fun t => mul_le_of_le_one_right (sqrt_nonneg _) (sin_le_one t)
  simp only [ok_bind, h2]
  split <;> (simp only [Except.toOption, Option.getD_some]; linarith [key (if r.1 < 0 then -(π / 2) else π / 2), key (r.1 * 0.5)])

theorem lobe_side {lam c d k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : (c < d → lam ≤ d → (lam - c) * k + c ≤ d) ∧
    (d < c → d < lam → d < (lam - c) * k + c) := by
  constructor
  · intro h1 h2; nlinarith
  · intro h1 h2; nlinarith

theorem sinu_forward (c lam phi : ℝ) :
    zone_forward (lobe false c 0.0) lam phi = ((lam - deg c) * cos phi + deg c, phi) := by
  unfold zone_forward lobe
  simp only [Bool.false_eq_true, ite_false, num_cos, lit0, add_zero]

theorem sinu_inverse (c lam phi : ℝ) (hc : cos phi ≠ 0) :
    zone_inverse (lobe false c 0.0) ((lam - deg c) * cos phi + deg c) phi = .ok (lam, phi) := by
  have := zone_round_trip (lobe false c 0.0) lam phi rfl hc
  rwa [sinu_forward] at this

/-- `igh` is exact on its sinusoidal part, below 40 degrees 44 minutes: the inverse finds the lobe the forward chose. -/
theorem Igh.round_trip_low (lam phi x y : ℝ) (h : |phi| ≤ PHI_B - 1.0e-9) (hl : |lam| ≤ deg 180.0)
    (ok : Igh.forward (Igh.new : Igh ℝ) lam phi = .ok (x, y)) : Igh.inverse Igh.new x y = .ok (lam, phi) := by
  have hB : (0.7 : ℝ) < PHI_B ∧ (PHI_B : ℝ) < 0.72 := by unfold PHI_B DEG; norm_num
  have hph := abs_le.mp h
  have hll := abs_le.mp hl
  have hD : (0 : ℝ) < DEG := by unfold DEG; norm_num
  have hpi := pi_gt_three
  norm_num at hB hph
  have hc : 0 < cos phi := cos_pos_of_abs (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hc1 := cos_le_one phi
  have hgap := raw_y_gap_ge
  have hdy : (Igh.new : Igh ℝ).dy0 = raw_y_gap := rfl
  have n1 : ¬ (phi > (Igh.new : Igh ℝ).dy0 + √2 + 1.0e-10 ∨ phi < -((Igh.new : Igh ℝ).dy0 + √2) + 1.0e-10) := by
    rw [hdy, not_or, not_lt, not_lt]; norm_num; constructor <;> linarith
  have n2 : ¬ phi ≥ PHI_B := by rw [not_le]; linarith
  have n3 : phi ≥ -PHI_B := by linarith
  have side := fun c d : ℝ => lobe_side (lam := lam) (c := deg c) (d := deg d) hc hc1
  have hneg : ∀ v : ℝ, -(deg v) = deg (-v) := fun v => by unfold deg; ring
  have mono : ∀ a b : ℝ, a < b → deg a < deg b := fun a b hab => by unfold deg; exact mul_lt_mul_of_pos_right hab hD
  unfold Igh.forward Igh.pick_forward at ok
  simp only [n2, n3, ite_true, ite_false, lit0] at ok
  rw [hneg] at hll
  by_cases p0 : phi ≥ 0
  · simp only [p0, ite_true] at ok
    by_cases l1 : lam > deg (-40.0)
    · have l2 := le_of_lt l1
      simp only [l1, decide_true, ite_true] at ok
      rw [show Rs.idx (Igh.new : Igh ℝ).zones (2 + 1) = lobe false (30.0) 0.0 from rfl, sinu_forward] at ok
      cases ok
      have hx := (side (30.0) (-40.0)).2 (mono _ _ (by norm_num)) l1
      unfold Igh.inverse EPS
      simp only [num_sqrt, lit2, n1, n2, n3, p0, hneg, gt_iff_lt, hx, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, lit0]
      rw [show Rs.idx (Igh.new : Igh ℝ).zones (2 + 1) = lobe false (30.0) 0.0 from rfl, sinu_inverse _ _ _ hc.ne', ok_bind]
      exact ite_eq_left ((covers_iff lam (deg (-40.0)) (deg (180.0))).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)
    · have l2 := not_lt.mp l1
      simp only [l1, decide_false, Bool.false_eq_true, ite_false] at ok
      rw [show Rs.idx (Igh.new : Igh ℝ).zones (2 + 0) = lobe false (-100.0) 0.0 from rfl, sinu_forward] at ok
      cases ok
      have hx := not_lt.mpr ((side (-100.0) (-40.0)).1 (mono _ _ (by norm_num)) l2)
      unfold Igh.inverse EPS
      simp only [num_sqrt, lit2, n1, n2, n3, p0, hneg, gt_iff_lt, hx, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, lit0]
      rw [show Rs.idx (Igh.new : Igh ℝ).zones (2 + 0) = lobe false (-100.0) 0.0 from rfl, sinu_inverse _ _ _ hc.ne', ok_bind]
      exact ite_eq_left ((covers_iff lam (deg (-180.0)) (deg (-40.0))).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)
  · simp only [p0, ite_false] at ok
    by_cases l1 : lam ≤ deg (-100.0)
    · simp only [l1, ite_true] at ok
      rw [show Rs.idx (Igh.new : Igh ℝ).zones (4) = lobe false (-160.0) 0.0 from rfl, sinu_forward] at ok
      cases ok
      have hx := (side (-160.0) (-100.0)).1 (mono _ _ (by norm_num)) l1
      unfold Igh.inverse EPS
      simp only [num_sqrt, lit2, n1, n2, n3, p0, hneg, gt_iff_lt, hx, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, lit0]
      rw [show Rs.idx (Igh.new : Igh ℝ).zones (4) = lobe false (-160.0) 0.0 from rfl, sinu_inverse _ _ _ hc.ne', ok_bind]
      exact ite_eq_left ((covers_iff lam (deg (-180.0)) (deg (-100.0))).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)
    · have g1 := not_le.mp l1
      by_cases l2 : lam ≤ deg (-20.0)
      · simp only [l1, l2, ite_true, ite_false] at ok
        rw [show Rs.idx (Igh.new : Igh ℝ).zones (5) = lobe false (-60.0) 0.0 from rfl, sinu_forward] at ok
        cases ok
        have hx := not_le.mpr ((side (-60.0) (-100.0)).2 (mono _ _ (by norm_num)) g1)
        have hx2 := (side (-60.0) (-20.0)).1 (mono _ _ (by norm_num)) l2
        unfold Igh.inverse EPS
        simp only [num_sqrt, lit2, n1, n2, n3, p0, hneg, gt_iff_lt, hx, hx2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, lit0]
        rw [show Rs.idx (Igh.new : Igh ℝ).zones (5) = lobe false (-60.0) 0.0 from rfl, sinu_inverse _ _ _ hc.ne', ok_bind]
        exact ite_eq_left ((covers_iff lam (deg (-100.0)) (deg (-20.0))).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)
      · have g2 := not_le.mp l2
        by_cases l3 : lam ≤ deg 80.0
        · simp only [l1, l2, l3, ite_true, ite_false] at ok
          rw [show Rs.idx (Igh.new : Igh ℝ).zones (6) = lobe false (20.0) 0.0 from rfl, sinu_forward] at ok
          cases ok
          have hx := not_le.mpr ((side (20.0) (-100.0)).2 (mono _ _ (by norm_num)) g1)
          have hx2 := not_le.mpr ((side (20.0) (-20.0)).2 (mono _ _ (by norm_num)) g2)
          have hx3 := (side (20.0) (80.0)).1 (mono _ _ (by norm_num)) l3
          unfold Igh.inverse EPS
          simp only [num_sqrt, lit2, n1, n2, n3, p0, hneg, gt_iff_lt, hx, hx2, hx3, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, lit0]
          rw [show Rs.idx (Igh.new : Igh ℝ).zones (6) = lobe false (20.0) 0.0 from rfl, sinu_inverse _ _ _ hc.ne', ok_bind]
          exact ite_eq_left ((covers_iff lam (deg (-20.0)) (deg (80.0))).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)
        · have g3 := not_le.mp l3
          simp only [l1, l2, l3, ite_false] at ok
          rw [show Rs.idx (Igh.new : Igh ℝ).zones (7) = lobe false (140.0) 0.0 from rfl, sinu_forward] at ok
          cases ok
          have hx := not_le.mpr ((side (140.0) (-100.0)).2 (mono _ _ (by norm_num)) g1)
          have hx2 := not_le.mpr ((side (140.0) (-20.0)).2 (mono _ _ (by norm_num)) g2)
          have hx3 := not_le.mpr ((side (140.0) (80.0)).2 (mono _ _ (by norm_num)) g3)
          unfold Igh.inverse EPS
          simp only [num_sqrt, lit2, n1, n2, n3, p0, hneg, gt_iff_lt, hx, hx2, hx3, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, lit0]
          rw [show Rs.idx (Igh.new : Igh ℝ).zones (7) = lobe false (140.0) 0.0 from rfl, sinu_inverse _ _ _ hc.ne', ok_bind]
          exact ite_eq_left ((covers_iff lam (deg (80.0)) (deg (180.0))).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)

end ProjModel.Gen.projections.interrupt
