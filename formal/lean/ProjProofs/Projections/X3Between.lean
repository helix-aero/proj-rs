import ProjProofs.LemmasB
import ProjModel.Gen.projections.eqdc.s02

/-! # `eqdc`: shorter between the standard parallels, longer outside -/

namespace ProjModel.X3Between

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-- The line through the points of the cosine at `p` and `q`, taken at `x`. -/
def chord (p q x : ℝ) : ℝ := (cos p * (q - x) + cos q * (x - p)) / (q - p)

theorem x3_w_swap (p q x : ℝ) : chord p q x = chord q p x := by
  unfold chord
  rw [← neg_div_neg_eq]; congr 1 <;> ring

theorem x3_w_chord {p q x : ℝ} (h : p < q) (hp : -(π / 2) ≤ p) (hq : q ≤ π / 2) (hx : -(π / 2) ≤ x) (hx' : x ≤ π / 2) :
    (p < x ∧ x < q → chord p q x < cos x ∧ 0 ≤ chord p q x) ∧ (x < p ∨ q < x → cos x < chord p q x) := by
  have conc := strictConcaveOn_cos_Icc
  have w : 0 < q - p := by linarith
  have mp : p ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨hp, by linarith⟩
  have mq : q ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, hq⟩
  have mx : x ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨hx, hx'⟩
  unfold chord
  refine ⟨fun ⟨a, b⟩ => ⟨?_, ?_⟩, fun o => ?_⟩
  · have k := conc.slope_anti_adjacent mp mq a b
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at k
    rw [div_lt_iff₀ w]
    linarith
  · have c1 := cos_nonneg_of_mem_Icc mp
    have c2 := cos_nonneg_of_mem_Icc mq
    exact div_nonneg (add_nonneg (mul_nonneg c1 (by linarith)) (mul_nonneg c2 (by linarith))) w.le
  · rw [lt_div_iff₀ w]
    rcases o with o | o
    · have k := conc.slope_anti_adjacent mx mq o h
      rw [div_lt_div_iff₀ (by linarith) (by linarith)] at k
      linarith
    · have k := conc.slope_anti_adjacent mp mx h o
      rw [div_lt_div_iff₀ (by linarith) (by linarith)] at k
      linarith

/-- `eqdc` on the sphere, built from two standard parallels `1e-10` radian or more apart: at every longitude, a place that moves
along its parallel is drawn more slowly than it moves strictly between the standard parallels, and faster than it moves
outside them. -/
theorem x3_eqdc_between_the_parallels (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (h0 : frame.earth.es = 0) (l1 l2 : Option ℝ)
    (r1 : Gen.engine.Params.radians params "lat_1" = .ok l1) (r2 : Gen.engine.Params.radians params "lat_2" = .ok l2)
    (apart : 1.0e-10 ≤ |l1.getD 0 - l2.getD 0|) (hb : eqdc.build params frame = .ok step) :
    ∃ o : eqdc.Eqdc ℝ, step = Gen.engine.classic_step frame o.toKernel ∧ ∀ phi, |phi| ≤ π / 2 →
      ∃ X : ℝ → ℝ × ℝ, (∀ lam, o.forward lam phi = .ok (X lam)) ∧ ∀ lam, ∃ v : ℝ × ℝ, HasDerivAt X v lam ∧
        (min (l1.getD 0) (l2.getD 0) < phi ∧ phi < max (l1.getD 0) (l2.getD 0) → √(v.1 ^ 2 + v.2 ^ 2) < cos phi) ∧
        (phi < min (l1.getD 0) (l2.getD 0) ∨ max (l1.getD 0) (l2.getD 0) < phi → cos phi < √(v.1 ^ 2 + v.2 ^ 2)) := by
  unfold eqdc.build at hb
  simp only [r1, r2, eqdc.EPS10, Gen.ellipsoid.Ellipsoid.es', h0] at hb
  num_at hb
  generalize l1.getD 0 = p1 at *
  generalize l2.getD 0 = p2 at *
  simp only [lt_irrefl, decide_false, Bool.false_eq_true, ite_false, apart, decide_true, ite_true] at hb
  split at hb
  · cases hb
  rename_i c1
  split at hb
  · cases hb
  rename_i c2
  split at hb
  · cases hb
  split at hb
  · cases hb
  rename_i c5
  simp only [Except.ok.injEq] at hb
  have b1 := abs_le.mp (not_lt.mp c1)
  have b2 := abs_le.mp (not_lt.mp c2)
  have ne : p1 ≠ p2 := by
    intro e; rw [e, sub_self, abs_zero] at apart; norm_num at apart
  refine ⟨_, hb.symm, fun phi hphi => ?_⟩
  obtain ⟨x0, x1⟩ := abs_le.mp hphi
  obtain ⟨w, hw⟩ : ∃ w, w = (cos p1 - cos p2) / (p2 - p1) := ⟨_, rfl⟩
  rw [← hw] at c5
  obtain ⟨r, hr⟩ : ∃ r, r = p1 + cos p1 / w - phi := ⟨_, rfl⟩
  have rw' : r * w = chord p1 p2 phi := by
    have d : p2 - p1 ≠ 0 := sub_ne_zero.mpr ne.symm
    rw [hr, show (p1 + cos p1 / w - phi) * w = (p1 - phi) * w + cos p1 / w * w by ring, div_mul_cancel₀ _ c5, hw]
    unfold chord; field_simp; ring
  have arc (y0 lam : ℝ) : HasDerivAt (fun l => (r * sin (l * w), y0 - r * cos (l * w))) (r * (cos (lam * w) * w), r * (sin (lam * w) * w)) lam := by
    have h : HasDerivAt (fun l : ℝ => l * w) w lam := by simpa using (hasDerivAt_id lam).mul_const w
    exact (h.sin.const_mul r).prodMk (((h.cos.const_mul r).const_sub y0).congr_deriv (by ring))
  refine ⟨fun l => (r * sin (l * w), (p1 + cos p1 / w - frame.phi0) - r * cos (l * w)), fun lam => ?_, fun lam => ⟨_, arc _ lam, ?_⟩⟩
  · unfold eqdc.Eqdc.forward
    num_goal
    rw [hr, hw]
  · have sp : √((r * (cos (lam * w) * w)) ^ 2 + (r * (sin (lam * w) * w)) ^ 2) = |chord p1 p2 phi| := by
      rw [show (r * (cos (lam * w) * w)) ^ 2 + (r * (sin (lam * w) * w)) ^ 2 = (r * w) ^ 2 by
        linear_combination (r * w) ^ 2 * sin_sq_add_cos_sq (lam * w), sqrt_sq_eq_abs, rw']
    simp only
    rw [sp]
    rcases lt_or_gt_of_ne ne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      obtain ⟨a, b⟩ := x3_w_chord h b1.1 b2.2 x0 x1
      exact ⟨fun i => by rw [abs_of_nonneg (a i).2]; exact (a i).1, fun i => (b i).trans_le (le_abs_self _)⟩
    · rw [min_eq_right h.le, max_eq_left h.le, x3_w_swap]
      obtain ⟨a, b⟩ := x3_w_chord h b2.1 b1.2 x0 x1
      exact ⟨fun i => by rw [abs_of_nonneg (a i).2]; exact (a i).1, fun i => (b i).trans_le (le_abs_self _)⟩

end

end ProjModel.X3Between
