import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.s09
import ProjModel.Gen.projections.hourglass.s02
import ProjModel.Gen.projections.qsc.s02

/-! # Files of the models, and what `hourglass` and `qsc` are built from -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections

open LotC

/-- The bytes of a model file are those of the path when the name is found, else those of the network, and never more than 100 MiB. -/
theorem n7_read_resource (name : String) (bytes : Array ℤ) (h : models.read_resource (α := ℝ) name = .ok bytes) :
    (bytes.size : ℤ) ≤ 104857600 ∧ ((∃ path, models.resolve (α := ℝ) name = .ok path ∧ Gen.network.read_file (α := ℝ) path = .ok bytes) ∨
      ((∀ path, models.resolve (α := ℝ) name ≠ .ok path) ∧ Gen.network.fetch_missing (α := ℝ) name = some bytes)) := by
  have fin : ∀ b : Array ℤ, (if Int.ofNat b.size > 100 * 1024 * 1024 then .error (Gen.engine.CreateError.IllegalValue "file") else .ok b) =
      (.ok bytes : Except Gen.engine.CreateError (Array ℤ)) → (bytes.size : ℤ) ≤ 104857600 ∧ b = bytes := by
    intro b h
    split_ifs at h with c
    · cases h
      exact ⟨by simp only [Int.ofNat_eq_natCast, not_lt, gt_iff_lt] at c; omega, rfl⟩
  unfold models.read_resource at h
  cases r : models.resolve (α := ℝ) name with
  | ok path =>
    rw [r] at h
    obtain ⟨b, h1, h⟩ := bind_eq_ok h
    obtain ⟨h2, rfl⟩ := fin b h
    refine ⟨h2, Or.inl ⟨path, rfl, ?_⟩⟩
    revert h1; cases Gen.network.read_file (α := ℝ) path <;> intro h1 <;> cases h1; rfl
  | error e =>
    rw [r] at h
    obtain ⟨b, h1, h⟩ := bind_eq_ok h
    obtain ⟨h2, rfl⟩ := fin b h
    refine ⟨h2, Or.inr ⟨fun path c => (by cases c), ?_⟩⟩
    revert h1; cases Gen.network.fetch_missing (α := ℝ) name <;> intro h1 <;> cases h1; rfl

/-- The cube of `qsc`: the face is the top or the bottom one exactly when the centre is at 67.5° of latitude or more, else the one of the
four sides whose middle is within 45° of the longitude of the centre. -/
theorem n7_qsc_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (h : qsc.build "qsc" params frame = .ok (some step)) :
    ∃ q : qsc.Qsc ℝ, step = Gen.engine.classic_step frame (qsc.Qsc.toKernel q) ∧ (q.ellipsoidal = true ↔ Gen.ellipsoid.Ellipsoid.es' frame.earth ≠ 0) ∧
      (q.face = .Top ↔ 3 * Real.pi / 8 ≤ frame.phi0) ∧ (q.face = .Bottom ↔ frame.phi0 ≤ -(3 * Real.pi / 8)) ∧
      (q.face = .Front → |frame.lam0| ≤ Real.pi / 4) ∧ (q.face = .Right → Real.pi / 4 < frame.lam0 ∧ frame.lam0 ≤ 3 * Real.pi / 4) ∧
      (q.face = .Left → -(3 * Real.pi / 4) ≤ frame.lam0 ∧ frame.lam0 < -(Real.pi / 4)) ∧ (q.face = .Back → 3 * Real.pi / 4 < |frame.lam0|) := by
  have pos := Real.pi_pos
  have q4 : (Rs.fracPi4 : ℝ) = Real.pi / 4 := by unfold Rs.fracPi4; simp only [num_pi, num_ofScientific]; norm_num
  unfold qsc.build at h
  rw [ite_eq_right (by simp)] at h
  cases h
  refine ⟨_, rfl, by simp only [num_eq, decide_eq_true_eq]; norm_num, ?_⟩
  simp only [fracPi2_real, q4, num_abs]
  norm_num only
  split_ifs with c1 c2 c3 c4 c5 <;> simp only [reduceCtorEq, false_iff, true_iff, false_implies, true_implies, not_le, and_true, true_and, ge_iff_le, not_lt, abs_le] at * <;>
    (try rcases c3 with ⟨_, _⟩) <;> (try rcases c4 with ⟨_, _⟩) <;> (try refine ⟨?_, ?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
    first
      | linarith
      | (by_contra k; apply c3; constructor <;> linarith)
      | (by_contra k; rw [not_lt, abs_le] at k; apply c4; constructor <;> linarith [k.1, k.2])

end ProjModel.Gen.projections
