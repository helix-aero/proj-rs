import ProjProofs.Reals
import ProjModel.Gen.projections.bipc.s01
import ProjModel.Gen.projections.nzmg.s01

/-!
# `bipc` with `+ns`, and the frame around the series of `nzmg`
-/

namespace ProjModel.PaBipc

open Real

section ops
variable (a b : ℝ)
theorem nadd : @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b = a + b := rfl
theorem nsub : @HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b = a - b := rfl
theorem nmul : @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b = a * b := rfl
theorem ndiv : @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b = a / b := rfl
theorem nneg : @Neg.neg ℝ Num.toNeg a = -a := rfl
theorem nlt : @LT.lt ℝ Num.toLT a b = (a < b) := rfl
theorem nle : @LE.le ℝ Num.toLE a b = (a ≤ b) := rfl
theorem ngt : @GT.gt ℝ Num.toLT a b = (b < a) := rfl
theorem nge : @GE.ge ℝ Num.toLE a b = (b ≤ a) := rfl
theorem lit0 : (0.0 : ℝ) = 0 := by norm_num
theorem lit1 : (1.0 : ℝ) = 1 := by norm_num
theorem lit2 : (2.0 : ℝ) = 2 := by norm_num
theorem lit05 : (0.5 : ℝ) = 1 / 2 := by norm_num
end ops

theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- Reads the generated term over `ℝ`. -/
macro "pa_bipc" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


end ProjModel.PaBipc

namespace ProjModel.Gen.projections.bipc

open Real PaBipc

/-- `+ns` turns the oblique drawing by one fixed angle: same places refused, each point rotated. -/
theorem Bipc.forward_pa_ns (lam phi : ℝ) :
    Bipc.forward ⟨true⟩ lam phi = (Bipc.forward ⟨false⟩ lam phi).map fun p =>
      (-p.1 * C_AZC - p.2 * S_AZC, -p.2 * C_AZC + p.1 * S_AZC) := by
  unfold Bipc.forward
  simp only [ite_true, Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]
  generalize Num.cos phi = c1
  generalize Num.sin phi = c2
  generalize decide ((_ : ℝ) > AZ_BA) = tag
  generalize decide ((_ : ℝ) < EPS) = pole
  cases tag <;> cases pole <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true]
  all_goals
    generalize clamp_acos (α := ℝ) _ = z
    rcases z with e | z
    · rfl
    simp only
    by_cases h1 : z < 0.0
    · simp only [h1, ite_true]; rfl
    simp only [h1, ite_false]
    by_cases h2 : 0.5 * (R104 - z) < 0.0
    · simp only [h2, ite_true]; rfl
    simp only [h2, ite_false]
    generalize clamp_acos (α := ℝ) _ = w
    rcases w with e | w
    · rfl
    simp only
    split <;> first | rfl | (split <;> rfl)

/-- The turn of `+ns` keeps distances to 1 part in 10^19, and the turn back of the inverse undoes it as exactly. -/
theorem pa_ns_turn (x y : ℝ) :
    let u := -x * C_AZC - y * S_AZC
    let v := -y * C_AZC + x * S_AZC
    x * (C_AZC ^ 2 + S_AZC ^ 2) = -u * C_AZC + v * S_AZC ∧ y * (C_AZC ^ 2 + S_AZC ^ 2) = -v * C_AZC - u * S_AZC ∧
      |(C_AZC : ℝ) ^ 2 + S_AZC ^ 2 - 1| < 1e-19 := by
  refine ⟨by ring, by ring, ?_⟩
  unfold C_AZC S_AZC
  rw [abs_lt]
  constructor <;> norm_num

end ProjModel.Gen.projections.bipc

namespace ProjModel.Gen.projections.nzmg

open Real PaBipc

/-- The origin of `nzmg` goes to (0, 0) before the false origin is added. -/
theorem Nzmg.pa_origin (p : Nzmg ℝ) : Nzmg.unit_forward p 0 p.phi0 = .ok (0, 0) := by
  unfold Nzmg.unit_forward
  have h : horner (0 : ℝ) TPSI = 0 := by
    unfold horner
    pa_bipc
    simp only [Id.run, mul_zero]
  have z : zpoly1 (⟨0, 0⟩ : Complex ℝ) BF = ⟨0, 0⟩ := by
    unfold zpoly1
    pa_bipc
    simp only [Id.run, zero_mul, sub_zero, add_zero]
  pa_bipc
  rw [sub_self, zero_mul, h, z]

/-- What the forward of `nzmg` draws, the inverse hands to its series as the very point the forward series gave, and the
height comes back, when the unit factors are inverse of each other. -/
theorem Nzmg.pa_frame (p : Nzmg ℝ) (c out : engine.Coord ℝ) (hm : p.frame.to_meter * p.frame.fr_meter = 1)
    (hv : p.frame.vto_meter * p.frame.vfr_meter = 1) (ok : Nzmg.forward p c = .ok out) :
    ∃ lam phi x y, geographic p.frame c.x c.y p.lam0 = .ok (lam, phi) ∧ Nzmg.unit_forward p lam phi = .ok (x, y) ∧
      (∀ e, Nzmg.unit_inverse p x y = .error e → Nzmg.inverse p out = .error e) ∧
      ∀ l q, Nzmg.unit_inverse p x y = .ok (l, q) → ∃ r, Nzmg.inverse p out = .ok r ∧ r.z = c.z ∧ r.t = c.t ∧
        (p.frame.geoc = false → r.y = q) ∧
        (p.frame.over = true → r.x = l + p.frame.from_greenwich + p.lam0) := by
  have ha : (AXIS : ℝ) ≠ 0 := by unfold AXIS; norm_num
  unfold Nzmg.forward at ok
  pa_bipc at ok
  split at ok
  · cases ok
  next v hv1 =>
  split at ok
  · cases ok
  next w hw =>
  simp only [Except.ok.injEq] at ok
  subst ok
  have hx : (p.frame.to_meter * (p.frame.fr_meter * (AXIS * w.1 + FALSE_EASTING)) - FALSE_EASTING) / AXIS = w.1 := by
    rw [← mul_assoc, hm, one_mul, add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
  have hy : (p.frame.to_meter * (p.frame.fr_meter * (AXIS * w.2 + FALSE_NORTHING)) - FALSE_NORTHING) / AXIS = w.2 := by
    rw [← mul_assoc, hm, one_mul, add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
  have hz : p.frame.vto_meter * (p.frame.vfr_meter * (c.z + p.frame.z0)) - p.frame.z0 = c.z := by
    rw [← mul_assoc, hv, one_mul, add_sub_cancel_right]
  refine ⟨v.1, v.2, w.1, w.2, hv1, hw, fun e he => ?_, fun l q hl => ?_⟩ <;> unfold Nzmg.inverse <;> pa_bipc <;>
    simp only [hx, hy, hz]
  · rw [he]
  · rw [hl]
    cases hg : p.frame.geoc <;> cases ho : p.frame.over <;> simp

end ProjModel.Gen.projections.nzmg
