import ProjProofs.LemmasB
import ProjModel.Gen.engine.datum_ops.s01

/-! # `helmert`: what the small angles cost, against `+exact` -/

namespace ProjModel.X3Angles

noncomputable section

open Real LemmasB Gen.engine.datum_ops

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem x3_a_arc (θ : ℝ) : (1 - cos θ) ^ 2 + (θ - sin θ) ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := by
  have main : ∀ x : ℝ, 0 ≤ x → (1 - cos x) ^ 2 + (x - sin x) ^ 2 ≤ (x ^ 2 / 2) ^ 2 := by
    intro x hx
    have mono : MonotoneOn (fun x : ℝ => (x ^ 2 / 2) ^ 2 - ((1 - cos x) ^ 2 + (x - sin x) ^ 2)) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun x => x * (x ^ 2 - 2 * (1 - cos x)))
      · fun_prop
      · intro y _
        have d := ((((hasDerivAt_id y).pow 2).div_const 2).pow 2).sub
          ((((hasDerivAt_cos y).const_sub 1).pow 2).add (((hasDerivAt_id y).sub (hasDerivAt_sin y)).pow 2))
        refine (d.congr_deriv ?_).hasDerivWithinAt
        simp
        linear_combination 0 * sin_sq_add_cos_sq y
      · intro y hy
        rw [interior_Ici] at hy
        exact mul_nonneg (le_of_lt hy) (by linarith [one_sub_sq_div_two_le_cos (x := y)])
    have := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simp at this
    linarith
  rcases le_total 0 θ with h | h
  · exact main θ h
  · have := main (-θ) (by linarith)
    rw [cos_neg, sin_neg] at this
    linarith [this, show (-θ - -sin θ) ^ 2 = (θ - sin θ) ^ 2 by ring, show ((-θ) ^ 2 / 2) ^ 2 = (θ ^ 2 / 2) ^ 2 by ring]

/-- A rotation `R` by the angle `θ` whose small form is `1 + θ J`. -/
structure Turn (θ : ℝ) (R J : E → E) : Prop where
  size : ∀ w, ‖R w‖ = ‖w‖
  first : ∀ w, ‖R w - w‖ ≤ |θ| * ‖w‖
  second : ∀ w, ‖R w - w - θ • J w‖ ≤ θ ^ 2 / 2 * ‖w‖
  small : ∀ v w, ‖J v - J w‖ ≤ ‖v - w‖

theorem x3_a_three {a b c : ℝ} {R S T J K L : E → E} (h1 : Turn a R J) (h2 : Turn b S K) (h3 : Turn c T L) (x : E) :
    ‖R (S (T x)) - (x + (a • J x + b • K x + c • L x))‖ ≤ (|a| + |b| + |c|) ^ 2 / 2 * ‖x‖ := by
  have n3 : ‖T x‖ = ‖x‖ := h3.size x
  have n2 : ‖S (T x)‖ = ‖x‖ := (h2.size _).trans n3
  have e1 := h1.second (S (T x))
  have e2 := h2.second (T x)
  have e3 := h3.second x
  have d3 := h3.first x
  have d2 := h2.first (T x)
  rw [n2] at e1
  rw [n3] at e2 d2
  have d23 : ‖S (T x) - x‖ ≤ (|b| + |c|) * ‖x‖ := by
    calc ‖S (T x) - x‖ = ‖(S (T x) - T x) + (T x - x)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have f1 : ‖a • (J (S (T x)) - J x)‖ ≤ |a| * ((|b| + |c|) * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((h1.small _ _).trans d23) (abs_nonneg a)
  have f2 : ‖b • (K (T x) - K x)‖ ≤ |b| * (|c| * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((h2.small _ _).trans d3) (abs_nonneg b)
  have split : R (S (T x)) - (x + (a • J x + b • K x + c • L x)) =
      (R (S (T x)) - S (T x) - a • J (S (T x))) + (S (T x) - T x - b • K (T x)) + (T x - x - c • L x) +
        a • (J (S (T x)) - J x) + b • (K (T x) - K x) := by
    simp only [smul_sub]; abel
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) e3)) f1)) f2).trans (le_of_eq ?_))
  rw [← sq_abs a, ← sq_abs b, ← sq_abs c]
  ring

theorem x3_a_norm (w : E) : ‖w‖ = √(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

def Rx (f : ℝ) (w : E) : E := !₂[w 0, cos f * w 1 + sin f * w 2, -sin f * w 1 + cos f * w 2]
def Ry (t : ℝ) (w : E) : E := !₂[cos t * w 0 - sin t * w 2, w 1, sin t * w 0 + cos t * w 2]
def Rz (p : ℝ) (w : E) : E := !₂[cos p * w 0 + sin p * w 1, -sin p * w 0 + cos p * w 1, w 2]
def Jx (w : E) : E := !₂[0, w 2, -w 1]
def Jy (w : E) : E := !₂[-w 2, 0, w 0]
def Jz (w : E) : E := !₂[w 1, -w 0, 0]

theorem x3_a_bound {k s N : ℝ} (hk : 0 ≤ k) (h : s ≤ k ^ 2 * N) : √s ≤ k * √N := by
  rw [← sqrt_sq hk, ← sqrt_mul (sq_nonneg k)]
  exact sqrt_le_sqrt h

theorem x3_a_chord (θ : ℝ) : (cos θ - 1) ^ 2 + sin θ ^ 2 ≤ θ ^ 2 := by
  linarith [one_sub_sq_div_two_le_cos (x := θ), sin_sq_add_cos_sq θ, show (cos θ - 1) ^ 2 + sin θ ^ 2 =
    (sin θ ^ 2 + cos θ ^ 2) + 1 - 2 * cos θ by ring]

theorem x3_a_x (θ : ℝ) : Turn θ (Rx θ) Jx := by
  have one := sin_sq_add_cos_sq θ
  have c := x3_a_chord θ
  have r := x3_a_arc θ
  constructor
  · intro w
    rw [x3_a_norm, x3_a_norm]; congr 1; simp [Rx]
    linear_combination (w 1 ^ 2 + w 2 ^ 2) * one
  · intro w
    rw [x3_a_norm, x3_a_norm]
    apply x3_a_bound (abs_nonneg _)
    simp only [Rx, PiLp.sub_apply]
    simp
    nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ w 1 ^ 2 + w 2 ^ 2), mul_nonneg (sq_nonneg θ) (sq_nonneg (w 0))]
  · intro w
    rw [x3_a_norm, x3_a_norm]
    apply x3_a_bound (by positivity)
    simp [Rx, Jx]
    nlinarith [mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ w 1 ^ 2 + w 2 ^ 2), mul_nonneg (sq_nonneg (θ ^ 2 / 2)) (sq_nonneg (w 0))]
  · intro v w
    rw [x3_a_norm, x3_a_norm]
    apply sqrt_le_sqrt
    simp [Jx]
    nlinarith [sq_nonneg (v 0 - w 0)]

theorem x3_a_y (θ : ℝ) : Turn θ (Ry θ) Jy := by
  have one := sin_sq_add_cos_sq θ
  have c := x3_a_chord θ
  have r := x3_a_arc θ
  constructor
  · intro w
    rw [x3_a_norm, x3_a_norm]; congr 1; simp [Ry]
    linear_combination (w 0 ^ 2 + w 2 ^ 2) * one
  · intro w
    rw [x3_a_norm, x3_a_norm]
    apply x3_a_bound (abs_nonneg _)
    simp only [Ry, PiLp.sub_apply]
    simp
    nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ w 0 ^ 2 + w 2 ^ 2), mul_nonneg (sq_nonneg θ) (sq_nonneg (w 1))]
  · intro w
    rw [x3_a_norm, x3_a_norm]
    apply x3_a_bound (by positivity)
    simp [Ry, Jy]
    nlinarith [mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ w 0 ^ 2 + w 2 ^ 2), mul_nonneg (sq_nonneg (θ ^ 2 / 2)) (sq_nonneg (w 1))]
  · intro v w
    rw [x3_a_norm, x3_a_norm]
    apply sqrt_le_sqrt
    simp [Jy]
    nlinarith [sq_nonneg (v 1 - w 1)]

theorem x3_a_z (θ : ℝ) : Turn θ (Rz θ) Jz := by
  have one := sin_sq_add_cos_sq θ
  have c := x3_a_chord θ
  have r := x3_a_arc θ
  constructor
  · intro w
    rw [x3_a_norm, x3_a_norm]; congr 1; simp [Rz]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * one
  · intro w
    rw [x3_a_norm, x3_a_norm]
    apply x3_a_bound (abs_nonneg _)
    simp only [Rz, PiLp.sub_apply]
    simp
    nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ w 0 ^ 2 + w 1 ^ 2), mul_nonneg (sq_nonneg θ) (sq_nonneg (w 2))]
  · intro w
    rw [x3_a_norm, x3_a_norm]
    apply x3_a_bound (by positivity)
    simp [Rz, Jz]
    nlinarith [mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ w 0 ^ 2 + w 1 ^ 2), mul_nonneg (sq_nonneg (θ ^ 2 / 2)) (sq_nonneg (w 2))]
  · intro v w
    rw [x3_a_norm, x3_a_norm]
    apply sqrt_le_sqrt
    simp [Jz]
    nlinarith [sq_nonneg (v 2 - w 2)]

/-! ## The matrices -/

theorem x3_a_exact_cf (f t p : ℝ) (w : E) : matvec (rotation_matrix f t p .Exact .CoordinateFrame) (w 0) (w 1) (w 2) =
    (Rz p (Ry t (Rx f w)) 0, Rz p (Ry t (Rx f w)) 1, Rz p (Ry t (Rx f w)) 2) := by
  show ((cos t * cos p) * w 0 + (cos f * sin p + sin f * sin t * cos p) * w 1 + (sin f * sin p - cos f * sin t * cos p) * w 2,
    (-cos t * sin p) * w 0 + (cos f * cos p - sin f * sin t * sin p) * w 1 + (sin f * cos p + cos f * sin t * sin p) * w 2,
    sin t * w 0 + (-sin f * cos t) * w 1 + (cos f * cos t) * w 2) = _
  simp [Rx, Ry, Rz]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x3_a_exact_pv (f t p : ℝ) (w : E) : matvec (rotation_matrix f t p .Exact .PositionVector) (w 0) (w 1) (w 2) =
    (Rx (-f) (Ry (-t) (Rz (-p) w)) 0, Rx (-f) (Ry (-t) (Rz (-p) w)) 1, Rx (-f) (Ry (-t) (Rz (-p) w)) 2) := by
  show ((cos t * cos p) * w 0 + (-cos t * sin p) * w 1 + sin t * w 2,
    (cos f * sin p + sin f * sin t * cos p) * w 0 + (cos f * cos p - sin f * sin t * sin p) * w 1 + (-sin f * cos t) * w 2,
    (sin f * sin p - cos f * sin t * cos p) * w 0 + (sin f * cos p + cos f * sin t * sin p) * w 1 + (cos f * cos t) * w 2) = _
  simp [Rx, Ry, Rz]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x3_a_linear_cf (f t p : ℝ) (w : E) : matvec (rotation_matrix f t p .Linear .CoordinateFrame) (w 0) (w 1) (w 2) =
    ((w + (f • Jx w + t • Jy w + p • Jz w)) 0, (w + (f • Jx w + t • Jy w + p • Jz w)) 1,
      (w + (f • Jx w + t • Jy w + p • Jz w)) 2) := by
  have m : rotation_matrix f t p .Linear .CoordinateFrame = #[#[1, p, -t], #[-p, 1, f], #[t, -f, 1]] := by
    rw [← lit1]; rfl
  rw [m]
  show (1 * w 0 + p * w 1 + -t * w 2, -p * w 0 + 1 * w 1 + f * w 2, t * w 0 + -f * w 1 + 1 * w 2) = _
  simp [Jx, Jy, Jz]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x3_a_linear_pv (f t p : ℝ) (w : E) : matvec (rotation_matrix f t p .Linear .PositionVector) (w 0) (w 1) (w 2) =
    ((w + ((-p) • Jz w + (-t) • Jy w + (-f) • Jx w)) 0, (w + ((-p) • Jz w + (-t) • Jy w + (-f) • Jx w)) 1,
      (w + ((-p) • Jz w + (-t) • Jy w + (-f) • Jx w)) 2) := by
  have m : rotation_matrix f t p .Linear .PositionVector = #[#[1, -p, t], #[p, 1, -f], #[-t, f, 1]] := by
    rw [← lit1]; rfl
  rw [m]
  show (1 * w 0 + -p * w 1 + t * w 2, p * w 0 + 1 * w 1 + -f * w 2, -t * w 0 + f * w 1 + 1 * w 2) = _
  simp [Jx, Jy, Jz]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- For the angles `f`, `t`, `p`, in both conventions, the two matrices send a vector to two places no farther apart than
`(|f| + |t| + |p|)² / 2` times its length. -/
theorem x3_a_matrices (c : Convention) (f t p : ℝ) (w : E) : ∃ u v : E,
    matvec (rotation_matrix f t p .Exact c) (w 0) (w 1) (w 2) = (u 0, u 1, u 2) ∧
    matvec (rotation_matrix f t p .Linear c) (w 0) (w 1) (w 2) = (v 0, v 1, v 2) ∧
    ‖u - v‖ ≤ (|f| + |t| + |p|) ^ 2 / 2 * ‖w‖ := by
  cases c
  · refine ⟨_, _, x3_a_exact_pv f t p w, x3_a_linear_pv f t p w, ?_⟩
    have h := x3_a_three (x3_a_x (-f)) (x3_a_y (-t)) (x3_a_z (-p)) w
    rw [abs_neg, abs_neg, abs_neg] at h
    rwa [show (-p) • Jz w + (-t) • Jy w + (-f) • Jx w = (-f) • Jx w + (-t) • Jy w + (-p) • Jz w by abel]
  · refine ⟨_, _, x3_a_exact_cf f t p w, x3_a_linear_cf f t p w, ?_⟩
    have h := x3_a_three (x3_a_z p) (x3_a_y t) (x3_a_x f) w
    rwa [show f • Jx w + t • Jy w + p • Jz w = p • Jz w + t • Jy w + f • Jx w by abel,
      show |f| + |t| + |p| = |p| + |t| + |f| by ring]

/-- The same `helmert` (or `molobadekas`), 7 or 15 parameters, both conventions, any time, with and without `+exact`: the
two answers for a point are no farther apart than `S² / 2` times its distance to the pivot (the centre of the Earth for
`helmert`), times the scale; `S` is the sum of the three angles at that time, in radians. On the ground of the Earth,
`0.1` millimetre for a sum of one second of arc, `8` millimetres for ten. -/
theorem x3_helmert_cost_of_small_angles (o o' : EpochShift ℝ) (c : Convention)
    (ppm dppm rx ry rz drx dry drz px py pz : ℝ)
    (law : o.law = .Spatial .Exact c ppm dppm rx ry rz drx dry drz px py pz)
    (same : o' = { o with law := .Spatial .Linear c ppm dppm rx ry rz drx dry drz px py pz })
    (p q q' : Gen.engine.Coord ℝ) (hq : o.forward p = .ok q) (hq' : o'.forward p = .ok q') :
    let u := p.t - o.t_epoch
    √((q.x - q'.x) ^ 2 + (q.y - q'.y) ^ 2 + (q.z - q'.z) ^ 2) ≤
      |o.frame.fr_meter * (1 + (ppm + dppm * u) * 1.0e-6)| *
        ((|rx + drx * u| + |ry + dry * u| + |rz + drz * u|) ^ 2 / 2 *
          √((p.x - px) ^ 2 + (p.y - py) ^ 2 + (p.z - pz) ^ 2)) := by
  intro u
  subst same
  obtain ⟨a, b, ha, hb, hab⟩ := x3_a_matrices c (rx + drx * u) (ry + dry * u) (rz + drz * u)
    (!₂[p.x - px, p.y - py, p.z - pz] : E)
  rw [x3_a_norm, x3_a_norm] at hab
  simp only [PiLp.sub_apply] at hab
  change √_ ≤ _ * √((p.x - px) ^ 2 + (p.y - py) ^ 2 + (p.z - pz) ^ 2) at hab
  change matvec _ (p.x - px) (p.y - py) (p.z - pz) = _ at ha hb
  simp only [u] at ha hb
  unfold EpochShift.forward EpochShift.apply EpochShift.observed_dt spatial_kernel at hq hq'
  simp only [law] at hq hq'
  num_at hq
  num_at hq'
  simp only [Except.ok.injEq, one_mul, ha, hb] at hq hq'
  rw [← hq, ← hq']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hab (abs_nonneg _))
  rw [← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [u]
  ring

end

end ProjModel.X3Angles
