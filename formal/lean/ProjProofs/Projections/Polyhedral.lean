import ProjProofs.LemmasB
import ProjModel.Gen.projections.polyhedral.s00

/-! # `polyhedral`: vectors, barycentric coordinates and arcs of the polyhedral equal-area projections -/

namespace ProjModel.Gen.projections.polyhedral

open Real LemmasB

theorem idx0 {β : Type} [Inhabited β] (a b c : β) : Rs.idx #[a, b, c] 0 = a := rfl
theorem idx1 {β : Type} [Inhabited β] (a b c : β) : Rs.idx #[a, b, c] 1 = b := rfl
theorem idx2 {β : Type} [Inhabited β] (a b c : β) : Rs.idx #[a, b, c] 2 = c := rfl
theorem pair0 {β : Type} [Inhabited β] (a b : β) : Rs.idx #[a, b] 0 = a := rfl
theorem pair1 {β : Type} [Inhabited β] (a b : β) : Rs.idx #[a, b] 1 = b := rfl

/-- `cross` is orthogonal to both vectors. -/
theorem cross_orthogonal (a b : Array ℝ) : dot a (cross a b) = 0 ∧ dot b (cross a b) = 0 := by
  unfold dot cross
  num_goal
  simp only [idx0, idx1, idx2]
  constructor <;> ring

/-- Lagrange's identity: `|a × b|² = |a|² |b|² - (a · b)²`. -/
theorem cross_length (a b : Array ℝ) : dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 := by
  unfold dot cross
  num_goal
  simp only [idx0, idx1, idx2]
  ring

/-- `triple` is unchanged by a turn of its arguments and changes sign with a swap: the three sides of `find_triangle`
are tested with the same orientation. -/
theorem triple_turn (a b c : Array ℝ) : triple a b c = triple b c a ∧ triple a c b = -triple a b c := by
  unfold triple dot cross
  num_goal
  simp only [idx0, idx1, idx2]
  constructor <;> ring

theorem length_eq (v : Array ℝ) : length v = √(dot v v) := by
  unfold length dot
  num_goal
  rw [sq_sqrt (by positivity)]
  congr 1; ring

/-- `normalize` gives a unit vector, except for the zero vector. -/
theorem normalize_unit (v : Array ℝ) (h : length v ≠ 0) : dot (normalize v) (normalize v) = 1 := by
  have hs : length v ^ 2 = dot v v := by
    rw [length_eq, sq_sqrt]
    unfold dot; num_goal; nlinarith [mul_self_nonneg (Rs.idx v 0), mul_self_nonneg (Rs.idx v 1), mul_self_nonneg (Rs.idx v 2)]
  have e : dot (scale v (1 / length v)) (scale v (1 / length v)) = dot v v * (1 / length v) ^ 2 := by
    unfold dot scale
    num_goal
    simp only [idx0, idx1, idx2]; ring
  unfold normalize
  num_goal
  rw [ite_eq_right h, e, ← hs]
  field_simp

/-- Barycentric coordinates and points of a face are the same thing: `face_to_bary` undoes `bary_to_face` on any
triangle that is not flat. -/
theorem bary_round_trip (b0 b1 b2 x0 y0 x1 y1 x2 y2 : ℝ) (hb : b0 + b1 + b2 = 1)
    (hd : (x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2) ≠ 0) :
    face_to_bary (bary_to_face #[b0, b1, b2] #[#[x0, y0], #[x1, y1], #[x2, y2]]) #[#[x0, y0], #[x1, y1], #[x2, y2]] =
      #[b0, b1, b2] := by
  unfold face_to_bary bary_to_face
  num_goal
  simp only [idx0, idx1, idx2, pair0, pair1]
  obtain rfl : b2 = 1 - b0 - b1 := by linarith
  have h0 : ((x2 - x1) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y2 - y1) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)) = b0 := by
    rw [div_eq_iff hd]; ring
  have h1 : ((x0 - x2) * (b0 * y0 + b1 * y1 + (1 - b0 - b1) * y2 - y2) -
      (y0 - y2) * (b0 * x0 + b1 * x1 + (1 - b0 - b1) * x2 - x2)) / ((x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2)) = b1 := by
    rw [div_eq_iff hd]; ring
  rw [h0, h1]
  congr 3
  ring

/-- An arc drawn by `slerp` starts at `a` and ends at `b`. -/
theorem slerp_ends (a b : Array ℝ) (h : sin (angle a b) ≠ 0) :
    slerp a b 0 = #[Rs.idx a 0, Rs.idx a 1, Rs.idx a 2] ∧ slerp a b 1 = #[Rs.idx b 0, Rs.idx b 1, Rs.idx b 2] := by
  have h0 : angle a b ≠ 0 := by intro e; rw [e, sin_zero] at h; exact h rfl
  unfold slerp add scale
  num_goal
  simp only [ite_eq_right h0, idx0, idx1, idx2, sub_zero, one_mul, zero_mul, sin_zero, zero_div, mul_zero, add_zero,
    sub_self, zero_add, div_self h, mul_one, Id.run, pure, and_self]

end ProjModel.Gen.projections.polyhedral
