import ProjProofs.Projections.Polyhedral
import ProjProofs.LemmasA
import ProjModel.Gen.projections.polyhedral.s01

/-! # `polyhedral`: corners of a face, the search for a triangle, centroids -/

namespace ProjModel.Gen.projections.polyhedral

open Real LemmasB LotA

set_option linter.all false

/-- A corner of the sphere triangle is projected to the same corner of the net triangle. -/
theorem snyder_fwd_corner (a0 a1 a2 : ℝ) (B C : Array ℝ) (x0 y0 x1 y1 x2 y2 : ℝ) :
    snyder_fwd #[a0, a1, a2] #[#[a0, a1, a2], B, C] #[#[x0, y0], #[x1, y1], #[x2, y2]] = #[x0, y0] := by
  have h0 : vector_difference #[a0, a1, a2] #[a0, a1, a2] = 0 := by
    have : length (sub #[a0, a1, a2] #[a0, a1, a2]) = 0 := by
      rw [length_eq]; unfold sub dot; num_goal; simp only [idx0, idx1, idx2, sub_self, mul_zero, add_zero, sqrt_zero]
    unfold vector_difference
    num_goal
    rw [this, zero_div]
  unfold snyder_fwd
  num_goal
  simp only [idx0, idx1, idx2, h0, zero_div, zero_mul, sub_zero, Id.run]
  split <;> (unfold bary_to_face; num_goal; simp only [idx0, idx1, idx2, pair0, pair1, one_mul, zero_mul, add_zero])

/-- The three corners of a net triangle that is not flat come back as the three corners of its sphere triangle. -/
theorem snyder_inv_corners (A B C : Array ℝ) (x0 y0 x1 y1 x2 y2 : ℝ)
    (hd : (x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2) ≠ 0) :
    snyder_inv #[x0, y0] #[#[x0, y0], #[x1, y1], #[x2, y2]] #[A, B, C] = A ∧
    snyder_inv #[x1, y1] #[#[x0, y0], #[x1, y1], #[x2, y2]] #[A, B, C] = B ∧
    snyder_inv #[x2, y2] #[#[x0, y0], #[x1, y1], #[x2, y2]] #[A, B, C] = C := by
  have key : ∀ b0 b1 b2 : ℝ, b0 + b1 + b2 = 1 →
      face_to_bary (bary_to_face #[b0, b1, b2] #[#[x0, y0], #[x1, y1], #[x2, y2]]) #[#[x0, y0], #[x1, y1], #[x2, y2]] =
        #[b0, b1, b2] := fun b0 b1 b2 h => bary_round_trip b0 b1 b2 x0 y0 x1 y1 x2 y2 h hd
  have v : ∀ b0 b1 b2 : ℝ, bary_to_face #[b0, b1, b2] #[#[x0, y0], #[x1, y1], #[x2, y2]] =
      #[b0 * x0 + b1 * x1 + b2 * x2, b0 * y0 + b1 * y1 + b2 * y2] := by
    intro b0 b1 b2; unfold bary_to_face; num_goal; simp only [idx0, idx1, idx2, pair0, pair1]
  have e0 := key 1 0 0 (by norm_num)
  have e1 := key 0 1 0 (by norm_num)
  have e2 := key 0 0 1 (by norm_num)
  simp only [v, one_mul, zero_mul, add_zero, zero_add] at e0 e1 e2
  have big : (1 : ℝ) - 1.0e-14 < 1 := by norm_num
  have small : ¬ ((1 : ℝ) - 1.0e-14 < 0) := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;> unfold snyder_inv <;> num_goal
  · simp only [e0, idx0, idx1, idx2, if_pos big, Id.run]
  · simp only [e1, idx0, idx1, idx2, if_pos big, if_neg small, Id.run]
  · simp only [e2, idx0, idx1, idx2, if_pos big, if_neg small, Id.run]

/-- `aatan2` of the polyhedral projections is 0 near the origin, and elsewhere a longitude in `(-π, π]`. -/
theorem aatan2_range (n e : ℝ) : -π < aatan2 n e ∧ aatan2 n e ≤ π := by
  unfold aatan2
  num_goal
  split
  · exact ⟨by linarith [pi_pos], pi_pos.le⟩
  · exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- The centroid of a face of up to 65535 vertices is the mean of its vertices. -/
theorem centroid_mean (verts : Array (Array ℝ)) (face : Array Int) (h : face.size ≤ 65535) (p : Int → ℝ × ℝ × ℝ)
    (hp : ∀ i ∈ face, Rs.idx verts i = #[(p i).1, (p i).2.1, (p i).2.2]) :
    centroid verts face =
      #[(face.toList.map fun i => (p i).1).sum / face.size, (face.toList.map fun i => (p i).2.1).sum / face.size,
        (face.toList.map fun i => (p i).2.2).sum / face.size] := by
  have loop : ∀ (l : List Int), (∀ i ∈ l, i ∈ face) → ∀ x y z : ℝ,
      Id.run (forIn l #[x, y, z] fun index sum => pure (ForInStep.yield (add sum (Rs.idx verts index)))) =
        #[x + (l.map fun i => (p i).1).sum, y + (l.map fun i => (p i).2.1).sum,
          z + (l.map fun i => (p i).2.2).sum] := by
    intro l
    induction l with
    | nil => intro _ x y z; simp only [List.forIn_nil, List.map_nil, List.sum_nil, add_zero]; rfl
    | cons a l ih =>
      intro hm x y z
      have ea : add #[x, y, z] (Rs.idx verts a) = #[x + (p a).1, y + (p a).2.1, z + (p a).2.2] := by
        rw [hp a (hm a List.mem_cons_self)]; unfold add; num_goal; simp only [idx0, idx1, idx2]
      rw [List.forIn_cons]
      simp only [pure_bind, ea]
      rw [ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))]
      simp only [List.map_cons, List.sum_cons, add_assoc]
  have hn : as_f64 (α := ℝ) (Int.ofNat face.size) = (face.size : ℝ) := by
    unfold as_f64
    have : (0 : Int) ≤ Int.ofNat face.size ∧ Int.ofNat face.size ≤ 2 ^ 16 - 1 := by
      constructor
      · exact Int.natCast_nonneg _
      · show (face.size : Int) ≤ 2 ^ 16 - 1
        omega
    rw [if_pos this]
    simp [Except.toOption]
  have l := loop face.toList (fun i hi => Array.mem_toList_iff.1 hi) 0 0 0
  rw [Array.forIn_toList] at l
  simp only [zero_add] at l
  unfold centroid
  rw [hn]
  num_goal
  simp only [Id.run, pure] at l ⊢
  rw [l]
  unfold scale
  num_goal
  simp only [idx0, idx1, idx2, mul_one_div]

end ProjModel.Gen.projections.polyhedral
