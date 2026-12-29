import ProjProofs.Projections.Polyhedral
import ProjProofs.LemmasA
import ProjModel.Gen.projections.polyhedral.s01

/-! # `polyhedral`: the geometry that Snyder's construction relies on -/

namespace ProjModel.Gen.projections.polyhedral

open Real LemmasB

set_option linter.all false

/-- `quadruple a b c d` is on both great circles, the one of `a`, `b` and the one of `c`, `d`: it is where the two
arcs cross. -/
theorem quadruple_on_both (a0 a1 a2 b0 b1 b2 : ℝ) (c d : Array ℝ) :
    dot (quadruple #[a0, a1, a2] #[b0, b1, b2] c d) (cross #[a0, a1, a2] #[b0, b1, b2]) = 0 ∧
      dot (quadruple #[a0, a1, a2] #[b0, b1, b2] c d) (cross c d) = 0 := by
  unfold quadruple sub scale dot cross
  num_goal
  simp only [idx0, idx1, idx2]
  constructor <;> ring

/-- For unit vectors `vector_difference` is the sine of half the angle between them: half the chord. -/
theorem vector_difference_chord (a0 a1 a2 b0 b1 b2 : ℝ) (ha : a0 * a0 + a1 * a1 + a2 * a2 = 1)
    (hb : b0 * b0 + b1 * b1 + b2 * b2 = 1) :
    vector_difference #[a0, a1, a2] #[b0, b1, b2] = √((b0 - a0) ^ 2 + (b1 - a1) ^ 2 + (b2 - a2) ^ 2) / 2 := by
  have hm : length (sub #[a0, a1, a2] #[b0, b1, b2]) = √((b0 - a0) ^ 2 + (b1 - a1) ^ 2 + (b2 - a2) ^ 2) := by
    rw [length_eq]; unfold sub dot; num_goal; simp only [idx0, idx1, idx2]; congr 1; ring
  have hp : length (add #[a0, a1, a2] #[b0, b1, b2]) = √((a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2) := by
    rw [length_eq]; unfold add dot; num_goal; simp only [idx0, idx1, idx2]; congr 1; ring
  have h4 : √(√((b0 - a0) ^ 2 + (b1 - a1) ^ 2 + (b2 - a2) ^ 2) ^ 2 +
      √((a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2) ^ 2) = 2 := by
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
    have e : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 + (b2 - a2) ^ 2 + ((a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2) =
        2 ^ 2 := by linear_combination 2 * ha + 2 * hb
    rw [e, sqrt_sq (by norm_num)]
  unfold vector_difference
  num_goal
  rw [hm, hp, h4]

/-- The planar map of a face undoes the barycentric coordinates: a point of the net goes to coordinates that sum to 1
and give the point back. -/
theorem bary_point_back (px py x0 y0 x1 y1 x2 y2 : ℝ) (hd : (x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2) ≠ 0) :
    bary_to_face (face_to_bary #[px, py] #[#[x0, y0], #[x1, y1], #[x2, y2]]) #[#[x0, y0], #[x1, y1], #[x2, y2]] =
      #[px, py] := by
  unfold face_to_bary bary_to_face
  num_goal
  simp only [idx0, idx1, idx2, pair0, pair1]
  have h0 : ∀ u v : ℝ, ∀ D : ℝ, D ≠ 0 → D = (x2 - x1) * (y0 - y2) - (y2 - y1) * (x0 - x2) →
      u = ((x2 - x1) * (py - y2) - (y2 - y1) * (px - x2)) / D →
      v = ((x0 - x2) * (py - y2) - (y0 - y2) * (px - x2)) / D →
      u * x0 + v * x1 + (1 - (u + v)) * x2 = px ∧ u * y0 + v * y1 + (1 - (u + v)) * y2 = py := by
    intro u v D hD eD eu ev
    subst eu ev
    constructor <;> field_simp <;> rw [eD] <;> ring
  obtain ⟨hx, hy⟩ := h0 _ _ _ hd rfl rfl rfl
  rw [hx, hy]

/-- The area of a triangle of the net computed by `polygon_area` is half the absolute cross product of two of its
sides: it does not depend on where the triangle lies. -/
theorem polygon_area_triangle (x0 y0 z0 x1 y1 z1 x2 y2 z2 : ℝ) :
    polygon_area #[#[x0, y0, z0], #[x1, y1, z1], #[x2, y2, z2]] #[0, 1, 2] =
      |(x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)| / 2 := by
  have h : polygon_area #[#[x0, y0, z0], #[x1, y1, z1], #[x2, y2, z2]] #[0, 1, 2] =
      |(0.0 : ℝ) + (x0 * y1 - y0 * x1) + (x1 * y2 - y1 * x2) + (x2 * y0 - y2 * x0)| * 0.5 := by
    have r : Rs.rangeI 0 (Int.ofNat (#[0, 1, 2] : Array Int).size) = #[0, 1, 2] := by
      show (Array.range 3).map (fun k : ℕ => (0 : Int) + k) = #[0, 1, 2]
      apply Array.toList_inj.mp
      simp [Array.toList_range, List.range_succ]
    unfold polygon_area
    simp only [r, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, pure_bind]
    rfl
  have z : (0.0 : ℝ) = 0 := by norm_num
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  rw [h, z, half, mul_one_div]
  congr 2
  ring

end ProjModel.Gen.projections.polyhedral
