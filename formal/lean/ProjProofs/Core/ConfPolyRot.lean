import ProjProofs.Projections.Polyhedral
import ProjModel.Gen.projections.polyhedral.s01

/-! # `polyhedral`: the orientation is a rotation, and the net placement is a rigid motion -/

namespace ProjModel.Gen.projections.polyhedral

open Real LemmasB

/-- The orientation keeps scalar products: it is a rotation of the sphere, not a distortion. -/
theorem orient_dot (la lo az x y z u v w : ℝ) :
    dot (mat_vec (orient_matrix la lo az).1 #[x, y, z]) (mat_vec (orient_matrix la lo az).1 #[u, v, w]) =
      dot #[x, y, z] #[u, v, w] := by
  unfold orient_matrix mat_vec dot
  num_goal
  simp only [idx0, idx1, idx2]
  generalize π / 2 - Rs.toRadians la = a
  generalize (Rs.toRadians lo : ℝ) = b
  generalize (Rs.toRadians az : ℝ) = c
  have ha := sin_sq_add_cos_sq a
  have hb := sin_sq_add_cos_sq b
  have hc := sin_sq_add_cos_sq c
  linear_combination
    ((cos a * cos b * x + cos a * sin b * y - sin a * z) * (cos a * cos b * u + cos a * sin b * v - sin a * w)
        + (-(sin b) * x + cos b * y) * (-(sin b) * u + cos b * v)) * hc
      + ((cos b * x + sin b * y) * (cos b * u + sin b * v) + z * w) * ha + (x * u + y * v) * hb

/-- The direction `to_cart` computes is a unit vector, for any orientation built by `orient_matrix`. -/
theorem to_cart_unit (self : Poly ℝ) (la lo az lam phi : ℝ) (hm : self.orient = (orient_matrix la lo az).1) :
    dot (Poly.to_cart self lam phi) (Poly.to_cart self lam phi) = 1 := by
  have unit : ∀ q : ℝ, dot #[cos q * cos lam, cos q * sin lam, sin q] #[cos q * cos lam, cos q * sin lam, sin q] = 1 := by
    intro q
    unfold dot
    num_goal
    simp only [idx0, idx1, idx2]
    linear_combination cos q ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq q
  unfold Poly.to_cart
  num_goal
  rw [hm, orient_dot]
  exact unit _

/-- The vector `up` of the net is a unit vector. -/
theorem orient_up_unit (la az : ℝ) : dot (orient_up la az) (orient_up la az) = 1 := by
  unfold orient_up dot
  num_goal
  simp only [idx0, idx1, idx2]
  generalize (Rs.toRadians la : ℝ) = a
  generalize (Rs.toRadians az : ℝ) = c
  linear_combination cos a ^ 2 * sin_sq_add_cos_sq c + sin_sq_add_cos_sq a

/-- `rigid` sends the first polygon vertex to the first net vertex, in the plane of the net. -/
theorem rigid_first (n : Array ℝ) (a0 a1 a2 p q r b0 b1 b2 s t u : ℝ) :
    apply (rigid n #[a0, a1, a2] #[p, q, r] #[b0, b1, b2] #[s, t, u]) #[a0, a1, a2] = #[p, q, 0] := by
  unfold apply rigid dot
  num_goal
  simp only [idx0, idx1, idx2, show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 0 = a from fun _ _ _ _ => rfl,
    show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 1 = b from fun _ _ _ _ => rfl,
    show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 2 = c from fun _ _ _ _ => rfl,
    show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 3 = d from fun _ _ _ _ => rfl,
    show ∀ a b c d : Array ℝ, Rs.idx #[a, b, c, d] 0 = a from fun _ _ _ _ => rfl,
    show ∀ a b c d : Array ℝ, Rs.idx #[a, b, c, d] 1 = b from fun _ _ _ _ => rfl,
    show ∀ a b c d : Array ℝ, Rs.idx #[a, b, c, d] 2 = c from fun _ _ _ _ => rfl]
  congr 1
  refine List.cons_eq_cons.2 ⟨by ring, List.cons_eq_cons.2 ⟨by ring, List.cons_eq_cons.2 ⟨by ring, rfl⟩⟩⟩

/-- When the shared edge has the same length in the polygon and in the net, `rigid` sends its second end to the second
net vertex too: the face is hinged on the edge it shares with its parent. -/
theorem rigid_second (n : Array ℝ) (a0 a1 a2 p q b0 b1 b2 s t : ℝ)
    (hd : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 + (b2 - a2) ^ 2 ≠ 0)
    (hl : (s - p) ^ 2 + (t - q) ^ 2 = (b0 - a0) ^ 2 + (b1 - a1) ^ 2 + (b2 - a2) ^ 2) :
    apply (rigid n #[a0, a1, a2] #[p, q, 0] #[b0, b1, b2] #[s, t, 0]) #[b0, b1, b2] = #[s, t, 0] := by
  set d := (b0 - a0) ^ 2 + (b1 - a1) ^ 2 + (b2 - a2) ^ 2 with hdd
  have hd0 : 0 < d := lt_of_le_of_ne (by positivity) (Ne.symm hd)
  set l := √d with hld
  have hl0 : l ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
  have hl2 : l ^ 2 = d := sq_sqrt hd0.le
  have e1 : normalize (sub #[b0, b1, b2] #[a0, a1, a2]) =
      #[(b0 - a0) * (1 / l), (b1 - a1) * (1 / l), (b2 - a2) * (1 / l)] := by
    have h : length (sub #[b0, b1, b2] #[a0, a1, a2]) = l := by
      rw [length_eq, hld, hdd]; unfold dot sub; num_goal; simp only [idx0, idx1, idx2]; congr 1; ring
    unfold normalize
    num_goal
    rw [h]
    rw [ite_eq_right hl0]
    unfold scale sub; num_goal; simp only [idx0, idx1, idx2]
  have e2 : normalize (sub #[s, t, 0] #[p, q, 0]) = #[(s - p) * (1 / l), (t - q) * (1 / l), 0] := by
    have h : length (sub #[s, t, 0] #[p, q, 0]) = l := by
      rw [length_eq, hld, ← hl]; unfold dot sub; num_goal; simp only [idx0, idx1, idx2]; congr 1; ring
    unfold normalize
    num_goal
    rw [h]
    rw [ite_eq_right hl0]
    unfold scale sub; num_goal; simp only [idx0, idx1, idx2, sub_self, zero_mul]
  unfold rigid
  rw [e1, e2]
  unfold apply dot cross scale sub add
  num_goal
  simp only [idx0, idx1, idx2, show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 0 = a from fun _ _ _ _ => rfl,
    show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 1 = b from fun _ _ _ _ => rfl,
    show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 2 = c from fun _ _ _ _ => rfl,
    show ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 3 = d from fun _ _ _ _ => rfl,
    show ∀ a b c d : Array ℝ, Rs.idx #[a, b, c, d] 0 = a from fun _ _ _ _ => rfl,
    show ∀ a b c d : Array ℝ, Rs.idx #[a, b, c, d] 1 = b from fun _ _ _ _ => rfl,
    show ∀ a b c d : Array ℝ, Rs.idx #[a, b, c, d] 2 = c from fun _ _ _ _ => rfl]
  have k : (1 / l) ^ 2 * d = 1 := by rw [← hl2]; field_simp
  congr 1
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨by ring, rfl⟩⟩⟩
  · rw [hdd] at k; linear_combination (s - p) * k
  · rw [hdd] at k; linear_combination (t - q) * k

end ProjModel.Gen.projections.polyhedral
