import ProjProofs.Reals
import ProjModel.Gen.projections.airocean.s01
import ProjModel.Gen.projections.polyhedral.s02

/-! # Nets of polyhedra: the vectors of `polyhedral`, the matrices and the face test of `airocean` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections

open Real

private theorem list_rel {β σ τ : Type} (R : σ → τ → Prop) (l : List β) (f : β → σ → σ) (g : β → τ → τ)
    (h : ∀ a s t, R s t → R (f a s) (g a t)) : ∀ s t, R s t →
      R (Id.run (forIn l s fun a s => (pure (ForInStep.yield (f a s)) : Id _)))
        (Id.run (forIn l t fun a s => (pure (ForInStep.yield (g a s)) : Id _))) := by
  induction l with
  | nil => intro s t r; exact r
  | cons a l ih =>
    intro s t r
    rw [List.forIn_cons, List.forIn_cons]
    exact ih _ _ (h a s t r)

namespace polyhedral

/-- The length is the root of the scalar product with itself. -/
theorem pb_length (v : Array ℝ) : length v = √(dot v v) := by
  unfold length dot
  simp only [num_hypot]
  rw [sq_sqrt (by positivity)]
  congr 1
  ring

/-- Scaling scales the length. -/
theorem pb_length_scale (v : Array ℝ) (k : ℝ) : length (scale v k) = |k| * length v := by
  rw [pb_length, pb_length, ← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg k)]
  congr 1
  simp only [dot, scale, Rs.idx]
  simp
  ring

/-- The scalar product spreads over the sums and the multiples that the nets are built with. -/
theorem pb_dot_linear (a b c : Array ℝ) (k : ℝ) :
    dot (add a b) c = dot a c + dot b c ∧ dot (sub a b) c = dot a c - dot b c ∧ dot (scale a k) c = k * dot a c := by
  simp only [dot, add, sub, scale, Rs.idx]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- A translation of the net and back. -/
theorem pb_sub_add (x y z : ℝ) (b : Array ℝ) : sub (add #[x, y, z] b) b = #[x, y, z] ∧ add (sub #[x, y, z] b) b = #[x, y, z] := by
  simp only [add, sub, Rs.idx]
  constructor <;> simp

private theorem rev3 {β : Type} (a b c : β) : (#[a, b, c] : Array β).reverse = #[c, b, a] := by simp

/-- The dual solid has the triangles of the solid, each with its corners in the opposite order. -/
theorem pb_conway_dual (verts : Array (Array ℝ)) (faces : Array (Array ℤ)) (sphere : Bool) :
    conway verts faces sphere true = (conway verts faces sphere false).map Array.reverse := by
  unfold conway
  cases sphere <;> simp only [Id.run, bind, pure, ← Array.forIn_toList, Bool.false_eq_true, ite_true, ite_false] <;>
  · refine list_rel (fun s t : Array (Array (Array ℝ)) => s = t.map Array.reverse) faces.toList _ _ ?_ _ _ (by simp)
    intro face s t h
    refine list_rel (fun s t : Array (Array (Array ℝ)) => s = t.map Array.reverse) _ _ _ ?_ _ _ h
    intro slot s t h
    rw [h, Array.map_push]
    exact congrArg _ (rev3 _ _ _).symm

end polyhedral

namespace airocean

private theorem range4 : Rs.rangeI 0 4 = #[0, 1, 2, 3] := by simp [Rs.rangeI, Array.range_succ, show Array.range 0 = #[] from rfl]

/-- `mat_mul` composes the two maps, when the last row of the second one is `0 0 0 1`. -/
theorem pb_mat_mul (l r : Array (Array ℝ)) (v : Xyz ℝ)
    (h0 : Rs.idx (Rs.idx r 3) 0 = 0) (h1 : Rs.idx (Rs.idx r 3) 1 = 0) (h2 : Rs.idx (Rs.idx r 3) 2 = 0) (h3 : Rs.idx (Rs.idx r 3) 3 = 1) :
    apply (mat_mul l r) v = apply l (apply r v) := by
  unfold mat_mul
  rw [range4]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, Id.run, pure, bind]
  unfold apply
  simp only [Rs.setIdx, Rs.idx] at *
  simp at *
  rw [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The test of a face sees the direction of the point, not its distance: the point on the sphere and its image on the solid
are in the same faces. -/
theorem pb_in_face_scale (p : Xyz ℝ) (f : Face ℝ) (k : ℝ) (hk : 0 < k) : in_face ⟨k * p.x, k * p.y, k * p.z⟩ f = in_face p f := by
  have e : ∀ d d' : ℝ, d' = k * d → decide (d' ≤ 0.0) = decide (d ≤ 0.0) := by
    rintro d _ rfl
    rw [decide_eq_decide, show (0.0 : ℝ) = 0 by norm_num]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hk, fun h => mul_nonpos_of_nonneg_of_nonpos hk.le h⟩
  unfold in_face
  rw [e (det p f.p2 f.p3) (det ⟨k * p.x, k * p.y, k * p.z⟩ f.p2 f.p3) (by unfold det; ring),
    e (det f.p1 p f.p3) (det f.p1 ⟨k * p.x, k * p.y, k * p.z⟩ f.p3) (by unfold det; ring),
    e (det f.p1 f.p2 p) (det f.p1 f.p2 ⟨k * p.x, k * p.y, k * p.z⟩) (by unfold det; ring)]

/-- A face turned the way of the table holds its three corners. -/
theorem pb_in_face_corners (f : Face ℝ) (h : det f.p1 f.p2 f.p3 ≤ 0) :
    in_face f.p1 f = true ∧ in_face f.p2 f = true ∧ in_face f.p3 f = true := by
  have z : ∀ d : ℝ, d = 0 → d ≤ 0 := fun d h => h.le
  unfold in_face
  simp only [show (0.0 : ℝ) = 0 by norm_num, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨h, z _ (by unfold det; ring)⟩, z _ (by unfold det; ring)⟩, ⟨⟨z _ (by unfold det; ring), h⟩, z _ (by unfold det; ring)⟩,
    ⟨⟨z _ (by unfold det; ring), z _ (by unfold det; ring)⟩, h⟩⟩

end airocean

end ProjModel.Gen.projections
