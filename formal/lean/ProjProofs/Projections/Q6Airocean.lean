import ProjProofs.LemmasC
import ProjModel.Gen.projections.airocean.s01

/-! # `airocean +orient=horizontal` draws with the same faces, turned -/

namespace ProjModel.Gen.projections.airocean
open ProjModel.LotC

private noncomputable def q6Entry (l r : Array (Array ℝ)) (i j : Int) : ℝ :=
  Rs.idx (Rs.idx l i) 0 * Rs.idx (Rs.idx r 0) j + Rs.idx (Rs.idx l i) 1 * Rs.idx (Rs.idx r 1) j +
    Rs.idx (Rs.idx l i) 2 * Rs.idx (Rs.idx r 2) j + Rs.idx (Rs.idx l i) 3 * Rs.idx (Rs.idx r 3) j

private theorem q6_mul_entry (l r : Array (Array ℝ)) :
    mat_mul l r = #[#[q6Entry l r 0 0, q6Entry l r 0 1, q6Entry l r 0 2, q6Entry l r 0 3],
      #[q6Entry l r 1 0, q6Entry l r 1 1, q6Entry l r 1 2, q6Entry l r 1 3],
      #[q6Entry l r 2 0, q6Entry l r 2 1, q6Entry l r 2 2, q6Entry l r 2 3],
      #[q6Entry l r 3 0, q6Entry l r 3 1, q6Entry l r 3 2, q6Entry l r 3 3]] := by
  have r4 : ∀ x : Array ℝ, Array.replicate (Int.toNat (4 : Int)) x = #[x, x, x, x] := fun _ => rfl
  have r5 : ∀ x : ℝ, Array.replicate (Int.toNat (4 : Int)) x = #[x, x, x, x] := fun _ => rfl
  unfold mat_mul
  rw [r4, r5]
  simp [bind, pure, range4, ← Array.forIn_toList, Rs.setIdx, q6Entry]

/-- Two matrices one after the other are their product, when the last row of the first one is `0 0 0 1`. -/
theorem q6_apply_mul (l r : Array (Array ℝ)) (v : Xyz ℝ) (h0 : Rs.idx (Rs.idx r 3) 0 = 0)
    (h1 : Rs.idx (Rs.idx r 3) 1 = 0) (h2 : Rs.idx (Rs.idx r 3) 2 = 0) (h3 : Rs.idx (Rs.idx r 3) 3 = 1) :
    apply (mat_mul l r) v = apply l (apply r v) := by
  rw [q6_mul_entry]
  unfold apply
  rw [Xyz.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [idx0, idx1, idx2, idx3, q6Entry, h0, h1, h2, h3]
    ring

private theorem q6_last_rows (i : Int) (h0 : 0 ≤ i) (h1 : i < 23) :
    Rs.idx (Rs.idx (ICO_AIR (α := ℝ)) i) 3 = #[0, 0, 0, 1] := by
  interval_cases i <;> (show #[(0.0 : ℝ), (0.0 : ℝ), (0.0 : ℝ), (1.0 : ℝ)] = _; rw [zero_lit, one_lit])

private theorem q6_new_faces (a b es : ℝ) :
    let m := Airocean.new true a b es
    m.air_faces.size = 23 ∧ m.ico_air.size = 23 ∧ m.air_ico.size = 23 ∧ ∀ i : Int, 0 ≤ i → i < 23 →
      Rs.idx m.air_faces i = ⟨apply HORIZONTAL (Rs.idx AIR_FACES i).p1, apply HORIZONTAL (Rs.idx AIR_FACES i).p2,
        apply HORIZONTAL (Rs.idx AIR_FACES i).p3⟩ ∧
      Rs.idx m.ico_air i = mat_mul HORIZONTAL (Rs.idx ICO_AIR i) ∧
      Rs.idx m.air_ico i = mat_mul (Rs.idx AIR_ICO i) HORIZONTAL_INV := by
  unfold Airocean.new
  dsimp only
  rw [ite_eq_left rfl]
  simp only [Id.run, bind, pure]
  refine range_inv 0 23 (by norm_num) (AIR_FACES, ICO_AIR, AIR_ICO) _
    (fun k (s : Array (Face ℝ) × Array (Array (Array ℝ)) × Array (Array (Array ℝ))) =>
      s.1.size = 23 ∧ s.2.1.size = 23 ∧ s.2.2.size = 23 ∧ ∀ i : Int, 0 ≤ i → i < k →
      Rs.idx s.1 i = ⟨apply HORIZONTAL (Rs.idx AIR_FACES i).p1, apply HORIZONTAL (Rs.idx AIR_FACES i).p2,
        apply HORIZONTAL (Rs.idx AIR_FACES i).p3⟩ ∧
      Rs.idx s.2.1 i = mat_mul HORIZONTAL (Rs.idx ICO_AIR i) ∧
      Rs.idx s.2.2 i = mat_mul (Rs.idx AIR_ICO i) HORIZONTAL_INV)
    (fun s => s.1.size = 23 ∧ s.2.1.size = 23 ∧ s.2.2.size = 23 ∧ ∀ i : Int, 0 ≤ i → i < 23 →
      Rs.idx s.1 i = ⟨apply HORIZONTAL (Rs.idx AIR_FACES i).p1, apply HORIZONTAL (Rs.idx AIR_FACES i).p2,
        apply HORIZONTAL (Rs.idx AIR_FACES i).p3⟩ ∧
      Rs.idx s.2.1 i = mat_mul HORIZONTAL (Rs.idx ICO_AIR i) ∧
      Rs.idx s.2.2 i = mat_mul (Rs.idx AIR_ICO i) HORIZONTAL_INV) ?_ (fun s h => h) ?_
  · exact ⟨rfl, rfl, rfl, fun i h0 h1 => by omega⟩
  · rintro k ⟨s1, s2, s3⟩ k0 k1 ⟨z1, z2, z3, h⟩
    dsimp only at z1 z2 z3 h
    refine Or.inr ⟨_, rfl, ?_, ?_, ?_, fun i i0 i1 => ?_⟩
    · rw [setIdx_size]; exact z1
    · rw [setIdx_size]; exact z2
    · rw [setIdx_size]; exact z3
    · dsimp only
      rw [idx_setIdx s1 k i _ k0 i0 (by omega), idx_setIdx s2 k i _ k0 i0 (by omega),
        idx_setIdx s3 k i _ k0 i0 (by omega)]
      by_cases e : k = i
      · subst e
        simp
      · simp only [e, ite_false]
        exact h i i0 (by omega)

/-- `+orient=horizontal` keeps the 23 faces and turns them: the map is the upright one turned by `HORIZONTAL`, face by
face, and what the inverse matrix of a face makes of a point drawn by its forward matrix is what the upright map makes
of it, exactly. -/
theorem q6_airocean_new (a b es : ℝ) (i : Int) (h0 : 0 ≤ i) (h1 : i < 23) (v : Xyz ℝ) :
    let flat := Airocean.new true a b es
    let up := Airocean.new false a b es
    apply (Rs.idx flat.ico_air i) v = apply HORIZONTAL (apply (Rs.idx up.ico_air i) v) ∧
    apply (Rs.idx flat.air_ico i) (apply (Rs.idx flat.ico_air i) v) =
      apply (Rs.idx up.air_ico i) (apply (Rs.idx up.ico_air i) v) ∧
    (Rs.idx flat.air_faces i).p1 = apply HORIZONTAL (Rs.idx up.air_faces i).p1 ∧
    (Rs.idx flat.air_faces i).p2 = apply HORIZONTAL (Rs.idx up.air_faces i).p2 ∧
    (Rs.idx flat.air_faces i).p3 = apply HORIZONTAL (Rs.idx up.air_faces i).p3 := by
  intro flat up
  obtain ⟨-, -, -, h⟩ := q6_new_faces a b es
  obtain ⟨f1, f2, f3⟩ := h i h0 h1
  have back : ∀ w : Xyz ℝ, apply HORIZONTAL_INV (apply HORIZONTAL w) = w := by
    intro w
    show (⟨(0.0 : ℝ) * ((0.0 : ℝ) * w.x + (-1.0) * w.y + (0.0 : ℝ) * w.z + 5.78304223331047) +
        (1.0 : ℝ) * ((1.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (0.0 : ℝ) * w.z + (0.0 : ℝ)) +
        (0.0 : ℝ) * ((0.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (1.0 : ℝ) * w.z + (0.0 : ℝ)) + (0.0 : ℝ),
      (-1.0 : ℝ) * ((0.0 : ℝ) * w.x + (-1.0) * w.y + (0.0 : ℝ) * w.z + 5.78304223331047) +
        (-0.0) * ((1.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (0.0 : ℝ) * w.z + (0.0 : ℝ)) +
        (-0.0) * ((0.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (1.0 : ℝ) * w.z + (0.0 : ℝ)) + 5.78304223331047,
      (0.0 : ℝ) * ((0.0 : ℝ) * w.x + (-1.0) * w.y + (0.0 : ℝ) * w.z + 5.78304223331047) +
        (0.0 : ℝ) * ((1.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (0.0 : ℝ) * w.z + (0.0 : ℝ)) +
        (1.0 : ℝ) * ((0.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (1.0 : ℝ) * w.z + (0.0 : ℝ)) + (0.0 : ℝ)⟩ : Xyz ℝ) = w
    obtain ⟨x, y, z⟩ := w
    rw [Xyz.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> rw [zero_lit, one_lit] <;> ring
  have hr := q6_last_rows i h0 h1
  have e1 : ∀ w, apply (Rs.idx flat.ico_air i) w = apply HORIZONTAL (apply (Rs.idx ICO_AIR i) w) := by
    intro w
    rw [f2]
    exact q6_apply_mul _ _ w (by rw [hr]; rfl) (by rw [hr]; rfl) (by rw [hr]; rfl) (by rw [hr]; rfl)
  refine ⟨e1 v, ?_, ?_, ?_, ?_⟩
  · rw [e1, f3, q6_apply_mul (Rs.idx AIR_ICO i) HORIZONTAL_INV _ (show (0.0 : ℝ) = 0 from zero_lit) (show (0.0 : ℝ) = 0 from zero_lit)
      (show (0.0 : ℝ) = 0 from zero_lit) (show (1.0 : ℝ) = 1 from one_lit), back]
    rfl
  · rw [f1]; rfl
  · rw [f1]; rfl
  · rw [f1]; rfl

end ProjModel.Gen.projections.airocean
