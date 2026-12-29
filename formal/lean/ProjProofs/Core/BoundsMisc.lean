import ProjProofs.LemmasC
import ProjModel.Gen.proj.s18
import ProjModel.Gen.engine.s02

/-! # A chunked unit conversion, and what the factors do not depend on -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.engine

open LotC Real

/-- The radians of a chunk become degrees, place by place, up to the shorter of the two buffers. -/
theorem BoundsM.to_degrees_chunk_spec (rad deg : Array ℝ) :
    (to_degrees_chunk rad deg).size = deg.size ∧ ∀ j : ℤ, 0 ≤ j → j < deg.size →
      Rs.idx (to_degrees_chunk rad deg) j
        = if j < rad.size then Rs.idx rad j * (180 / π) else Rs.idx deg j := by
  set n : ℤ := Rs.imin (Int.ofNat deg.size) (Int.ofNat rad.size) with hn
  have n0 : 0 ≤ n := le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have nd : n ≤ deg.size := min_le_left _ _
  have nr : n ≤ rad.size := min_le_right _ _
  have nm : ∀ j : ℤ, j < deg.size → (j < n ↔ j < rad.size) := by
    intro j h
    show j < min (deg.size : ℤ) rad.size ↔ _
    rw [lt_min_iff]
    exact and_iff_right h
  have deg_eq : ∀ r : ℝ, Rs.toDegrees r = r * (180 / π) := by
    intro r
    show r * ((180.0 : ℝ) / π) = r * (180 / π)
    norm_num
  unfold to_degrees_chunk
  simp only [id_run, bind_pure, ← hn]
  refine range_inv 0 n n0 _ _
    (fun k (s : Array ℝ) => s.size = deg.size ∧ ∀ j : ℤ, 0 ≤ j → j < deg.size →
      Rs.idx s j = if j < k then Rs.idx rad j * (180 / π) else Rs.idx deg j)
    (fun s => s.size = deg.size ∧ ∀ j : ℤ, 0 ≤ j → j < deg.size →
      Rs.idx s j = if j < rad.size then Rs.idx rad j * (180 / π) else Rs.idx deg j) ?_ ?_ ?_
  · exact ⟨rfl, fun j j0 _ => by rw [if_neg (by omega)]⟩
  · rintro s ⟨hs, h⟩
    refine ⟨hs, fun j j0 j1 => ?_⟩
    rw [h j j0 j1]
    exact if_congr (nm j j1) rfl rfl
  · rintro i s i0 i1 ⟨hs, h⟩
    have si : i.toNat < s.size := by omega
    refine Or.inr ⟨Rs.setIdx s i (Rs.toDegrees (Rs.idx rad i)), rfl, by simpa using hs, fun j j0 j1 => ?_⟩
    rw [idx_setIdx s i j _ i0 j0 si]
    by_cases e : i = j
    · subst e
      rw [if_pos rfl, if_pos (by omega), deg_eq]
    · rw [if_neg e, h j j0 j1]
      have : (j < i + 1) = (j < i) := propext (by omega)
      simp only [this]

/-- The factors do not depend on the semi-major axis of the frame nor on the unit of the output: a forward that
answers `a X / m`, `a Y / m` (`m` metres per unit) has the factors of the unit map `(X, Y)`. -/
theorem BoundsM.factors_scale_free (op : Operation ℝ) (lon lat a es m : ℝ) (X Y : ℝ → ℝ → ℝ)
    (ha : a ≠ 0) (hm : m ≠ 0) (he : op.distance_ellipsoid = (a, es))
    (hf : ∀ l p, ∃ z t, op.forward ⟨l, p, 0, 0⟩ = .ok ⟨a * X l p / m, a * Y l p / m, z, t⟩)
    (hr : gie_api.check_factor_range lon lat = .ok ()) :
    Operation.factors_in_metres op lon lat m =
      (gie_api.pj_deriv lon (gie_api.inside_pole lat 1.0e-5) 1.0e-5 (fun l p => .ok (X l p, Y l p)) >>= fun d =>
        gie_api.factors_from_derivatives (Rs.idx d 0) (Rs.idx d 1) (Rs.idx d 2) (Rs.idx d 3)
          (gie_api.inside_pole lat 1.0e-5) es (1 - es)) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  have pt : (fun (l p : ℝ) => (op.forward ⟨l, p, 0, 0⟩ >>= fun out =>
        pure ((out.x * m) / a, (out.y * m) / a) : Except TransformError (ℝ × ℝ)))
      = fun l p => .ok (X l p, Y l p) := by
    funext l p
    obtain ⟨zz, tt, h⟩ := hf l p
    rw [h]
    show Except.ok (a * X l p / m * m / a, a * Y l p / m * m / a) = _
    congr 2 <;> field_simp
  unfold Operation.factors_in_metres
  rw [hr, he]
  simp only [z, one, gie_api.DEFAULT_STEP, num_sub, num_mul, num_div]
  show (gie_api.pj_deriv lon (gie_api.inside_pole lat 1.0e-5) 1.0e-5 (fun (l p : ℝ) =>
      (op.forward ⟨l, p, 0, 0⟩ >>= fun out => pure ((out.x * m) / a, (out.y * m) / a) :
        Except TransformError (ℝ × ℝ))) >>= _) = _
  rw [pt]

end ProjModel.Gen.engine
