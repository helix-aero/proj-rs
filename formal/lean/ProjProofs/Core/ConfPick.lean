import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjProofs.Projections.Polyhedral
import ProjModel.Gen.projections.interrupt.s00
import ProjModel.Gen.projections.polyhedral.s01

/-! # Lobe choice and two helpers of the polyhedra -/

namespace ProjModel.Gen.projections

open Real LemmasB

set_option linter.all false

/-- The forward of the interrupted Mollweide always picks one of its six lobes: never an index out of the table. -/
theorem interrupt.pick_imoll_mem (zones : Array (interrupt.Zone ℝ)) (lam phi : ℝ) :
    ∃ i : Fin 6, interrupt.pick_imoll zones lam phi = Rs.idx zones (i : ℕ) := by
  unfold interrupt.pick_imoll
  dsimp only
  split_ifs
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩

/-- The same for the oceanic variant. -/
theorem interrupt.pick_imoll_o_mem (zones : Array (interrupt.Zone ℝ)) (lam phi : ℝ) :
    ∃ i : Fin 6, interrupt.pick_imoll_o zones lam phi = Rs.idx zones (i : ℕ) := by
  unfold interrupt.pick_imoll_o
  dsimp only
  split_ifs
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩

/-- The spherical area of a triangle does not depend on which corner is listed first. -/
theorem polyhedral.sph_area_rotate (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    polyhedral.sph_area #[a0, a1, a2] #[b0, b1, b2] #[c0, c1, c2] =
      polyhedral.sph_area #[b0, b1, b2] #[c0, c1, c2] #[a0, a1, a2] := by
  unfold polyhedral.sph_area polyhedral.triple polyhedral.dot polyhedral.cross
  num_goal
  simp only [polyhedral.idx0, polyhedral.idx1, polyhedral.idx2]
  congr 2
  congr 1
  · ring
  · ring

/-- `lerp`, the fallback of `slerp` for a null angle, goes from `a` to `b`. -/
theorem polyhedral.lerp_ends (a0 a1 a2 b0 b1 b2 : ℝ) :
    polyhedral.lerp #[a0, a1, a2] #[b0, b1, b2] 0 = #[a0, a1, a2] ∧
      polyhedral.lerp #[a0, a1, a2] #[b0, b1, b2] 1 = #[b0, b1, b2] := by
  unfold polyhedral.lerp
  num_goal
  constructor
  · show #[a0 + 0 * (b0 - a0), a1 + 0 * (b1 - a1), a2 + 0 * (b2 - a2)] = _
    simp
  · show #[a0 + 1 * (b0 - a0), a1 + 1 * (b1 - a1), a2 + 1 * (b2 - a2)] = _
    simp

end ProjModel.Gen.projections
