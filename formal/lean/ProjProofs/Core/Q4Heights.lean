import ProjProofs.LemmasC
import ProjModel.Gen.engine.s16
import ProjModel.Gen.engine.s19

/-! # Height and plane are apart in the steps that say so -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Heights

open Gen.engine LotC

variable {α : Type} [Num α]

/-- What a step gives for the plane, or its refusal. -/
def Q4Plane (x : Except TransformError (Coord α)) : Except TransformError (α × α) := x.map fun c => (c.x, c.y)

theorem q4_bind_plane {β : Type} (x : Except TransformError β) (f g : β → Except TransformError (Coord α)) (h : ∀ b, Q4Plane (f b) = Q4Plane (g b)) :
    Q4Plane (x >>= f) = Q4Plane (x >>= g) := by
  cases x with
  | error _ => rfl
  | ok b => exact h b

/-- Of the five steps written in `engine`, `cart` alone says that it computes a height. For the four others the height and the time of a point change nothing to its place in
the plane, nor to its refusal, in both directions. -/
theorem q4_height_apart (l : LongLat α) (c : Classic α) (n : NativeProjected α) (g : GeocentIdentity α) (t : CartStep α) :
    t.toStep.computes_height = true ∧ ∀ s ∈ [l.toStep, c.toStep, n.toStep, g.toStep], s.computes_height = false ∧
      ∀ (op : Operation α), op.step = s → op.computes_height = false ∧ ∀ x y z u z' u' : α,
        Q4Plane (op.forward ⟨x, y, z, u⟩) = Q4Plane (op.forward ⟨x, y, z', u'⟩) ∧ Q4Plane (op.inverse ⟨x, y, z, u⟩) = Q4Plane (op.inverse ⟨x, y, z', u'⟩) := by
  refine ⟨rfl, ?_⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> refine ⟨rfl, fun op h => ⟨by unfold Operation.computes_height; rw [h]; rfl, fun x y z u z' u' => ?_⟩⟩ <;>
    unfold Operation.forward Operation.inverse <;> rw [h]
  · show Q4Plane (l.forward _) = Q4Plane (l.forward _) ∧ Q4Plane (l.inverse _) = Q4Plane (l.inverse _)
    unfold LongLat.forward LongLat.inverse
    exact ⟨q4_bind_plane _ _ _ fun _ => rfl, by dsimp only; split <;> split <;> rfl⟩
  · show Q4Plane (c.forward _) = Q4Plane (c.forward _) ∧ Q4Plane (c.inverse _) = Q4Plane (c.inverse _)
    unfold Classic.forward Classic.inverse
    constructor <;> dsimp only <;> split
    · rfl
    · exact q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => rfl
    · rfl
    · exact q4_bind_plane _ _ _ fun _ => by split <;> split <;> rfl
  · show Q4Plane (n.forward _) = Q4Plane (n.forward _) ∧ Q4Plane (n.inverse _) = Q4Plane (n.inverse _)
    unfold NativeProjected.forward NativeProjected.inverse
    exact ⟨by dsimp only; split <;> [rfl; exact q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => rfl], q4_bind_plane _ _ _ fun _ => rfl⟩
  · show Q4Plane (g.forward _) = Q4Plane (g.forward _) ∧ Q4Plane (g.inverse _) = Q4Plane (g.inverse _)
    unfold GeocentIdentity.forward GeocentIdentity.inverse
    exact ⟨q4_bind_plane _ _ _ fun _ => rfl, by dsimp only; split <;> split <;> rfl⟩

end ProjModel.Q4Heights
