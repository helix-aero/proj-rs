import ProjProofs.Core.Infinite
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

theorem q4_infinite_apart (x y z u z' u' : α) (h : Num.isInfinite z = Num.isInfinite z') :
    refuse_infinite (α := α) ⟨x, y, z, u⟩ = refuse_infinite ⟨x, y, z', u'⟩ := by
  unfold refuse_infinite; dsimp only; rw [h]

theorem q4_no_place_apart (op : Operation α) (x y z u z' u' : α) (h : Num.isInfinite z = Num.isInfinite z') :
    op.refuse_no_place ⟨x, y, z, u⟩ = op.refuse_no_place ⟨x, y, z', u'⟩ := by
  unfold Operation.refuse_no_place refuse_infinite; dsimp only; split <;> [rw [h]; rfl]

/-- Only `unitconvert` and `axisswap` do not read the height; an operation of one of them alone lets a missing height through. -/
theorem q4_reads_height (name : String) : reads_height (α := α) name = false ↔ name = "unitconvert" ∨ name = "axisswap" := by
  unfold reads_height
  split <;> simp_all

/-- Of the five steps written in `engine`, `cart` alone says that it computes a height. For the four others the height and the time of a point change nothing to its place in
the plane, nor to its refusal, in both directions; only an infinite height is refused. -/
theorem q4_height_apart (l : LongLat α) (c : Classic α) (n : NativeProjected α) (g : GeocentIdentity α) (t : CartStep α) :
    t.toStep.computes_height = true ∧ ∀ s ∈ [l.toStep, c.toStep, n.toStep, g.toStep], s.computes_height = false ∧
      ∀ (op : Operation α), op.step = s → op.computes_height = false ∧ ∀ x y z u z' u' : α, Num.isInfinite z = Num.isInfinite z' →
        Q4Plane (op.forward ⟨x, y, z, u⟩) = Q4Plane (op.forward ⟨x, y, z', u'⟩) ∧ Q4Plane (op.inverse ⟨x, y, z, u⟩) = Q4Plane (op.inverse ⟨x, y, z', u'⟩) := by
  refine ⟨rfl, ?_⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> refine ⟨rfl, fun op h => ⟨by unfold Operation.computes_height; rw [h]; rfl, fun x y z u z' u' hz => ?_⟩⟩ <;>
    unfold Operation.forward Operation.inverse <;> rw [h, q4_no_place_apart op x y z u z' u' hz] <;>
    (suffices w : _ ∧ _ from ⟨q4_bind_plane _ _ _ fun _ => w.1, q4_bind_plane _ _ _ fun _ => w.2⟩)
  · show Q4Plane (l.forward _) = Q4Plane (l.forward _) ∧ Q4Plane (l.inverse _) = Q4Plane (l.inverse _)
    unfold LongLat.forward LongLat.inverse
    exact ⟨q4_bind_plane _ _ _ fun _ => rfl, by dsimp only; split <;> split <;> rfl⟩
  · show Q4Plane (c.forward _) = Q4Plane (c.forward _) ∧ Q4Plane (c.inverse _) = Q4Plane (c.inverse _)
    unfold Classic.forward Classic.inverse
    have hi := q4_infinite_apart x y z u z' u' hz
    constructor <;> dsimp only <;> split
    · rfl
    · rw [hi]; exact q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => rfl
    · rfl
    · rw [hi]; exact q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => by split <;> split <;> rfl
  · show Q4Plane (n.forward _) = Q4Plane (n.forward _) ∧ Q4Plane (n.inverse _) = Q4Plane (n.inverse _)
    unfold NativeProjected.forward NativeProjected.inverse
    rw [q4_infinite_apart x y z u z' u' hz]
    exact ⟨by dsimp only; split <;> [rfl; exact q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => rfl],
      q4_bind_plane _ _ _ fun _ => q4_bind_plane _ _ _ fun _ => rfl⟩
  · show Q4Plane (g.forward _) = Q4Plane (g.forward _) ∧ Q4Plane (g.inverse _) = Q4Plane (g.inverse _)
    unfold GeocentIdentity.forward GeocentIdentity.inverse
    exact ⟨q4_bind_plane _ _ _ fun _ => rfl, by dsimp only; split <;> split <;> rfl⟩

end ProjModel.Q4Heights
