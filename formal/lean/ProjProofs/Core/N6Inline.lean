import ProjProofs.LemmasC
import ProjModel.Gen.crs.s00

/-! # `crs`: a pipeline of a dictionary put in another one

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Inline

open Gen.crs LotC

variable {α : Type} [Num α]

theorem push_all (l : List String) (out : Array String) :
    Id.run (forIn l out fun w s => (ForInStep.yield (s.push w) : Id _)) = out ++ l.toArray := by
  induction l generalizing out with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, id_bind]
    exact (ih (out.push a)).trans (by apply Array.toList_inj.1; simp)

/-- One step written in the other pipeline: `+step`, then `+inv` when the step goes the other way than it did, its own
words without `inv`, and the words shared by all the steps. -/
def block (back : Bool) (shared w : Array String) : List String :=
  "+step" :: ((if is_inverted (α := α) w ≠ back then ["+inv"] else []) ++ (w.filter fun x => decide (bare (α := α) x ≠ "inv")).toList ++ shared.toList)

theorem block_loop (back : Bool) (shared : Array String) (l : List (Array String)) (out : Array String) :
    Id.run (forIn l out fun w s =>
      if is_inverted (α := α) w ≠ back then
        (ForInStep.yield (Id.run (forIn (w.filter fun x => decide (bare (α := α) x ≠ "inv")) ((s.push "+step").push "+inv") fun x r => ForInStep.yield (r.push x)) ++ shared) : Id _)
      else ForInStep.yield (Id.run (forIn (w.filter fun x => decide (bare (α := α) x ≠ "inv")) (s.push "+step") fun x r => ForInStep.yield (r.push x)) ++ shared)) =
      out ++ (l.flatMap (block (α := α) back shared)).toArray := by
  induction l generalizing out with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons, id_bind]
    by_cases c : is_inverted (α := α) a ≠ back
    · rw [if_pos c]
      refine (ih _).trans ?_
      have e := push_all (a.filter fun x => decide (bare (α := α) x ≠ "inv")).toList ((out.push "+step").push "+inv")
      rw [Array.forIn_toList] at e
      rw [e]
      apply Array.toList_inj.1
      unfold block
      simp [c]
    · rw [if_neg c]
      refine (ih _).trans ?_
      have e := push_all (a.filter fun x => decide (bare (α := α) x ≠ "inv")).toList (out.push "+step")
      rw [Array.forIn_toList] at e
      rw [e]
      apply Array.toList_inj.1
      unfold block
      simp [c]

/-- The words shared by the steps: those of the call, those before the first step, those of the header, without `inv`. -/
def shared (s own header : Array String) : Array String :=
  ((own ++ Rs.idx (split_steps (α := α) s) 0) ++ header).filter fun w => !(match bare (α := α) w with | "inv" | "proj=pipeline" => true | _ => false)

/-- A pipeline of a dictionary called inside another one: its steps are written one after the other. Called the way it was
written, they keep their order and their directions; called the other way, they come in the reverse order and each one goes
the other way. -/
theorem n6_inlined_steps (s own header : Array String) :
    let back := decide (is_inverted (α := α) own ≠ is_inverted (α := α) (Rs.idx (split_steps (α := α) s) 0))
    let steps := (split_steps (α := α) s).toList.tail
    (inlined_steps (α := α) s own header).toList =
      (if back = true then steps.reverse else steps).flatMap (block (α := α) back (shared (α := α) s own header)) := by
  intro back steps
  unfold inlined_steps
  simp only [id_run, id_pure, id_bind]
  have m : ∀ a : Array String, a.map (fun x => x) = a := fun a => Array.map_id' a
  simp only [m]
  have sl : (Rs.slice (split_steps (α := α) s) 1 (Int.ofNat (split_steps (α := α) s).size)).toList = steps := by
    simp [steps, Rs.slice, List.extract_eq_take_drop]
  by_cases c : decide (is_inverted (α := α) own ≠ is_inverted (α := α) (Rs.idx (split_steps (α := α) s) 0)) = true
  · rw [if_pos c, if_pos c, ← Array.forIn_toList, Array.toList_reverse, sl]
    have := block_loop (α := α) back (shared (α := α) s own header) steps.reverse #[]
    exact (congrArg Array.toList this).trans (by simp)
  · rw [if_neg c, if_neg c, ← Array.forIn_toList, sl]
    have := block_loop (α := α) back (shared (α := α) s own header) steps #[]
    exact (congrArg Array.toList this).trans (by simp)

end ProjModel.N6Inline
