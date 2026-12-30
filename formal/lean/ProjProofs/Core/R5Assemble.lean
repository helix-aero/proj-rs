import ProjProofs.LemmasC
import ProjModel.Gen.crs.s00
import ProjModel.Gen.network_chunks.s04

/-! # The steps between two CRS, in full; the bytes read from a window -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Assemble

open LotC Gen.crs

variable {α : Type} [Num α]

private theorem r5_push (a : Array String) (x : String) : a.push x = a ++ #[x] := by
  apply Array.ext' ; simp

private theorem r5_up (steps : Array String) (b : Bound α) : push_to_angular (α := α) steps b = steps ++ push_to_angular (α := α) #[] b := by
  unfold push_to_angular
  cases b.horizontal <;> cases b.swap <;> by_cases h : Num.abs b.pm_deg > (1.0e-12 : α) <;> simp [h, Id.run, -Array.append_singleton, r5_push, Array.append_assoc]

private theorem r5_down (steps : Array String) (b : Bound α) : push_from_angular (α := α) steps b = steps ++ push_from_angular (α := α) #[] b := by
  unfold push_from_angular
  cases b.horizontal <;> cases b.swap <;> by_cases h : Num.abs b.pm_deg > (1.0e-12 : α) <;> simp [h, Id.run, -Array.append_singleton, r5_push, Array.append_assoc]

private theorem r5_noop (x y : Array String) (h : x = y) :
    (if x.isEmpty = true then (pure (x ++ #["+proj=noop"]) : Id (Array String)) else pure x) = if y.isEmpty = true then #["+proj=noop"] else y := by
  subst h
  by_cases e : x.isEmpty = true
  · rw [ite_eq_left e, ite_eq_left e, Array.isEmpty_iff.1 e]; rfl
  · rw [ite_eq_right e, ite_eq_right e]; rfl

/-- The CRS is geocentric. -/
def r5_geocentric (b : Bound α) : Bool := match b.horizontal with | .Geocentric => true | _ => false

/-- The steps between two CRS through geocentric coordinates. -/
def r5_through (src dst : Bound α) (shift vertical : Option String) : Array String :=
  (if r5_geocentric src then #[] else push_to_angular (α := α) #[] src ++ #[cart_step (α := α) .Forward src.earth]) ++ shift.toArray ++
    (if r5_geocentric dst then #[] else #[cart_step (α := α) .Inverse dst.earth] ++ vertical.toArray ++ push_from_angular (α := α) #[] dst)

/-- The steps between two CRS, all of them and in their order. With a Helmert shift or a geocentric CRS: to angles, to geocentric coordinates, the shift, back to angles on the other ellipsoid, the
height, then to the other CRS; what is already geocentric skips its half. Else: to angles, the grid if there is one, the height, then to the other CRS. With no step at all, one that does nothing.
A grid is not used, nor told, when a CRS is geocentric, and the height is not used when the second one is. -/
theorem r5_assemble (src dst : Bound α) (datum : Option DatumStep) (vertical : Option String) :
    assemble (α := α) src dst datum vertical =
      let all := match datum with
        | some (.Helmert s) => r5_through src dst (some s) vertical
        | some (.HorizontalGrid g) => if r5_geocentric src || r5_geocentric dst then r5_through src dst none vertical
            else push_to_angular (α := α) #[] src ++ #[g] ++ vertical.toArray ++ push_from_angular (α := α) #[] dst
        | none => if r5_geocentric src || r5_geocentric dst then r5_through src dst none vertical
            else push_to_angular (α := α) #[] src ++ vertical.toArray ++ push_from_angular (α := α) #[] dst
      if all.isEmpty then #["+proj=noop"] else all := by
  unfold assemble r5_through r5_geocentric
  have u := fun s => r5_up (α := α) s src
  have d := fun s => r5_down (α := α) s dst
  generalize push_to_angular (α := α) #[] src = up at u ⊢
  generalize push_from_angular (α := α) #[] dst = down at d ⊢
  generalize cart_step (α := α) .Forward src.earth = c1
  generalize cart_step (α := α) .Inverse dst.earth = c2
  cases src.horizontal <;> cases dst.horizontal <;> rcases datum with _ | (_ | _) <;> cases vertical <;>
    simp only [u, d, Id.run, r5_push, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, true_or, or_true, or_false, false_or, ite_true, ite_false,
      Option.toArray_none, Option.toArray_some, Bool.or_true, Bool.true_or, Bool.or_false]
  all_goals
    refine r5_noop _ _ ?_
    simp only [Array.append_empty, Array.empty_append, Array.append_assoc]

end ProjModel.R5Assemble
