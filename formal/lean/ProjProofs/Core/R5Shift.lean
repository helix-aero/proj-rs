import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # The numbers of a datum shift; the two sides of a topocentric CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Shift

open LotC Gen.crs

variable {α : Type} [Num α]

/-- The words of a topocentric CRS that say what it is, `proj=...` and `type=crs`. -/
def r5_says_what (w : String) : Bool :=
  Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "proj=") || decide (Rs.trimStartMatches w (Rs.pChar '+') = "type=crs")

private theorem r5_two_sides (l : List String) (a b : Array String) :
    (forIn l (a, b) (fun token (s : Array String × Array String) =>
      if Rs.startsWith (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pStr "proj=") = true ∨ Rs.trimStartMatches token (Rs.pChar '+') = "type=crs" then
        (pure (ForInStep.yield (s.1, s.2)) : Except Gen.proj.ProjCreateError _)
      else if is_ellipsoid_key (α := α) (Rs.trimStartMatches token (Rs.pChar '+')) = true then pure (ForInStep.yield (s.1.push token, s.2))
      else pure (ForInStep.yield (s.1, s.2.push token)))) =
    .ok (a ++ ((l.filter fun w => !r5_says_what w).filter fun w => is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))).toArray,
      b ++ ((l.filter fun w => !r5_says_what w).filter fun w => !is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))).toArray) := by
  induction l generalizing a b with
  | nil => simp; rfl
  | cons w l ih =>
    rw [List.forIn_cons]
    by_cases s : Rs.startsWith (Rs.trimStartMatches w (Rs.pChar '+')) (Rs.pStr "proj=") = true ∨ Rs.trimStartMatches w (Rs.pChar '+') = "type=crs"
    · have e : r5_says_what w = true := by
        unfold r5_says_what
        rcases s with s | s <;> simp [s]
      rw [ite_eq_left s]
      refine (ih a b).trans ?_
      simp [List.filter_cons, e]
    · have e : r5_says_what w = false := by
        unfold r5_says_what
        rw [not_or] at s
        simp [s.1, s.2]
      rw [ite_eq_right s]
      cases k : is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+')) with
      | true =>
        refine (ih (a.push w) b).trans ?_
        simp [List.filter_cons, e, k]
      | false =>
        refine (ih a (b.push w)).trans ?_
        simp [List.filter_cons, e, k]

/-- A topocentric CRS is accepted exactly when the pipeline it stands for can be built: `cart` then `topocentric`, the words that give the shape of the Earth being for the whole and the others,
in their order, for the origin; the words that say what it is are left out. -/
theorem r5_check_topocentric (definition : String) :
    let kept := (Rs.words definition).toList.filter fun w => !r5_says_what w
    let shape := kept.filter fun w => is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))
    let origin := kept.filter fun w => !is_ellipsoid_key (α := α) (Rs.trimStartMatches w (Rs.pChar '+'))
    check_topocentric (α := α) definition = .ok () ↔ ∃ op, Gen.engine.Operation.create (α := α)
      ("+proj=pipeline " ++ Rs.join shape.toArray " " ++ " +step +proj=cart +step +proj=topocentric " ++ Rs.join origin.toArray " ") = .ok op := by
  intro kept shape origin
  unfold check_topocentric
  have k := r5_two_sides (α := α) (Rs.words definition).toList #[] #[]
  rw [Array.forIn_toList] at k
  dsimp only
  rw [k, except_bind_ok]
  dsimp only
  rw [Array.empty_append, Array.empty_append]
  cases Gen.engine.Operation.create (α := α)
      ("+proj=pipeline " ++ Rs.join shape.toArray " " ++ " +step +proj=cart +step +proj=topocentric " ++ Rs.join origin.toArray " ") with
  | error e => exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
  | ok op => exact ⟨fun _ => ⟨op, rfl⟩, fun _ => rfl⟩

end ProjModel.R5Shift
