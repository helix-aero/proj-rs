import ProjProofs.Reals
import ProjModel.Gen.crs.s01

/-! # Which axis lists of `proj.db` are accepted, and when they are swapped -/

namespace ProjProofs.CrsTextG6

open ProjModel Gen.crs

set_option linter.unusedSimpArgs false

/-- The six accepted pairs of horizontal axes, with whether the pipeline must swap them. -/
def SwapOf : Plane → AxisKind → AxisKind → Bool → Prop
  | .Geographic, .Lat, .Lon, s => s = true
  | .Geographic, .Lon, .Lat, s => s = false
  | .Projected, .North, .East, s => s = true
  | .Projected, .East, .North, s => s = false
  | .Geocentric, .X, .Y, s => s = false
  | .Geocentric, .Y, .X, s => s = true
  | _, _, _, _ => False

/-- The third axis a CRS may carry: `Z` for geocentric, height or `Z` otherwise. -/
def ThirdOk : Plane → AxisKind → Prop
  | .Geocentric, k => k = .Z
  | _, k => k = .Up ∨ k = .Z

/-- `axis_swap` answers exactly for two horizontal axes of the plane, optionally followed by one legal third
axis, and the answer is "swap" exactly for latitude first, northing first, or `Y` before `X`. Every other
list (too short, too long, wrong kinds) is refused. -/
theorem axis_swap_accepts (axes : List AxisKind) (plane : Plane) (s : Bool) :
    axis_swap (α := ℝ) axes.toArray plane = .ok s ↔
      (∃ a b, SwapOf plane a b s ∧ (axes = [a, b] ∨ ∃ c, ThirdOk plane c ∧ axes = [a, b, c])) := by
  rcases axes with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases plane <;> simp [axis_swap, Rs.getO, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
  · cases plane <;> cases a <;> simp [axis_swap, Rs.getO, bind, Except.bind, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw]
  · rcases rest with _ | ⟨c, _ | ⟨d, more⟩⟩
    · have pair : axis_swap (α := ℝ) [a, b].toArray plane = .ok s ↔ SwapOf plane a b s := by
        cases plane <;> cases a <;> cases b <;>
          simp [axis_swap, Rs.getO, SwapOf, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] <;> exact eq_comm
      rw [pair]
      constructor
      · intro h
        exact ⟨a, b, h, .inl rfl⟩
      · rintro ⟨x, y, h, e | ⟨z, _, e⟩⟩
        · simp only [List.cons.injEq, and_true] at e
          obtain ⟨rfl, rfl⟩ := e
          exact h
        · simp at e
    · have three : axis_swap (α := ℝ) [a, b, c].toArray plane = .ok s ↔ SwapOf plane a b s ∧ ThirdOk plane c := by
        cases plane <;> cases c <;>
          simp [axis_swap, Rs.getO, SwapOf, ThirdOk, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] <;> cases a <;> cases b <;> simp <;> exact eq_comm
      rw [three]
      constructor
      · rintro ⟨h, k⟩
        exact ⟨a, b, h, .inr ⟨c, k, rfl⟩⟩
      · rintro ⟨x, y, h, e' | ⟨z, k, e'⟩⟩
        · simp at e'
        · simp only [List.cons.injEq, and_true] at e'
          obtain ⟨rfl, rfl, rfl⟩ := e'
          exact ⟨h, k⟩
    · have h : (3 : Int) < Int.ofNat (a :: b :: c :: d :: more).toArray.size := by
        simp; omega
      constructor
      · intro hs
        exfalso
        revert hs
        have g0 : Rs.getO (a :: b :: c :: d :: more).toArray (0 : Int) = some a := by simp [Rs.getO]
        have g1 : Rs.getO (a :: b :: c :: d :: more).toArray (1 : Int) = some b := by simp [Rs.getO]
        have g2 : Rs.getO (a :: b :: c :: d :: more).toArray (2 : Int) = some c := by simp [Rs.getO]
        unfold axis_swap
        simp only [g0, g1, g2, if_pos h]
        intro hs
        repeat' split at hs
        all_goals
          simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      · rintro ⟨x, y, _, h | ⟨z, _, h⟩⟩ <;> simp at h

end ProjProofs.CrsTextG6
