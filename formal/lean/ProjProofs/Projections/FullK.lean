import ProjProofs.Core.EngineFrame
import ProjProofs.Core.DatumOps
import ProjModel.Gen.engine.datum_ops.s03

/-! # Final round trip of `helmert` from the parameters -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine.datum_ops

open LotC

/-- Whatever `e` answers is an epoch shift in the frame `f`. -/
private def Shifts (f : Gen.engine.Frame ℝ) (e : Except CreateError (Gen.engine.Step ℝ)) : Prop :=
  ∀ st, e = .ok st → ∃ t r te law, st = (EpochShift.new f t r te law).toStep

private theorem shifts_bind {β : Type} (f : Gen.engine.Frame ℝ) (x : Except CreateError β)
    (k : β → Except CreateError (Gen.engine.Step ℝ)) (h : ∀ a, Shifts f (k a)) : Shifts f (x >>= k) := by
  intro st e
  cases x with
  | error _ => cases e
  | ok a => exact h a st e

private theorem shifts_error (f : Gen.engine.Frame ℝ) (e : CreateError) : Shifts f (.error e) := fun _ h => by cases h

private theorem shifts_new (f : Gen.engine.Frame ℝ) (t r : Array ℝ) (te : ℝ) (law : Law ℝ) :
    Shifts f (.ok (EpochShift.new f t r te law).toStep) := fun _ h => by
  cases h; exact ⟨t, r, te, law, rfl⟩

private theorem shifts_ite (f : Gen.engine.Frame ℝ) (c : Prop) [Decidable c]
    (a b : Except CreateError (Gen.engine.Step ℝ)) (ha : Shifts f a) (hb : Shifts f b) : Shifts f (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- A successful `+proj=helmert` is an epoch shift in the frame it was given. -/
theorem helmert_is_shift (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : helmert params f = .ok st) : ∃ t r te law, st = (EpochShift.new f t r te law).toStep := by
  have key : Shifts f (helmert params f) := by
    unfold helmert
    repeat' first
      | exact shifts_new _ _ _ _ _
      | exact shifts_error _ _
      | (refine shifts_bind _ _ _ fun _ => ?_)
      | (refine shifts_ite _ _ _ _ ?_ ?_)
      | split
      | dsimp only
  exact key st h

/-- `+proj=helmert` from the parameters, at an epoch where the law is regular (`+theta` with nonzero scale, or `+exact`
with `1 + s * 1e-6 ≠ 0`): inverse(forward(p)) = p, time included. `s` is the shift built. -/
theorem helmert_final (params : Gen.engine.Params) (frameParams : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (st : Gen.engine.Step ℝ) (hf : Gen.engine.Frame.from_params frameParams = .ok f) (hb : helmert params f = .ok st) :
    ∃ s : EpochShift ℝ, st = s.toStep ∧ ∀ c q : Gen.engine.Coord ℝ, s.regular c.t → st.forward c = .ok q →
      st.inverse q = .ok c := by
  obtain ⟨-, -, -, -, hu, hv, -⟩ := Gen.engine.Frame.from_params_sound frameParams f hf
  obtain ⟨t, r, te, law, rfl⟩ := helmert_is_shift params f st hb
  refine ⟨_, rfl, fun c q hr ok => ?_⟩
  have hfr : (EpochShift.new f t r te law).frame = f := rfl
  refine EpochShift.round_trip _ c q ?_ ?_ hr ok
  · rw [hfr, mul_comm]; exact hu
  · rw [hfr, mul_comm]; exact hv

end ProjModel.Gen.engine.datum_ops
