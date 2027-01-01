import ProjProofs.Core.Infinite
import ProjProofs.Core.DatumOneByOne
import ProjModel.Gen.engine.classic_batch.s01
import ProjModel.Gen.engine.s03

/-! # The batch calls of the engine give point by point what the single calls give -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.engine

open LotC

theorem BoundsB.classic_one_by_one (coords : Array (Coord ℝ)) (failed : Array (Option TransformError))
    (step : Coord ℝ → Except TransformError (Coord ℝ)) :
    classic_batch.one_by_one coords failed step = legacy.one_by_one coords failed step := rfl

/-- What a batch call owes the caller: same lengths, and in each place what the single call gives. -/
def PointByPoint (step : Coord ℝ → Except TransformError (Coord ℝ)) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (out : Array (Coord ℝ) × Array (Option TransformError)) : Prop :=
  out.1.size = coords.size ∧ out.2.size = failed.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
    Treated step (Rs.idx coords j) (Rs.idx failed j) (Rs.idx out.1 j) (Rs.idx out.2 j)

theorem BoundsB.step_forward_batch (s : Step ℝ) (coords : Array (Coord ℝ)) (failed : Array (Option TransformError))
    (hl : coords.size = failed.size) :
    PointByPoint s.forward coords failed (Step.forward_batch' s coords failed) :=
  legacy.one_by_one_pointwise coords failed s.forward hl

theorem BoundsB.step_inverse_batch (s : Step ℝ) (coords : Array (Coord ℝ)) (failed : Array (Option TransformError))
    (hl : coords.size = failed.size) :
    PointByPoint s.inverse coords failed (Step.inverse_batch' s coords failed) :=
  legacy.one_by_one_pointwise coords failed s.inverse hl

/-- A classic step without a vector kernel: the forward batch is the single forward, point by point. -/
theorem Classic.forward_batch_scalar (self : Classic ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size) (hb : self.batch.isNone = true) :
    PointByPoint self.forward coords failed (Classic.forward_batch self coords failed) := by
  have v : Classic.vectorized self = none := by
    unfold Classic.vectorized
    cases h : self.batch with
    | none => rfl
    | some b => rw [h] at hb; simp at hb
  have e : Classic.forward_batch self coords failed = classic_batch.one_by_one coords failed self.forward := by
    unfold Classic.forward_batch
    rw [v]
    rfl
  rw [e]
  exact legacy.one_by_one_pointwise coords failed self.forward hl

theorem Classic.inverse_batch_scalar (self : Classic ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size) (hb : self.batch.isNone = true) :
    PointByPoint self.inverse coords failed (Classic.inverse_batch self coords failed) := by
  have v : Classic.vectorized self = none := by
    unfold Classic.vectorized
    cases h : self.batch with
    | none => rfl
    | some b => rw [h] at hb; simp at hb
  have e : Classic.inverse_batch self coords failed = classic_batch.one_by_one coords failed self.inverse := by
    unfold Classic.inverse_batch
    rw [v]
    rfl
  rw [e]
  exact legacy.one_by_one_pointwise coords failed self.inverse hl

/-- A pipeline whose points must go one at a time through the stack: the batch is the single call. -/
theorem Pipeline.forward_batch_stacked (self : Pipeline ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size)
    (hs : self.uses_stack = true ∧ ¬ self.batch_stack_forward = true) :
    PointByPoint (Pipeline.forward self) coords failed (Pipeline.forward_batch self coords failed) := by
  have e : Pipeline.forward_batch self coords failed
      = legacy.one_by_one coords failed (Pipeline.forward self) := by
    unfold Pipeline.forward_batch legacy.one_by_one
    rw [if_pos hs]
    rfl
  rw [e]
  exact legacy.one_by_one_pointwise coords failed _ hl

theorem Pipeline.inverse_batch_stacked (self : Pipeline ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size)
    (hs : self.uses_stack = true ∧ ¬ self.batch_stack_inverse = true) :
    PointByPoint (Pipeline.inverse self) coords failed (Pipeline.inverse_batch self coords failed) := by
  have e : Pipeline.inverse_batch self coords failed
      = legacy.one_by_one coords failed (Pipeline.inverse self) := by
    unfold Pipeline.inverse_batch legacy.one_by_one
    rw [if_pos hs]
    rfl
  rw [e]
  exact legacy.one_by_one_pointwise coords failed _ hl

end ProjModel.Gen.engine
