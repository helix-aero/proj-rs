import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02

/-! # Reading a pipeline: which angular unit an `unitconvert` step declares -/

namespace ProjProofs.ProjTextG6

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

private def conv (inverted : Bool) (a b : String) : PipeStep :=
  { name := "unitconvert", inverted := inverted, params := #[("xy_in", a), ("xy_out", b)] }

/-- The unit a CRS in `u` has. -/
private noncomputable def named (u : String) : UnitOfMeasure ℝ :=
  if u = "rad" then UnitOfMeasure.new "radian" 1 UnitKind.Angular
  else if u = "grad" then UnitOfMeasure.grad else UnitOfMeasure.degree

/-- A step before the projection converts the CRS unit `u` into radians, a step after it converts radians into
`u`; either may be written `+inv` with `xy_in` and `xy_out` exchanged. All four spellings declare the same unit
`u` (degrees, grads or radians). -/
theorem unit_of_pipeline_step (u : String) (hu : u = "deg" ∨ u = "grad" ∨ u = "rad")
    (pre post : PipeStep) :
    angular_unit (α := ℝ) #[conv false u "rad", post] 1 (some 0) = .ok (named u) ∧
    angular_unit (α := ℝ) #[conv true "rad" u, post] 1 (some 0) = .ok (named u) ∧
    angular_unit (α := ℝ) #[pre, conv false "rad" u] 0 (some 1) = .ok (named u) ∧
    angular_unit (α := ℝ) #[pre, conv true u "rad"] 0 (some 1) = .ok (named u) := by
  rcases hu with rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [angular_unit, conv, named, step_value, Rs.idx, pure, Except.pure, bind, Except.bind,
      num_ofScientific]

/-- The wrong direction is refused: a step before the projection that leaves degrees or grads, not radians,
is not read as a unit. -/
theorem unit_step_backwards_refused (u : String) (hu : u = "deg" ∨ u = "grad") (post : PipeStep) :
    ∃ e, angular_unit (α := ℝ) #[conv false "rad" u, post] 1 (some 0) = .error e := by
  rcases hu with rfl | rfl <;> refine ⟨FactoryError.Invalid "unhandled values for xy_in and/or xy_out", ?_⟩ <;>
    norm_num [angular_unit, conv, step_value, Rs.idx, pure, Except.pure, bind, Except.bind] <;> rfl

end ProjProofs.ProjTextG6
