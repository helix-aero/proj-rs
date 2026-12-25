import ProjProofs.Core.PipelineRules

/-! # `iso19111::pipeline`: chains on which the rules are wrong -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC

/-- `set v_4=X +omit_inv` then `set v_4=X`, first in the chain: the rule answers 0 as the place to go on from, and the next round
reads the step before 0. The Rust panics there; PROJ goes on from the second step. -/
theorem late_epoch_goes_to_zero (v : String) :
    adjacent_rule (α := ℝ) #[⟨"set", false, #[⟨"v_4", v⟩, ⟨"omit_inv", ""⟩]⟩, ⟨"set", false, #[⟨"v_4", v⟩]⟩] 1 =
      (some 0, #[⟨"set", false, #[⟨"v_4", v⟩]⟩]) := by
  simp [adjacent_rule, unitconvert_rewrite, epoch_then_omit_fwd, omit_inv_then_epoch, Param.is, Param.keyed, Rs.idx]

/-- `pop v_3` then `push v_3` go, but the pair puts the height of the stack in the point (PROJ says so: "almost, a no-op"). -/
theorem pop_push_goes : adjacent_rule (α := ℝ) #[⟨"pop", false, #[⟨"v_3", ""⟩]⟩, ⟨"push", false, #[⟨"v_3", ""⟩]⟩] 1 = (some 1, #[]) ∧
    pushOne "v_3" (popOne "v_3" ((0, 0, 1), 0, fun _ => [2])) ≠ ((0, 0, 1), 0, fun _ => [2]) := by
  constructor
  · simp [adjacent_rule, unitconvert_rewrite, one_param_same_key, delete_pair, back_up, Rs.imax, Rs.imin, Rs.slice, Param.is, Param.keyed, Rs.idx]
  · intro h
    have := congrArg (fun q : Pt => q.1.2.2) h
    simp [pushOne, popOne, putAxis] at this

theorem towgs84_is_no_number : (Rs.parseF "100,200,300" : Except Unit ℝ) = .error () := by
  rfl

/-- Two Helmert steps with the same text that is not a number (`+towgs84=100,200,300`, for one) are taken for a step and its
inverse, and both go: the shift is lost. PROJ stops there (`c_locale_stod` throws) and keeps the two steps. -/
theorem helmert_text_cancels (k v : String) (h1 : k ≠ "convention") (h2 : k ≠ "t_epoch") (h3 : k ≠ "t_obs")
    (hv : (Rs.parseF v : Except Unit ℝ) = .error ()) :
    adjacent_rule (α := ℝ) #[⟨"helmert", false, #[⟨k, v⟩]⟩, ⟨"helmert", false, #[⟨k, v⟩]⟩] 1 = (some 1, #[]) := by
  simp [adjacent_rule, unitconvert_rewrite, rotations_cancel_same_direction, same_keys, delete_pair, back_up, Rs.imax, Rs.imin,
    Rs.slice, Param.is, Param.keyed, Rs.idx, hv, Except.toOption]

/-- A chain of one step with `+omit_fwd` is written as the bare step, that runs. PROJ writes `+proj=pipeline +step` in front as
soon as the step has `omit_fwd` or `omit_inv` (`PROJStringFormatter::toString`), and the step is skipped. -/
theorem omitted_step_runs : PipelineFormatter.render (α := ℝ)
    { (default : PipelineFormatter) with steps := #[⟨"affine", false, #[⟨"xoff", "1"⟩, ⟨"omit_fwd", ""⟩]⟩] } ProjStringLayout.Single =
    "+proj=affine +xoff=1 +omit_fwd" := by
  rfl

end ProjModel.Gen.iso19111.pipeline.rules
