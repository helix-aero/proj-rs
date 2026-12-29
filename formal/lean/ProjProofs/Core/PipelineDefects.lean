import ProjProofs.Core.PipelineRules

/-! # `iso19111::pipeline`: chains on which the rules were wrong, or are as in PROJ -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC

/-- `set v_4=X +omit_inv` then `set v_4=X`, first in the chain: the first goes, and the place to go on from is the second step,
as in PROJ. The caller subtracts 1 from it. -/
theorem late_epoch_goes_to_one (v : String) :
    adjacent_rule (α := ℝ) #[⟨"set", false, #[⟨"v_4", v⟩, ⟨"omit_inv", ""⟩]⟩, ⟨"set", false, #[⟨"v_4", v⟩]⟩] 1 =
      (some 1, #[⟨"set", false, #[⟨"v_4", v⟩]⟩]) := by
  simp [adjacent_rule, unitconvert_rewrite, epoch_then_omit_fwd, omit_inv_then_epoch, Param.is, Param.keyed, Rs.idx, Rs.imax]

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

/-- A Helmert step with a parameter that is not a number (`+towgs84=100,200,300`, for one) cancels with no step: a step and its
inverse are told by opposite numbers. -/
theorem helmert_text_stays (k v : String) (c : Step) (h1 : k ≠ "convention") (h2 : k ≠ "t_epoch") (h3 : k ≠ "t_obs")
    (hv : (Rs.parseF v : Except Unit ℝ) = .error ()) (p : Step) (hp : ⟨k, v⟩ ∈ p.params) :
    rotations_cancel_same_direction (α := ℝ) p c = false := by
  unfold rotations_cancel_same_direction
  rw [Array.all_eq_false']
  exact ⟨_, hp, by simp [opposite, hv]⟩

/-- A chain of one step with `+omit_fwd` is written as a pipeline, so that the step is skipped, as in PROJ
(`PROJStringFormatter::toString`). -/
theorem omitted_step_is_a_pipeline : PipelineFormatter.render (α := ℝ)
    { (default : PipelineFormatter) with steps := #[⟨"affine", false, #[⟨"xoff", "1"⟩, ⟨"omit_fwd", ""⟩]⟩] } ProjStringLayout.Single =
    "+proj=pipeline +step +proj=affine +xoff=1 +omit_fwd" := by
  decide +kernel

end ProjModel.Gen.iso19111.pipeline.rules
