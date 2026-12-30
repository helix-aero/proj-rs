import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.s2.s02

/-! Building a projection of the simple families: unknown names, and the parameters that are refused. -/

namespace ProjModel.Gen.projections
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- A name with no line in the table of keys of a family is not built by it, and that is no error: the next family
is asked. -/
theorem m7_unknown_names (name : String) (p : Gen.engine.Params) (f : Gen.engine.Frame α) :
    (simple.extra_keys (α := α) name = none → simple.build name p f = .ok none) ∧
    (sphere2.extra_keys (α := α) name = none → sphere2.build name p f = .ok none) ∧
    (s2.extra_keys (α := α) name = none → s2.build name p f = .ok none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold simple.extra_keys at h
    unfold simple.build
    split at h <;> simp_all [Id.run, pure, Except.pure]
  · intro h
    unfold sphere2.extra_keys at h
    unfold sphere2.build
    split at h <;> simp_all [Id.run, pure, Except.pure]
  · intro h
    unfold s2.extra_keys at h
    unfold s2.build
    split at h <;> simp_all

/-- `urmfps` needs `+n`; `gn_sinu` needs `+n` and `+m`, and asks for `+n` first. -/
theorem m7_missing_n (p : Gen.engine.Params) (f : Gen.engine.Frame α) :
    (p.flag (α := α) "n" = false →
      sphere2.build "urmfps" p f = .error (Gen.engine.CreateError.MissingArgument "n") ∧
      sphere2.build "gn_sinu" p f = .error (Gen.engine.CreateError.MissingArgument "n")) ∧
    (p.flag (α := α) "n" = true → p.flag (α := α) "m" = false →
      sphere2.build "gn_sinu" p f = .error (Gen.engine.CreateError.MissingArgument "m")) := by
  unfold sphere2.build
  refine ⟨fun h => ⟨?_, ?_⟩, fun h g => ?_⟩
  · simp [h]
  · simp [h]
  · simp [h, g]

/-- `fouc_s` takes `+n` from 0 to 1, ends included, and refuses it outside. -/
theorem m7_fouc_s_range (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (n : ℝ)
    (h : p.number (α := ℝ) "n" = .ok (some n)) :
    (n < 0 ∨ 1 < n → simple.build "fouc_s" p f = .error (Gen.engine.CreateError.IllegalValue "n")) ∧
    (0 ≤ n → n ≤ 1 → ∃ s, simple.build "fouc_s" p f = .ok (some s)) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  unfold simple.build
  simp only [h]
  constructor
  · intro c
    have c' : ¬ (0 ≤ n ∧ n ≤ 1) := by rintro ⟨a, b⟩; rcases c with c | c <;> linarith
    simp [z, o]
    intro a
    have : ¬ n ≤ 1 := fun b => c' ⟨a, b⟩
    simp [this]
  · intro a b
    simp [z, o, a, not_lt.mpr b, simple.unit]

end ProjModel.Gen.projections
