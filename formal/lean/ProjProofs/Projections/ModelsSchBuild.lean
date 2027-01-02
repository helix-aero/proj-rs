import ProjProofs.Projections.Sch
import ProjProofs.LemmasC
import ProjModel.Gen.projections.sch.s02

/-! # `sch`: what `build` stores is what the round trip assumes -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.sch

open Real LemmasB LotC Gen.engine

/-- A successful `build` gives a `Sch` step whose constants satisfy `Sch.Built`, the hypothesis of `Sch.round_trip`:
a sphere of the positive radius `rcurv`, a rotation of the nine-number form, and a three-number offset. -/
theorem build_built (params : Params) (frame : Frame ℝ) (st : Step ℝ) (h : build "sch" params frame = .ok (some st)) :
    ∃ o : Sch ℝ, st = o.toStep ∧ o.frame = frame ∧ o.Built := by
  unfold build at h
  simp only [ne_eq, not_true, ite_false] at h
  cases h1 : Params.radians (α := ℝ) params "plat_0" with
  | error e => simp [h1, bind, Except.bind, pure, Except.pure] at h
  | ok o1 =>
  cases o1 with
  | none => simp [h1, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  | some plat =>
  cases h2 : Params.radians (α := ℝ) params "plon_0" with
  | error e => simp [h1, h2, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  | ok o2 =>
  cases o2 with
  | none => simp [h1, h2, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  | some plon =>
  cases h3 : Params.radians (α := ℝ) params "phdg_0" with
  | error e => simp [h1, h2, h3, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  | ok o3 =>
  cases o3 with
  | none => simp [h1, h2, h3, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  | some phdg =>
  cases h4 : Params.number (α := ℝ) params "h_0" with
  | error e => simp [h1, h2, h3, h4, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  | ok o4 =>
  simp only [h1, h2, h3, h4, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
  generalize hr : o4.getD (0.0 : ℝ) + _ = rcurv at h
  cases ht : Gen.ellipsoid.Ellipsoid.try_from_a_es rcurv (0.0 : ℝ) with
  | error e => simp [ht, Except.mapError] at h
  | ok sphere =>
  simp only [ht, Except.mapError, Except.ok.injEq, Option.some.injEq] at h
  have s : 0 < rcurv ∧ sphere.a = rcurv ∧ sphere.es = 0 ∧ sphere.f = 0 ∧ sphere.ra = 1 / rcurv := by
    unfold Gen.ellipsoid.Ellipsoid.try_from_a_es at ht
    simp only [num_isFinite, not_true, or_self, ite_false, num_le] at ht
    split_ifs at ht with a b c
    all_goals simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq,
      reduceCtorEq] at ht
    all_goals
      subst ht
      refine ⟨?_, rfl, by num_goal, ?_, by num_goal⟩
      · rw [show (0.0 : ℝ) = 0 by norm_num] at a; exact not_le.mp a
      · first
          | (show (0.0 : ℝ) = 0; norm_num)
          | exact absurd (show Num.eq (0.0 : ℝ) (0.0 : ℝ) from rfl) ‹_›
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  refine ⟨_, h.symm, rfl, ?_⟩
  exact ⟨s2, s1, s3, s4, s5, ⟨plat, plon, phdg, rfl⟩, ⟨_, _, _, rfl⟩⟩

end ProjModel.Gen.projections.sch
