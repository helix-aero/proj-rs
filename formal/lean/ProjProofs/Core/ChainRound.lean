import ProjProofs.LemmasC
import ProjProofs.Core.Plan
import ProjModel.Gen.engine.s03
import ProjProofs.Projections.Conversions
import ProjProofs.Projections.Axisswap

/-! # If every step comes back, the pipeline comes back -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.engine.plan

open LotC

/-- Along the path of `c` through `l`, run with direction `b`, each step is undone by the opposite direction.
Nothing is asked of a step away from the points that reach it. -/
def Undone (b : Bool) : List (PipeStep ℝ) → Coord ℝ → Prop
  | [], _ => True
  | s :: t, c => ∀ d, stepPoint b c s = .ok d → stepPoint (!b) d s = .ok c ∧ Undone b t d

theorem fold_undone (b : Bool) (l : List (PipeStep ℝ)) (c e : Coord ℝ) (hu : Undone b l c)
    (h : l.foldlM (stepPoint b) c = .ok e) : l.reverse.foldlM (stepPoint (!b)) e = .ok c := by
  induction l generalizing c with
  | nil =>
    cases h; rfl
  | cons s t ih =>
    rw [List.foldlM_cons] at h
    cases hd : stepPoint b c s with
    | error err => rw [hd] at h; cases h
    | ok d =>
      rw [hd] at h
      obtain ⟨back, rest⟩ := hu d hd
      rw [List.reverse_cons, List.foldlM_append, ih d rest h]
      show [s].foldlM (stepPoint (!b)) d = .ok c
      simp only [List.foldlM_cons, List.foldlM_nil, back]
      rfl

/-- With `omit_fwd` and `omit_inv` set together or not at all, the inverse chain is the forward one reversed. -/
theorem ordered_reverse (steps : Array (PipeStep ℝ)) (ho : ∀ s ∈ steps, s.omit_fwd = s.omit_inv) :
    (ordered steps true).toList = (ordered steps false).toList.reverse := by
  unfold ordered
  simp only [if_true, Bool.false_eq_true, if_false, Array.toList_filter, Array.toList_reverse, List.filter_reverse]
  congr 1
  apply List.filter_congr
  intro s hs
  rw [ho s (by simpa using hs)]

/-- Forward then inverse of a pipeline without stack gives the point back when every step does along the way. -/
theorem pipeline_round_trip (p : Pipeline ℝ) (hf : p.forward_plan = plan p.steps false)
    (hi : p.inverse_plan = plan p.steps true) (hu : p.uses_stack = false) (haff : ∀ s ∈ p.steps, Faithful s.inner)
    (ho : ∀ s ∈ p.steps, s.omit_fwd = s.omit_inv) (c e : Coord ℝ)
    (hs : Undone false (ordered p.steps false).toList c) (h : p.forward c = .ok e) : p.inverse e = .ok c := by
  have fw : p.forward c = run p.forward_plan c := by
    unfold Pipeline.forward
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  have bw : p.inverse e = run p.inverse_plan e := by
    unfold Pipeline.inverse
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  rw [fw, hf, plan_correct p.steps false haff] at h
  rw [bw, hi, plan_correct p.steps true haff, ordered_reverse _ ho]
  exact fold_undone false _ c e hs h

/-- And inverse then forward. -/
theorem pipeline_round_trip_inverse (p : Pipeline ℝ) (hf : p.forward_plan = plan p.steps false)
    (hi : p.inverse_plan = plan p.steps true) (hu : p.uses_stack = false) (haff : ∀ s ∈ p.steps, Faithful s.inner)
    (ho : ∀ s ∈ p.steps, s.omit_fwd = s.omit_inv) (c e : Coord ℝ)
    (hs : Undone true (ordered p.steps true).toList c) (h : p.inverse c = .ok e) : p.forward e = .ok c := by
  have fw : p.forward e = run p.forward_plan e := by
    unfold Pipeline.forward
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  have bw : p.inverse c = run p.inverse_plan c := by
    unfold Pipeline.inverse
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  rw [bw, hi, plan_correct p.steps true haff] at h
  rw [fw, hf, plan_correct p.steps false haff,
    show (ordered p.steps false).toList = (ordered p.steps true).toList.reverse by
      rw [ordered_reverse _ ho, List.reverse_reverse]]
  exact fold_undone true _ c e hs h

/-- The error of a pipeline is the error of the first step that refuses the point reaching it. -/
theorem pipeline_first_error (p : Pipeline ℝ) (hf : p.forward_plan = plan p.steps false) (hu : p.uses_stack = false)
    (haff : ∀ s ∈ p.steps, Faithful s.inner) (c d : Coord ℝ) (pre post : List (PipeStep ℝ)) (s : PipeStep ℝ)
    (err : TransformError) (hsplit : (ordered p.steps false).toList = pre ++ s :: post)
    (hpre : pre.foldlM (stepPoint false) c = .ok d) (herr : stepPoint false d s = .error err) :
    p.forward c = .error err := by
  have fw : p.forward c = run p.forward_plan c := by
    unfold Pipeline.forward
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  rw [fw, hf, plan_correct p.steps false haff, hsplit, List.foldlM_append, hpre]
  show (s :: post).foldlM (stepPoint false) d = _
  rw [List.foldlM_cons, herr]
  rfl

end ProjModel.Gen.engine.plan

/-! ## Chains of `axisswap` and `unitconvert` of any length -/

namespace ProjModel.Gen.engine.plan

open LotC
open ProjModel.Gen.projections.axisswap ProjModel.Gen.projections.conversions

/-- A step that is an `axisswap` (either way round), or a plain (no `+inv`) `unitconvert` of lengths or angles that
does not start from radians and carries no time unit; into radians, only with the default vertical frame and no `+lon_wrap`. -/
def UnitsOrAxes (s : PipeStep ℝ) : Prop :=
  (∃ a : AxisSwap ℝ, a.Valid ∧ s.inner = a.toStep) ∨
  (∃ u : UnitConvert ℝ, s.inner = u.toStep ∧ s.inverted = false ∧ u.xy_factor ≠ 0 ∧ u.z_factor ≠ 0 ∧
    u.t_in = none ∧ u.t_out = none ∧ (u.right = .Radians → u.vfr_meter = 1 ∧ u.z0 = 0 ∧ u.lon_wrap = none) ∧ u.left ≠ .Radians)

theorem UnitsOrAxes.faithful (s : PipeStep ℝ) (h : UnitsOrAxes s) : Faithful s.inner := by
  rcases h with ⟨a, ha, e⟩ | ⟨u, e, -⟩
  · rw [e]; exact AxisSwap.affine_faithful a ha
  · rw [e]; exact UnitConvert.affine_faithful u

private theorem chain_step (s : PipeStep ℝ) (h : UnitsOrAxes s) (c : Coord ℝ) :
    ∃ d, stepPoint false c s = .ok d ∧ stepPoint true d s = .ok c := by
  rcases h with ⟨a, ha, e⟩ | ⟨u, e, hi, hx, hz, ti, tu, hr, hl⟩
  · have f (p : Coord ℝ) : s.inner.forward p = .ok (a.permute p false) := by rw [e]; rfl
    have g (p : Coord ℝ) : s.inner.inverse p = .ok (a.permute p true) := by rw [e]; rfl
    have rt := AxisSwap.round_trip a ha c
    cases hi : s.inverted
    · refine ⟨a.permute c false, ?_, ?_⟩
      · simp [stepPoint, hi, f]
      · simp [stepPoint, hi, g, rt.1]
    · refine ⟨a.permute c true, ?_, ?_⟩
      · simp [stepPoint, hi, g]
      · simp [stepPoint, hi, f, rt.2]
  · have f (p : Coord ℝ) : s.inner.forward p = u.forward p := by rw [e]; rfl
    have g (p : Coord ℝ) : s.inner.inverse p = u.inverse p := by rw [e]; rfl
    obtain ⟨d, hd⟩ : ∃ d, u.forward c = .ok d := by
      unfold UnitConvert.forward UnitConvert.convert convert_time
      simp only [num_isFinite, not_true_eq_false, if_false, ti, tu, bind, Except.bind, pure, Except.pure]
      split_ifs <;> exact ⟨_, rfl⟩
    refine ⟨d, ?_, ?_⟩
    · simp [stepPoint, hi, f, hd]
    · simp only [stepPoint, hi, Bool.false_eq_true, ne_eq, not_false_eq_true, if_true, g]
      exact UnitConvert.round_trip u c d hx hz ti tu hr (fun h => absurd h hl) hd

private theorem chain_undone (l : List (PipeStep ℝ)) (h : ∀ s ∈ l, UnitsOrAxes s) (c : Coord ℝ) :
    Undone false l c ∧ ∃ e, l.foldlM (stepPoint false) c = .ok e := by
  induction l generalizing c with
  | nil => exact ⟨trivial, c, rfl⟩
  | cons s t ih =>
    obtain ⟨d, h1, h2⟩ := chain_step s (h s (by simp)) c
    obtain ⟨u, e, he⟩ := ih (fun s hs => h s (by simp [hs])) d
    refine ⟨?_, e, ?_⟩
    · intro d' hd'
      rw [h1] at hd'
      cases hd'
      exact ⟨h2, u⟩
    · rw [List.foldlM_cons, h1]
      exact he

/-- A pipeline of any number of such steps answers every point, and its inverse gives the point back exactly. -/
theorem units_axes_pipeline_round_trip (p : Pipeline ℝ) (hf : p.forward_plan = plan p.steps false)
    (hi : p.inverse_plan = plan p.steps true) (hu : p.uses_stack = false) (h : ∀ s ∈ p.steps, UnitsOrAxes s)
    (ho : ∀ s ∈ p.steps, s.omit_fwd = s.omit_inv) (c : Coord ℝ) :
    ∃ e, p.forward c = .ok e ∧ p.inverse e = .ok c := by
  have haff : ∀ s ∈ p.steps, Faithful s.inner := fun s hs => (h s hs).faithful
  have hl : ∀ s ∈ (ordered p.steps false).toList, UnitsOrAxes s := by
    intro s hs
    apply h
    unfold ordered at hs
    simp at hs
    exact hs.1
  obtain ⟨u, e, he⟩ := chain_undone _ hl c
  have fw : p.forward c = .ok e := by
    have : p.forward c = run p.forward_plan c := by
      unfold Pipeline.forward
      simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
    rw [this, hf, plan_correct p.steps false haff, he]
  exact ⟨e, fw, pipeline_round_trip p hf hi hu haff ho c e u fw⟩

end ProjModel.Gen.engine.plan
