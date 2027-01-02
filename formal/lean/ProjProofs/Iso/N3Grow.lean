import ProjProofs.Core.PipeTextInvert
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03
import ProjModel.Gen.iso19111.transform_export.s09
import ProjModel.Gen.iso19111.transform_export.s04
import ProjModel.Gen.iso19111.transform_export.s05

/-! # What an exporter does to the formatter: it adds steps at the end, and closes what it opens -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Grow
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.model
open ProjProofs.PipeInv LotC

variable {α : Type} [Num α]

/-- From `f` to `g`, steps were only added at the end; the open inversions, the names of the grids and the settings of the export are
those of `f`, and the two omissions opened on the way are closed. `optimize_units` and the global parameters are left out: an
export may set them. -/
structure Grow (f g : PipelineFormatter) : Prop where
  steps : ∃ s, g.steps = f.steps ++ s
  inversions : g.inversions = f.inversions
  grids : g.grid_names = f.grid_names ∧ g.grid_steps = f.grid_steps ∧ g.tmerc = f.tmerc
  omit_z : 0 ≤ f.omit_z_unit_depth → 0 ≤ g.omit_z_unit_depth ∧ g.omit_z_unit_depth ≤ f.omit_z_unit_depth
  omit_h : 0 ≤ f.omit_horizontal_depth → 0 ≤ g.omit_horizontal_depth ∧ g.omit_horizontal_depth ≤ f.omit_horizontal_depth

/-- The same, with at least one step added. -/
structure New (f g : PipelineFormatter) : Prop extends Grow f g where
  one : ∃ s t, g.steps = (f.steps ++ s).push t

theorem Grow.refl (f : PipelineFormatter) : Grow f f := ⟨⟨#[], by simp⟩, rfl, ⟨rfl, rfl, rfl⟩, fun u => ⟨u, le_refl _⟩, fun u => ⟨u, le_refl _⟩⟩

theorem Grow.trans {f g h : PipelineFormatter} (a : Grow f g) (b : Grow g h) : Grow f h := by
  obtain ⟨⟨s, hs⟩, i, ⟨g1, g2, g3⟩, z, o⟩ := a
  obtain ⟨⟨t, ht⟩, j, ⟨k1, k2, k3⟩, y, p⟩ := b
  refine ⟨⟨s ++ t, by rw [ht, hs, Array.append_assoc]⟩, j.trans i, ⟨k1.trans g1, k2.trans g2, k3.trans g3⟩, ?_, ?_⟩
  · intro u; have e := z u; have := y e.1; omega
  · intro u; have e := o u; have := p e.1; omega

theorem New.after {f g h : PipelineFormatter} (a : Grow f g) (b : New g h) : New f h := by
  refine ⟨a.trans b.toGrow, ?_⟩
  obtain ⟨s, hs⟩ := a.steps
  obtain ⟨t, u, ht⟩ := b.one
  exact ⟨s ++ t, u, by rw [ht, hs, Array.append_assoc]⟩

theorem New.step {f g : PipelineFormatter} (a : Grow f g) (n : String) : New f (PipelineFormatter.add_step (α := α) g n) := by
  obtain ⟨⟨s, hs⟩, i, k, z, o⟩ := a
  exact ⟨⟨⟨s.push ⟨n, false, #[]⟩, by show g.steps.push _ = _; rw [hs, Array.append_push]⟩, i, k, z, o⟩,
    s, ⟨n, false, #[]⟩, by show g.steps.push _ = _; rw [hs]⟩

theorem New.last {f g : PipelineFormatter} (a : New f g) (h : Step → Step) (g' : PipelineFormatter)
    (e : ∀ (d : Array Step) (c : Step), g.steps = d.push c → g' = { g with steps := d.push (h c) }) : New f g' := by
  obtain ⟨⟨-, i, k, z, o⟩, s, t, hs⟩ := a
  have := e _ _ hs
  subst this
  exact ⟨⟨⟨s.push (h t), by simp⟩, i, k, z, o⟩, s, h t, rfl⟩

theorem New.param {f g : PipelineFormatter} (a : New f g) (k v : String) : New f (PipelineFormatter.push_param (α := α) g k v) :=
  a.last (fun c => { c with params := c.params.push ⟨k, v⟩ }) _ fun d c e => push_param_last g d c e k v

theorem New.add_param {f g : PipelineFormatter} (a : New f g) (k v : String) : New f (PipelineFormatter.add_param (α := α) g k v) := a.param k v
theorem New.add_flag {f g : PipelineFormatter} (a : New f g) (k : String) : New f (PipelineFormatter.add_flag (α := α) g k) := a.param k ""
theorem New.add_number {f g : PipelineFormatter} (a : New f g) (k : String) (v : α) : New f (PipelineFormatter.add_number (α := α) g k v) := a.param k _

theorem New.invert {f g : PipelineFormatter} (a : New f g) : New f (PipelineFormatter.invert_last_step (α := α) g) := by
  refine a.last (fun c => { c with inverted := true }) _ fun d c e => ?_
  obtain ⟨st, gl, inv, ou, gn, gs, z, hz, tm⟩ := g
  simp only at e
  subst e
  unfold PipelineFormatter.invert_last_step
  have e : Int.ofNat (d.push c).size - 1 = (d.size : ℤ) := by simp
  have c1 : 0 ≤ (d.size : ℤ) ∧ (d.size : ℤ) < Int.ofNat (d.push c).size := by simp
  have gi : Rs.idx (d.push c) (d.size : ℤ) = c := by simp [Rs.idx]
  have si (v : Step) : Rs.setIdx (d.push c) (d.size : ℤ) v = d.push v := by
    simp [Rs.setIdx, Array.setIfInBounds_def, Array.set_push]
  simp only [Id.run, ↓reduceIte, e, ite_eq_left c1, gi, si]
  rfl

theorem Grow.ingest {f g : PipelineFormatter} (a : Grow f g) (t : String) : Grow f (PipelineFormatter.ingest_proj_string (α := α) g t) := by
  refine a.trans ?_
  unfold PipelineFormatter.ingest_proj_string
  simp only [id_run, id_pure, id_bind]
  split <;> exact ⟨⟨_, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, fun u => ⟨u, le_refl _⟩, fun u => ⟨u, le_refl _⟩⟩

theorem Grow.optimize {f g : PipelineFormatter} (a : Grow f g) : Grow f (PipelineFormatter.set_optimize_units (α := α) g) :=
  ⟨a.steps, a.inversions, a.grids, a.omit_z, a.omit_h⟩

theorem stop_eq (f : PipelineFormatter) :
    PipelineFormatter.stop_inversion (α := α) f = PipelineFormatter.stop_inversion (α := ℝ) f := rfl

/-- What is added between `start_inversion` and `stop_inversion` stays added, each step inverted, in the opposite order. -/
theorem n3_inverted {g h : PipelineFormatter} (b : Grow (PipelineFormatter.start_inversion (α := α) g) h) :
    ∃ s, h.steps = g.steps ++ s ∧
      PipelineFormatter.stop_inversion (α := α) h = { h with steps := g.steps ++ (s.map flip).reverse, inversions := g.inversions } := by
  obtain ⟨⟨s, hs⟩, i, -⟩ := b
  exact ⟨s, hs, by rw [stop_eq, stop_inversion_eq h g.steps s g.inversions hs i]⟩

theorem Grow.stop {f g h : PipelineFormatter} (b : Grow (PipelineFormatter.start_inversion (α := α) g) h) (a : Grow f g) :
    Grow f (PipelineFormatter.stop_inversion (α := α) h) := by
  refine a.trans ?_
  obtain ⟨s, -, e⟩ := n3_inverted b
  rw [e]
  exact ⟨⟨_, rfl⟩, rfl, b.grids, b.omit_z, b.omit_h⟩

theorem Grow.pop_z {f g h : PipelineFormatter} (b : Grow (PipelineFormatter.push_omit_z_unit_conversion (α := α) g) h) (a : Grow f g) :
    Grow f (PipelineFormatter.pop_omit_z_unit_conversion (α := α) h) := by
  refine a.trans ⟨b.steps, b.inversions, b.grids, fun u => ?_, b.omit_h⟩
  have := b.omit_z (show 0 ≤ g.omit_z_unit_depth + 1 by omega)
  have : h.omit_z_unit_depth ≤ g.omit_z_unit_depth + 1 := this.2
  show 0 ≤ max 0 (min (2 ^ 64 - 1) (h.omit_z_unit_depth - 1)) ∧ max 0 (min (2 ^ 64 - 1) (h.omit_z_unit_depth - 1)) ≤ _
  omega

theorem Grow.pop_h {f g h : PipelineFormatter} (b : Grow (PipelineFormatter.push_omit_horizontal_in_vertical (α := α) g) h) (a : Grow f g) :
    Grow f (PipelineFormatter.pop_omit_horizontal_in_vertical (α := α) h) := by
  refine a.trans ⟨b.steps, b.inversions, b.grids, b.omit_z, fun u => ?_⟩
  have := b.omit_h (show 0 ≤ g.omit_horizontal_depth + 1 by omega)
  have : h.omit_horizontal_depth ≤ g.omit_horizontal_depth + 1 := this.2
  show 0 ≤ max 0 (min (2 ^ 64 - 1) (h.omit_horizontal_depth - 1)) ∧ max 0 (min (2 ^ 64 - 1) (h.omit_horizontal_depth - 1)) ≤ _
  omega

/-! ## Following an exporter -/

/-- What is known of the result of a computation that can fail, when it did not. -/
structure Good {ε β : Type} (Q : β → Prop) (x : Except ε β) : Prop where
  out : ∀ b, x = .ok b → Q b

theorem Good.pure {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : Good (ε := ε) Q (Pure.pure b) := ⟨by rintro _ ⟨⟩; exact h⟩
theorem Good.err {ε β : Type} {Q : β → Prop} {e : ε} : Good (ε := ε) (β := β) Q (.error e) := ⟨by rintro _ ⟨⟩⟩
theorem Good.throw {ε β : Type} {Q : β → Prop} {e : ε} : Good (ε := ε) (β := β) Q (throw e) := Good.err
theorem Good.throw_bind {ε β γ : Type} {Q : γ → Prop} {e : ε} {k : β → Except ε γ} : Good Q (MonadExcept.throw e >>= k) := Good.err
theorem Good.bind {ε β γ : Type} {Q : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ b, x = .ok b → Good Q (k b)) :
    Good Q (x >>= k) := by
  cases x with
  | error e => exact Good.err
  | ok b => exact h b rfl
theorem Good.bind2 {ε β δ γ : Type} {Q : γ → Prop} {x : Except ε (β × δ)} {k : β × δ → Except ε γ}
    (h : ∀ b d, x = .ok (b, d) → Good Q (k (b, d))) : Good Q (x >>= k) := Good.bind fun b => h b.1 b.2

theorem Good.ite {ε β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h : c → Good Q x) (k : ¬ c → Good Q y) :
    Good Q (if c then x else y) := by
  split
  · exact h ‹_›
  · exact k ‹_›

/-- An exporter that answers if it knew the method, and the formatter. -/
abbrev Grow2 (f : PipelineFormatter) (r : Bool × PipelineFormatter) : Prop := Grow f r.2

/-- One turn of a loop of an exporter. -/
abbrev GrowS (f : PipelineFormatter) (r : ForInStep PipelineFormatter) : Prop := Grow f r.value

theorem Good.loop {ε β : Type} (l : Array β) (init : PipelineFormatter) (body : β → PipelineFormatter → Except ε (ForInStep PipelineFormatter))
    (h : ∀ b s, Good (GrowS s) (body b s)) : Good (Grow init) (forIn l init body) := by
  rw [← Array.forIn_toList]
  induction l.toList generalizing init with
  | nil => exact Good.pure (Grow.refl _)
  | cons a l ih =>
    rw [List.forIn_cons]
    refine Good.bind fun b e => ?_
    have g := (h a init).out b e
    cases b with
    | done s => exact Good.pure g
    | yield s => exact ⟨fun r e => g.trans ((ih s).out r e)⟩

theorem Good.snd {ε : Type} {f g : PipelineFormatter} {b : Bool} {x : Except ε (Bool × PipelineFormatter)}
    (h : Good (Grow2 f) x) (e : x = .ok (b, g)) : Grow f g := h.out _ e

theorem Good.elim {ε : Type} {f g : PipelineFormatter} {x : Except ε PipelineFormatter} (h : Good (Grow f) x) (e : x = .ok g) :
    Grow f g := h.out _ e

section search
open Lean Meta Elab Tactic

def lemmaOf (c : Name) : Name :=
  let s := (c.componentsRev.take 2).reverse.map (fun n => n.toString (escape := false))
  `ProjModel.N3Grow ++ Name.mkSimple ("n3_" ++ String.intercalate "_" s)

def openers : List Name := [``PipelineFormatter.start_inversion, ``PipelineFormatter.push_omit_z_unit_conversion,
  ``PipelineFormatter.push_omit_horizontal_in_vertical]

def rules : List (Name × Name) := [(``PipelineFormatter.stop_inversion, ``Grow.stop), (``PipelineFormatter.pop_omit_z_unit_conversion, ``Grow.pop_z),
  (``PipelineFormatter.pop_omit_horizontal_in_vertical, ``Grow.pop_h), (``PipelineFormatter.ingest_proj_string, ``Grow.ingest),
  (``PipelineFormatter.set_optimize_units, ``Grow.optimize)]

def newRules : List (Name × Name) := [(``PipelineFormatter.add_step, ``New.step), (``PipelineFormatter.add_param, ``New.add_param),
  (``PipelineFormatter.add_flag, ``New.add_flag), (``PipelineFormatter.add_number, ``New.add_number),
  (``PipelineFormatter.push_param, ``New.param), (``PipelineFormatter.invert_last_step, ``New.invert),
  (``transform_export.ellipsoid_steps, `ProjModel.N3Grow.n_ellipsoid), (``transform_export.geocentric_ellipsoid_steps, `ProjModel.N3Grow.n_geocentric_ellipsoid)]

/-- Reads the formatter reached from its last call to its first, one lemma for each. -/
def search : Nat → MVarId → MetaM Unit
  | 0, _ => throwError "n3_grow: too deep"
  | n + 1, goal => goal.withContext do
    let t ← instantiateMVars (← goal.getType)
    unless t.getAppNumArgs == 2 && (t.isAppOf ``Grow || t.isAppOf ``New) do throwError "n3_grow: not a goal of this kind"
    let f := t.appFn!.appArg!
    let g := t.appArg!
    if g.isFVar then
      for d in ← getLCtx do
        let ty ← instantiateMVars d.type
        if ty.isAppOf ``Grow && ty.appArg! == g then
          let k ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Grow) f (ty.appFn!.appArg!))
          search n k.mvarId!
          goal.assign (← mkAppM ``Grow.trans #[k, d.toExpr])
          return
    let run (thm : Name) : MetaM Unit := do
      let gs ← goal.apply (← mkConstWithFreshMVarLevels thm)
      let gs ← gs.filterM fun m => return !(← m.isAssigned)
      let gs ← gs.filterM fun m => do isProp (← m.getType)
      let last ← gs.filterM fun m => return (← instantiateMVars (← m.getType)).appArg!.isMVar
      let first ← gs.filterM fun m => return !(← instantiateMVars (← m.getType)).appArg!.isMVar
      for m in first ++ last do search n m
    if t.isAppOf ``Grow then
      if g == f then goal.assign (← mkAppM ``Grow.refl #[f]); return
      if let .const c _ := g.getAppFn then
        if openers.contains c && f.isAppOf c then
          if ← isDefEq f g then goal.assign (← mkAppM ``Grow.refl #[f]); return
    if let .const c _ := g.getAppFn then
      if let some thm := newRules.lookup c then
        if t.isAppOf ``Grow then
          for m in ← goal.apply (mkConst ``New.toGrow) do search n m
          return
        run thm; return
      let thm := lemmaOf c
      if t.isAppOf ``New then
        if (← getEnv).contains thm then run thm; return
        throwError "n3_grow: no step for {c}"
      if let some thm := rules.lookup c then run thm; return
      if (← getEnv).contains thm then
        let gs ← goal.apply (mkConst ``Grow.trans)
        for m in gs do
          let ty ← instantiateMVars (← m.getType)
          if ty.isAppOf ``Grow && ty.appArg! == g then
            for k in ← m.apply (← mkConstWithFreshMVarLevels thm) do search n k
        for m in gs do
          let ty ← instantiateMVars (← m.getType)
          if ty.isAppOf ``Grow && ty.appArg! != g then search n m
        return
      throwError "n3_grow: no lemma for {c}"
    if g.isFVar then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        let some (_, x, v) := ty.eq? | continue
        unless v.isAppOf ``Except.ok do continue
        let w := v.appArg!
        let pair := w.isAppOfArity ``Prod.mk 4 && w.appArg! == g
        unless w == g || pair do continue
        let gs ← goal.apply (mkConst ``Grow.trans)
        for m in gs do
          let ty ← instantiateMVars (← m.getType)
          if ty.isAppOf ``Grow && ty.appArg! == g then
            let rest ← m.apply (← mkConstWithFreshMVarLevels (if pair then ``Good.snd else ``Good.elim))
            for r in rest do
              let ty ← instantiateMVars (← r.getType)
              if ty.isEq then
                if ← isDefEq ty d.type then r.assign d.toExpr
            for r in rest do
              let ty ← instantiateMVars (← r.getType)
              if ty.isAppOf ``Good then
                let done ← if let .const c _ := x.getAppFn then
                    if (← getEnv).contains (lemmaOf c) then
                      for k in ← r.apply (← mkConstWithFreshMVarLevels (lemmaOf c)) do search n k
                      pure true
                    else pure false
                  else pure false
                unless done do
                  let mut ok := false
                  for e in ← getLCtx do
                    if ok || e.isImplementationDetail then continue
                    let s ← saveState
                    try
                      let [] ← r.apply e.toExpr | throwError "left"
                      ok := true
                    catch _ => s.restore
                  unless ok do throwError "n3_grow: nothing known of {x}"
        for m in gs do
          let ty ← instantiateMVars (← m.getType)
          if ty.isAppOf ``Grow && ty.appArg! != g then search n m
        return
    throwError "n3_grow: stuck at {g}"

elab "n3_grow" : tactic => do
  let mut goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  if ty.isAppOf ``Grow2 && ty.appArg!.isAppOfArity ``Prod.mk 4 then
    goal ← goal.change (mkApp2 (mkConst ``Grow) ty.appFn!.appArg! ty.appArg!.appArg!)
  if ty.isAppOf ``GrowS && (ty.appArg!.isAppOf ``ForInStep.yield || ty.appArg!.isAppOf ``ForInStep.done) then
    goal ← goal.change (mkApp2 (mkConst ``Grow) ty.appFn!.appArg! ty.appArg!.appArg!)
  withReducible (search 200 goal)
  replaceMainGoal []
end search

/-- One step along an exporter that can fail. -/
macro "n3_walk" : tactic => `(tactic| (try dsimp only) <;> repeat' first
    | with_reducible exact Good.throw
    | with_reducible exact Good.err
    | with_reducible exact Good.throw_bind
    | (with_reducible refine Good.bind2 fun _ _ _ => ?_; try dsimp only)
    | (with_reducible refine Good.bind fun _ _ => ?_; try dsimp only)
    | (with_reducible refine Good.pure ?_; try dsimp only)
    | (with_reducible refine Good.ite (fun _ => ?_) (fun _ => ?_) <;>
        first | (exfalso; with_reducible contradiction) | try dsimp only)
    | n3_grow
    | (split; all_goals try dsimp only))

macro "n3_pure" : tactic => `(tactic| (simp only [id_run, id_pure, id_bind]; (repeat' first | n3_grow | (split; all_goals try dsimp only))))

section leaves
open ProjModel.Gen.iso19111.transform_export
/-- `axis_swap`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_axis_swap (axes : (Array (Axis α))) (f : PipelineFormatter) : Grow f (axis_swap axes f) := by
  unfold axis_swap
  n3_pure

/-- `export_vertical_unit_factor`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_export_vertical_unit_factor (factor : α) (f : PipelineFormatter) : Grow f (export_vertical_unit_factor factor f) := by
  unfold export_vertical_unit_factor
  n3_pure

/-- `change_vertical_unit_by_factor`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_change_vertical_unit_by_factor (factor : α) (f : PipelineFormatter) : Grow f (change_vertical_unit_by_factor factor f) := by
  unfold change_vertical_unit_by_factor
  n3_pure

/-- `angular_unit_and_axis_swap`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_angular_unit_and_axis_swap (axes : (Array (Axis α))) (f : PipelineFormatter) : Good (Grow f) (angular_unit_and_axis_swap axes f) := by
  unfold angular_unit_and_axis_swap
  n3_walk

/-- `geocentric_unit_steps`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geocentric_unit_steps (axes : (Array (Axis α))) (f : PipelineFormatter) : Good (Grow f) (geocentric_unit_steps axes f) := by
  unfold geocentric_unit_steps
  n3_walk

/-- `similarity_steps`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_similarity_steps (method_name : String) (parameters : (Array (Parameter α))) (f : PipelineFormatter) : Grow f (similarity_steps method_name parameters f) := by
  unfold similarity_steps
  n3_pure

/-- `affine_steps`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_affine_steps (method_name : String) (parameters : (Array (Parameter α))) (f : PipelineFormatter) : Grow f (affine_steps method_name parameters f) := by
  unfold affine_steps
  n3_pure

/-- `linear_unit_convert`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_linear_unit_convert (unit : (UnitOfMeasure α)) (f : PipelineFormatter) : Grow f (linear_unit_convert unit f) := by
  unfold linear_unit_convert
  n3_pure

/-- `cartesian_unit_and_axis_swap`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_cartesian_unit_and_axis_swap (axes : (Array (Axis α))) (f : PipelineFormatter) : Grow f (cartesian_unit_and_axis_swap axes f) := by
  unfold cartesian_unit_and_axis_swap
  n3_pure

/-- `add_epoch_step`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_add_epoch_step (year : α) (f : PipelineFormatter) : Grow f (add_epoch_step year f) := by
  unfold add_epoch_step
  n3_pure

/-- `affine`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_affine (operation : (Transformation α)) (f : PipelineFormatter) : Good (Grow f) (affine operation f) := by
  unfold affine
  n3_walk

/-- `affine_3d_steps`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_affine_3d_steps (n : String) (ps : Array (Parameter α)) (f : PipelineFormatter) : Grow f (affine_3d_steps n ps f) := by
  unfold affine_3d_steps
  n3_pure

/-- `affine_3d`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_affine_3d (operation : (Transformation α)) (f : PipelineFormatter) : Good (Grow f) (affine_3d operation f) := by
  unfold affine_3d
  n3_walk

/-- `cartesian_grid_offsets`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_cartesian_grid_offsets (operation : (Transformation α)) (source : (Option (Crs α))) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (cartesian_grid_offsets operation source target f) := by
  unfold cartesian_grid_offsets
  n3_walk

/-- `change_vertical_unit`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_change_vertical_unit (operation : (Transformation α)) (f : PipelineFormatter) : Good (Grow f) (change_vertical_unit operation f) := by
  unfold change_vertical_unit
  n3_walk

/-- `write_geoid_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_write_geoid_shift (operation : (Transformation α)) (crs : (Option (Crs α))) (shift : GeoidShift) (f : PipelineFormatter) : Good (Grow f) (write_geoid_shift operation crs shift f) := by
  unfold write_geoid_shift
  n3_walk

/-- `constant_geoid_height`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_constant_geoid_height (operation : (Transformation α)) (target : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (constant_geoid_height operation target f) := by
  unfold constant_geoid_height
  n3_walk

/-- `geocentric_unit`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_geocentric_unit (geodetic : (Geodetic α)) (f : PipelineFormatter) : Good (Grow f) (geocentric_unit geodetic f) := by
  unfold geocentric_unit
  n3_walk

/-- `horizontal_unit_and_axis_swap`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_horizontal_unit_and_axis_swap (axes : (Array (Axis α))) (f : PipelineFormatter) : Good (Grow f) (horizontal_unit_and_axis_swap axes f) := by
  unfold horizontal_unit_and_axis_swap
  n3_walk

/-- `ShiftedSide.export`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_ShiftedSide_export' (self : (ShiftedSide α)) (f : PipelineFormatter) : Good (Grow f) (ShiftedSide.export' self f) := by
  unfold ShiftedSide.export'
  n3_walk

/-- `projected_unit_and_axis_swap`: steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_projected_unit_and_axis_swap (projected : (ProjectedCRS α)) (f : PipelineFormatter) : Grow f (projected_unit_and_axis_swap projected f) := by
  unfold projected_unit_and_axis_swap
  n3_pure

/-- `vertical_grid_shift`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_vertical_grid_shift (operation : (Transformation α)) (f : PipelineFormatter) : Good (Grow2 f) (vertical_grid_shift operation f) := by
  unfold vertical_grid_shift
  n3_walk

/-- `inverse_constant_geoid_height`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_inverse_constant_geoid_height (operation : (Transformation α)) (source : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (inverse_constant_geoid_height operation source f) := by
  unfold inverse_constant_geoid_height
  n3_walk

/-- `seismic_bin_grid`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_seismic_bin_grid (operation : (Transformation α)) (code : Int) (source : (Option (Crs α))) (f : PipelineFormatter) : Good (Grow f) (seismic_bin_grid operation code source f) := by
  unfold seismic_bin_grid
  n3_walk

/-- `similarity`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_transform_export_similarity (operation : (Transformation α)) (f : PipelineFormatter) : Good (Grow f) (similarity operation f) := by
  unfold similarity
  n3_walk

end leaves
end ProjModel.N3Grow
