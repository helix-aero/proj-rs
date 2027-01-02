import ProjProofs.Iso.N3Export
import ProjProofs.Iso.M5Export

/-! # What an operation writes: a transformation, its inverse, a chain -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Grow
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.model LotC
open ProjModel.Gen.iso19111.transform_export

variable {α : Type} [Num α]

theorem ok_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) : ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- `export_forward`: whatever the method, what a transformation writes is added after the steps already there, every inversion and
omission opened is closed, the names of the grids and the settings stay. -/
theorem n3_export_forward (o : Transformation α) (s t : Option (Crs α)) (f g : PipelineFormatter)
    (h : export_forward o s t f = .ok g) : Grow f g :=
  (forward_once _ (all_forward Rs.loopFuel).1 o s t f).out g h

/-- The same for the velocity grid between geographic CRS. -/
theorem n3_geographic3d_velocity_grid (o : Transformation α) (s t : Option (Crs α)) (f g : PipelineFormatter)
    (h : geographic3d_velocity_grid o s t f = .ok g) : Grow f g :=
  (velocity_once _ o s t f).out g h

/-- `Transformation::export_steps`: the same, in both directions. -/
theorem n3_transformation_export (o : Transformation α) (f g : PipelineFormatter) (h : Transformation.export_steps o f = .ok g) :
    Grow f g :=
  (transformation_once _ (all_forward Rs.loopFuel).2 o f).out g h

/-- **An inverse is the forward read backwards**: a transformation marked inverted writes the steps `s` its forward exporter
writes from the target to the source, in the opposite order, each with `+inv` flipped (and `omit_fwd`, `omit_inv` exchanged). The two
epochs are exchanged first, but for an operation built from exports. -/
theorem n3_inverted_export (o : Transformation α) (f g : PipelineFormatter) (hp : o.point_motion = false) (hi : o.inverted = true)
    (h : Transformation.export_steps o f = .ok g) :
    ∃ k s, (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part2.iso19111_transform_export_export_forward
        (if o.is_built_from_exports = true then o else { o with source_epoch := o.target_epoch, target_epoch := o.source_epoch })
        o.target o.source (PipelineFormatter.start_inversion (α := α) f) = .ok k ∧
      k.steps = f.steps ++ s ∧ g.steps = f.steps ++ (s.map ProjProofs.PipeInv.flip).reverse ∧ g.inversions = f.inversions := by
  obtain ⟨i, me, pa, so, ta, ip, ac, act, ve, pm, fw, iv, se, te, bp⟩ := o
  dsimp only at hp hi ⊢
  subst hp hi
  unfold Transformation.export_steps Transformation.export_steps.once at h
  simp only [Bool.false_eq_true, ite_false, ite_true] at h
  obtain ⟨k, e, h⟩ := ok_bind h
  cases h
  obtain ⟨s, h1, h2⟩ := n3_inverted (((all_forward Rs.loopFuel).2 _ _ _ _).out k e)
  rw [h2]
  exact ⟨k, s, e, h1, rfl, rfl⟩

/-- `Transformation::export_to_proj_string`: the text is that of a formatter where no inversion is left open. -/
theorem n3_transformation_text (o : Transformation α) (l : ProjLines) (t : String) (h : Transformation.export_to_proj_string o l = .ok t) :
    ∃ g, (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part2.iso19111_model_Transformation_export_steps o
        (PipelineFormatter.with_grid_steps (α := α) (PipelineFormatter.with_grid_names (α := α) #[])) = .ok g ∧
      t = PipelineFormatter.finish (α := α) g l ∧ g.inversions = #[] := by
  unfold Transformation.export_to_proj_string Transformation.export_to_proj_string.once at h
  dsimp only at h
  cases e : (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part2.iso19111_model_Transformation_export_steps o
        (PipelineFormatter.with_grid_steps (α := α) (PipelineFormatter.with_grid_names (α := α) #[])) with
  | error x => rw [e] at h; cases h
  | ok g =>
    rw [e] at h
    cases h
    refine ⟨g, rfl, rfl, ?_⟩
    have : Grow _ g := (transformation_once _ (all_forward 999999).2 o _).out g e
    exact this.inversions

/-! ## Chains -/

/-- What one step of a chain adds: the steps `s` its own exporter writes, or, for a step read backwards, the same in the opposite
order, each inverted. -/
def Written (st : ConcatenatedStep α) (w : Array Step) : Prop :=
  ∃ a b s, export_operation_steps st.operation a = .ok b ∧ b.steps = a.steps ++ s ∧
    w = if st.reverse = true then (s.map ProjProofs.PipeInv.flip).reverse else s

/-- The step that sets a year, or nothing. -/
def epochStep : Option α → Array Step
  | none => #[]
  | some y => #[{ name := "set", inverted := false, params := #[{ key := "v_4", value := proj_number y }] }]

theorem epoch_steps (y : α) (f : PipelineFormatter) : (add_epoch_step y f).steps = f.steps ++ epochStep (some y) := by
  rw [m5_epoch_step]; simp [m5_plus, epochStep]

theorem loop_written (body : ConcatenatedStep α → PipelineFormatter → Except FactoryError (ForInStep PipelineFormatter))
    (hb : ∀ st f r, body st f = .ok r → ∃ g w, r = .yield g ∧ g.steps = f.steps ++ w ∧ Written st w) :
    ∀ (l : List (ConcatenatedStep α)) f g, forIn l f body = .ok g →
      ∃ w : List (Array Step), g.steps = f.steps ++ w.toArray.flatten ∧ List.Forall₂ Written l w
  | [], f, g, h => by cases h; exact ⟨[], by simp, .nil⟩
  | st :: l, f, g, h => by
    rw [List.forIn_cons] at h
    cases e : body st f with
    | error x => rw [e] at h; cases h
    | ok r =>
      rw [e] at h
      obtain ⟨k, w, rfl, h1, h2⟩ := hb st f r e
      obtain ⟨ws, h3, h4⟩ := loop_written body hb l k g h
      exact ⟨w :: ws, by rw [h3, h1, Array.append_assoc]; congr 1; apply Array.toList_inj.mp; simp, .cons h2 h4⟩

macro "n3_body" k:ident : tactic => `(tactic| (
    rintro ⟨op, rv⟩ f x hx
    cases rv <;> cases op <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx <;>
    · obtain ⟨b, e, hx⟩ := ok_bind hx
      cases hx
      have e' := by first | exact ($k).1 _ _ _ e | exact ($k).2.1 _ _ _ e | exact ($k).2.2 _ _ _ e
      first
      | (obtain ⟨g1, g2⟩ := e'
         obtain ⟨s, hs⟩ := g1.steps
         exact ⟨_, s, rfl, hs, _, _, s, g2, hs, rfl⟩)
      | (obtain ⟨g1, g2⟩ := e'
         obtain ⟨s, hs, h2⟩ := n3_inverted g1
         exact ⟨_, (s.map ProjProofs.PipeInv.flip).reverse, rfl, by rw [h2], _, _, s, g2, hs, rfl⟩)))

/-- **A chain writes its steps one after the other**: between the steps that set the two epochs (both or none), one block for each step
of the chain, in order, which is what the exporter of this step writes, read backwards when the step is reversed. -/
theorem n3_chain_export (c : Conversions α) (o : ConcatenatedOperation α) (f g : PipelineFormatter) (hp : o.proj_based = none)
    (h : ConcatenatedOperation.export_steps o f = .ok g) :
    ∃ w : List (Array Step), g.steps = f.steps ++ epochStep (set_step_years o.source_epoch o.target_epoch).1 ++ w.toArray.flatten ++
        epochStep (set_step_years o.source_epoch o.target_epoch).2 ∧ List.Forall₂ Written o.steps.toList w := by
  unfold ConcatenatedOperation.export_steps ConcatenatedOperation.export_steps.once at h
  rw [hp] at h
  dsimp only at h
  have key : (∀ t f b, Conversion.export_steps (α := α) t f = .ok b → Grow f b ∧ export_operation_steps (.Conversion t) f = .ok b) ∧
      (∀ t f b, (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part2.iso19111_model_Transformation_export_steps t f = .ok b →
        Grow f b ∧ export_operation_steps (.Transformation t) f = .ok b) ∧
      ∀ t f b, (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part2.iso19111_model_ConcatenatedOperation_export_steps t f = .ok b →
        Grow f b ∧ export_operation_steps (.Concatenated t) f = .ok b := by
    have hr := all c Rs.loopFuel
    unfold export_operation_steps export_operation_steps.once
    refine ⟨fun t f b h => ?_, fun t f b h => ?_, fun t f b h => ?_⟩ <;> dsimp only
    · exact ⟨(c _ _).out _ h, by rw [h]; rfl⟩
    · exact ⟨(hr.transformation _ _).out _ h, by rw [h]; rfl⟩
    · exact ⟨(hr.chain _ _).out _ h, by rw [h]; rfl⟩
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h key
  generalize set_step_years (α := α) o.source_epoch o.target_epoch = y at h ⊢
  obtain ⟨y1, y2⟩ := y
  have fin : ∀ f1 body, (∀ st f r, body st f = .ok r → ∃ g w, r = ForInStep.yield g ∧ g.steps = f.steps ++ w ∧ Written st w) →
      f1.steps = f.steps ++ epochStep y1 →
      ((forIn o.steps f1 body : Except FactoryError PipelineFormatter) >>= fun k => match y2 with
        | some year => pure (add_epoch_step year k)
        | _ => pure k) = .ok g → 
      ∃ w : List (Array Step), g.steps = f.steps ++ epochStep y1 ++ w.toArray.flatten ++ epochStep y2 ∧ List.Forall₂ Written o.steps.toList w := by
    intro f1 body hb h1 h
    obtain ⟨k, e, h⟩ := ok_bind h
    rw [← Array.forIn_toList] at e
    obtain ⟨w, h2, h3⟩ := loop_written body hb _ _ _ e
    refine ⟨w, ?_, h3⟩
    cases y2 with
    | none => cases h; rw [h2, h1]; simp [epochStep]
    | some y => cases h; rw [epoch_steps, h2, h1]
  cases y1 with
  | none =>
    refine fin _ _ ?_ (by simp [epochStep]) h
    n3_body key
  | some y =>
    refine fin _ _ ?_ (epoch_steps y f) h
    n3_body key

end ProjModel.N3Grow
