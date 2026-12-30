import ProjProofs.Reals
import ProjModel.Gen.projections.models.defmodel.s02

/-! # The master file of a deformation model, through its accessors: each gives the field of the file that has its name -/

namespace ProjModel.Gen.projections.models.defmodel.Q5

open ProjModel ProjModel.Gen.projections.models ProjModel.Gen.projections.models.defmodel

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- What holds of the answer, when there is one. -/
def q5_ok {ε β : Type} (Q : β → Prop) (x : Except ε β) : Prop := ∀ r, x = .ok r → Q r

theorem q5_ok_bind {ε β γ : Type} {Q : γ → Prop} {x : Except ε β} {k : β → Except ε γ}
    (h : ∀ b, x = .ok b → q5_ok Q (k b)) : q5_ok Q (x >>= k) := fun r e => by
  cases x with
  | error e' => cases e
  | ok b => exact h b rfl r e

theorem q5_ok_pure {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : q5_ok Q (pure b : Except ε β) := fun _ e => by
  cases e; exact h

theorem q5_ok_parsing {β γ : Type} [Inhabited β] {Q : γ → Prop} (t : String) {k : β → Except DefmodelError γ} :
    q5_ok Q ((parsing (α := α) t : Except DefmodelError β) >>= k) := fun _ h => by cases h

theorem q5_ok_parsing' {β : Type} [Inhabited β] {Q : β → Prop} (t : String) :
    q5_ok Q (parsing (α := α) t : Except DefmodelError β) := fun _ h => by cases h

theorem q5_ok_ite {ε β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (hx : c → q5_ok Q x)
    (hy : ¬ c → q5_ok Q y) : q5_ok Q (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- A loop whose rounds all end with `yield`. -/
def q5_step {σ : Type} (I : σ → Prop) (r : ForInStep σ) : Prop := ∃ s, r = .yield s ∧ I s

theorem q5_ok_loop {ε ι σ : Type} {I : σ → Prop} (r : Array ι) (f : ι → σ → Except ε (ForInStep σ))
    (step : ∀ a s, I s → q5_ok (q5_step I) (f a s)) (init : σ) (h : I init) : q5_ok I (forIn r init f) := by
  rw [← Array.forIn_toList]
  generalize r.toList = l
  induction l generalizing init with
  | nil => exact q5_ok_pure h
  | cons a l ih =>
    rw [List.forIn_cons]
    refine q5_ok_bind fun b hb => ?_
    obtain ⟨s, rfl, hs⟩ := step a init h b hb
    exact ih s hs

theorem q5_ok_bind_loop {ε ι σ γ : Type} {Q : γ → Prop} (I : σ → Prop) {r : Array ι} {f : ι → σ → Except ε (ForInStep σ)} {init : σ}
    {k : σ → Except ε γ} (h : I init) (step : ∀ a s, I s → q5_ok (q5_step I) (f a s)) (hk : ∀ s, I s → q5_ok Q (k s)) :
    q5_ok Q (forIn r init f >>= k) := q5_ok_bind fun b hb => hk b (q5_ok_loop r f step init h b hb)

/-- What the units and the method of a model must be for one of its components. -/
def q5_fits (hu hm vu : String) (c : Component α) : Prop :=
  (Component.displacement' c = .Horizontal ∨ Component.displacement' c = .ThreeD → hu ≠ "" ∧ hm ≠ "") ∧
    (Component.displacement' c = .Vertical ∨ Component.displacement' c = .ThreeD → vu ≠ "") ∧
    (hu = "degree" → SpatialModel.interpolation_method' (α := α) (Component.spatial_model' c) = "bilinear")

theorem q5_master_text (text : String) : q5_ok (fun m : MasterFile α =>
    ∃ root object, json.parse text = some root ∧ json.Value.as_object (α := α) root = some object ∧
      req_string object "file_type" = .ok (MasterFile.file_type' m) ∧
      req_string object "format_version" = .ok (MasterFile.format_version' m) ∧
      opt_string object "name" = .ok (MasterFile.name' m) ∧
      opt_string object "version" = .ok (MasterFile.version' m) ∧
      opt_string object "license" = .ok (MasterFile.license' m) ∧
      opt_string object "description" = .ok (MasterFile.description' m) ∧
      opt_string object "publication_date" = .ok (MasterFile.publication_date' m) ∧
      req_string object "source_crs" = .ok (MasterFile.source_crs' m) ∧
      req_string object "target_crs" = .ok (MasterFile.target_crs' m) ∧
      req_string object "definition_crs" = .ok (MasterFile.definition_crs' m) ∧
      opt_string object "reference_epoch" = .ok (MasterFile.reference_epoch' m) ∧
      opt_string object "uncertainty_reference_epoch" = .ok (MasterFile.uncertainty_reference_epoch' m) ∧
      opt_string object "horizontal_offset_unit" = .ok (MasterFile.horizontal_offset_unit' m) ∧
      opt_string object "vertical_offset_unit" = .ok (MasterFile.vertical_offset_unit' m) ∧
      opt_string object "horizontal_uncertainty_type" = .ok (MasterFile.horizontal_uncertainty_type' m) ∧
      opt_string object "horizontal_uncertainty_unit" = .ok (MasterFile.horizontal_uncertainty_unit' m) ∧
      opt_string object "vertical_uncertainty_type" = .ok (MasterFile.vertical_uncertainty_type' m) ∧
      opt_string object "vertical_uncertainty_unit" = .ok (MasterFile.vertical_uncertainty_unit' m) ∧
      opt_string object "horizontal_offset_method" = .ok (MasterFile.horizontal_offset_method' m)) (MasterFile.parse text) := by
  unfold MasterFile.parse
  refine q5_ok_bind fun root hroot => q5_ok_bind fun object hobject => ?_
  have e1 : json.parse text = some root := by
    cases k : json.parse (α := α) text with
    | none => rw [k] at hroot; cases hroot
    | some r => rw [k] at hroot; cases hroot; rfl
  have e2 : json.Value.as_object (α := α) root = some object := by
    cases k : json.Value.as_object (α := α) root with
    | none => rw [k] at hobject; cases hobject
    | some r => rw [k] at hobject; cases hobject; rfl
  clear hroot hobject
  dsimp only
  let I : Option (MasterFile α) × Array (Component α) → Prop := fun s => s.1 = none ∧ True
  refine q5_ok_bind fun f1 k1 => q5_ok_bind fun f2 k2 => q5_ok_bind fun f3 k3 => q5_ok_bind fun f4 k4 => q5_ok_bind fun f5 k5 =>
    q5_ok_bind fun f6 k6 => q5_ok_bind fun f7 k7 => ?_
  repeat' (
    fail_if_success refine q5_ok_bind_loop I ⟨rfl, trivial⟩ (fun item s hs => ?_) (fun s hs => ?_)
    first
      | exact q5_ok_parsing _
      | exact q5_ok_parsing' _
      | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
      | refine q5_ok_bind fun _ _ => ?_
      | split)
  all_goals
    rename_i g1 l1 g2 l2 g3 l3 _ g4 l4 g5 l5 g6 l6 _ g7 l7 _ g8 l8 g9 l9 g10 l10 g11 l11 g12 l12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine q5_ok_bind_loop I ⟨rfl, trivial⟩ (fun item s hs => ?_) (fun s hs => ?_)
    · refine q5_ok_bind fun c _ => ?_
      repeat' first
        | exact q5_ok_parsing _
        | exact q5_ok_pure ⟨_, rfl, rfl, trivial⟩
        | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
    · rw [hs.1]
      dsimp only
      exact q5_ok_ite (fun _ => q5_ok_parsing' _) (fun _ => q5_ok_pure ⟨root, object, e1, e2, k1, k2, k3, k4, k5, k6, k7, l1, l2, l3,
        l4, l5, l6, l7, l8, l9, l10, l11, l12⟩)

theorem q5_master_fits (text : String) : q5_ok (fun m : MasterFile α =>
    ∀ c ∈ MasterFile.components' m, q5_fits (MasterFile.horizontal_offset_unit' m) (MasterFile.horizontal_offset_method' m)
      (MasterFile.vertical_offset_unit' m) c) (MasterFile.parse text) := by
  unfold MasterFile.parse
  refine q5_ok_bind fun root hroot => q5_ok_bind fun object hobject => ?_
  clear hroot hobject
  dsimp only
  let I : Option (MasterFile α) × Array (Component α) → Prop := fun s => s.1 = none ∧ ∀ c ∈ s.2, ∀ hu hm vu,
    opt_string object "horizontal_offset_unit" = .ok hu → opt_string object "horizontal_offset_method" = .ok hm →
      opt_string object "vertical_offset_unit" = .ok vu → q5_fits hu hm vu c
  repeat' (
    fail_if_success refine q5_ok_bind_loop I ⟨rfl, by exact fun c hc => absurd hc (Array.not_mem_empty c)⟩ (fun item s hs => ?_) (fun s hs => ?_)
    first
      | exact q5_ok_parsing _
      | exact q5_ok_parsing' _
      | refine q5_ok_ite (fun _ => ?_) (fun _ => ?_)
      | refine q5_ok_bind fun _ _ => ?_
      | split)
  all_goals
    rename_i hu h1 _ vu h3 _ _ _ _ _ _ _ _ _ hm h2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine q5_ok_bind_loop I ⟨rfl, by exact fun c hc => absurd hc (Array.not_mem_empty c)⟩ (fun item s hs => ?_) (fun s hs => ?_)
    · refine q5_ok_bind fun c _ => ?_
      have add : ∀ hu hm vu, opt_string object "horizontal_offset_unit" = .ok hu →
          opt_string object "horizontal_offset_method" = .ok hm → opt_string object "vertical_offset_unit" = .ok vu → q5_fits hu hm vu c →
          q5_ok (q5_step I) (pure (ForInStep.yield (none, s.2.push c)) : Except DefmodelError _) := by
        intro hu hm vu h1 h2 h3 fit
        refine q5_ok_pure ⟨_, rfl, rfl, fun d hd hu' hm' vu' h1' h2' h3' => ?_⟩
        rcases Array.mem_push.mp hd with m | rfl
        · exact hs.2 d m _ _ _ h1' h2' h3'
        · cases h1.symm.trans h1'; cases h2.symm.trans h2'; cases h3.symm.trans h3'
          exact fit
      have fit : ∀ hu hm vu, (¬ ((match c.displacement with | .Horizontal | .ThreeD => true | _ => false) = true) ∨ (¬ hu.isEmpty = true ∧ ¬ hm.isEmpty = true)) →
          (¬ ((match c.displacement with | .Vertical | .ThreeD => true | _ => false) = true ∧ vu.isEmpty = true)) →
          (¬ (hu = "degree" ∧ c.spatial_model.interpolation_method ≠ "bilinear")) → q5_fits hu hm vu c := by
        intro hu hm vu a b d
        unfold q5_fits Component.displacement' Component.spatial_model' SpatialModel.interpolation_method'
        refine ⟨?_, ?_, fun e => by_contra fun n => d ⟨e, n⟩⟩
        · rintro (h | h) <;> rw [h] at a <;> simpa using a
        · rintro (h | h) <;> rw [h] at b <;> simpa using b
      refine q5_ok_ite (fun a => q5_ok_ite (fun _ => q5_ok_parsing _) fun b1 => q5_ok_ite (fun _ => q5_ok_parsing _) fun b2 => ?_) fun a => ?_
      · exact q5_ok_ite (fun _ => q5_ok_parsing _) fun b => q5_ok_ite (fun _ => q5_ok_parsing _) fun d =>
          add _ _ _ h1 h2 h3 (fit _ _ _ (.inr ⟨b1, b2⟩) b d)
      · exact q5_ok_ite (fun _ => q5_ok_parsing _) fun b => q5_ok_ite (fun _ => q5_ok_parsing _) fun d =>
          add _ _ _ h1 h2 h3 (fit _ _ _ (.inl a) b d)
    · rw [hs.1]
      exact q5_ok_ite (fun _ => q5_ok_parsing' _) (fun _ => q5_ok_pure fun c hc => hs.2 c hc _ _ _ h1 h2 h3)

/-- **Each accessor of a model gives the text of the file under its own name**: nothing is swapped between the units, the kinds of
uncertainty, the epochs, the CRS. A field that may be missing is then empty; the three CRS, the type and the version of the format must
be there. -/
theorem q5_master_fields (text : String) (m : MasterFile α) (h : MasterFile.parse text = .ok m) :
    ∃ root object, json.parse text = some root ∧ json.Value.as_object (α := α) root = some object ∧
      req_string object "file_type" = .ok (MasterFile.file_type' m) ∧
      req_string object "format_version" = .ok (MasterFile.format_version' m) ∧
      opt_string object "name" = .ok (MasterFile.name' m) ∧
      opt_string object "version" = .ok (MasterFile.version' m) ∧
      opt_string object "license" = .ok (MasterFile.license' m) ∧
      opt_string object "description" = .ok (MasterFile.description' m) ∧
      opt_string object "publication_date" = .ok (MasterFile.publication_date' m) ∧
      req_string object "source_crs" = .ok (MasterFile.source_crs' m) ∧
      req_string object "target_crs" = .ok (MasterFile.target_crs' m) ∧
      req_string object "definition_crs" = .ok (MasterFile.definition_crs' m) ∧
      opt_string object "reference_epoch" = .ok (MasterFile.reference_epoch' m) ∧
      opt_string object "uncertainty_reference_epoch" = .ok (MasterFile.uncertainty_reference_epoch' m) ∧
      opt_string object "horizontal_offset_unit" = .ok (MasterFile.horizontal_offset_unit' m) ∧
      opt_string object "vertical_offset_unit" = .ok (MasterFile.vertical_offset_unit' m) ∧
      opt_string object "horizontal_uncertainty_type" = .ok (MasterFile.horizontal_uncertainty_type' m) ∧
      opt_string object "horizontal_uncertainty_unit" = .ok (MasterFile.horizontal_uncertainty_unit' m) ∧
      opt_string object "vertical_uncertainty_type" = .ok (MasterFile.vertical_uncertainty_type' m) ∧
      opt_string object "vertical_uncertainty_unit" = .ok (MasterFile.vertical_uncertainty_unit' m) ∧
      opt_string object "horizontal_offset_method" = .ok (MasterFile.horizontal_offset_method' m) := q5_master_text text m h

/-- **In a model that is accepted, every component has the units it needs**: one that moves points on the ground has a horizontal unit
and a way to add the offsets, one that changes heights has a vertical unit, one in degrees is interpolated with `bilinear`. A
component without its unit is refused with the file, never read as metres. -/
theorem q5_master_components (text : String) (m : MasterFile α) (h : MasterFile.parse text = .ok m) :
    ∀ c ∈ MasterFile.components' m,
      (Component.displacement' c = .Horizontal ∨ Component.displacement' c = .ThreeD →
        MasterFile.horizontal_offset_unit' m ≠ "" ∧ MasterFile.horizontal_offset_method' m ≠ "") ∧
      (Component.displacement' c = .Vertical ∨ Component.displacement' c = .ThreeD → MasterFile.vertical_offset_unit' m ≠ "") ∧
      (MasterFile.horizontal_offset_unit' m = "degree" →
        SpatialModel.interpolation_method' (α := α) (Component.spatial_model' c) = "bilinear") := q5_master_fits text m h

end ProjModel.Gen.projections.models.defmodel.Q5
