import ProjProofs.Iso.N3ExportSteps

/-! # What a conversion writes, and then any operation -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Grow
open ProjModel ProjModel.Gen.iso19111 ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.model LotC
open ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.conversion_export

variable {α : Type} [Num α]

/-- `ingest`: adds the steps of each text after those already there. -/
theorem n3_conversion_export_ingest (s : Array String) (f : PipelineFormatter) : Grow f (conversion_export.ingest (α := α) s f) := by
  unfold conversion_export.ingest
  simp only [id_run, id_pure, id_bind]
  exact array_inv s f _ (fun _ g => Grow f g) (Grow f) (Grow.refl f) (fun _ g => g) fun i hi g hg => Or.inr ⟨_, rfl, hg.ingest _⟩

/-- `export_projection`: whenever it answers, steps are only added at the end, and what is opened is closed. -/
theorem n3_conversion_export_export_projection (s t : Crs α) (f : PipelineFormatter) : Good (Grow f) (export_projection s t f) := by
  unfold export_projection
  n3_walk

/-- `export_proj_based`: the same, whether it knows the method or not. -/
theorem n3_conversion_export_export_proj_based (c : Conversion α) (s t : Option (Crs α)) (f : PipelineFormatter) :
    Good (Grow2 f) (conversion_export.export_proj_based c s t f) := by
  unfold conversion_export.export_proj_based
  n3_walk

/-- `export_body`: the same, whether it knows the method or not. -/
theorem n3_conversion_export_export_body (c : Conversion α) (s t : Option (Crs α)) (f : PipelineFormatter) :
    Good (Grow2 f) (export_body c s t f) := by
  unfold export_body
  n3_walk

theorem New.fold {β : Type} {f g : PipelineFormatter} (a : New f g) (l : Array β) (body : β → PipelineFormatter → Except FactoryError (ForInStep PipelineFormatter))
    (h : ∀ b s r, New f s → body b s = .ok r → ∃ s', r = .yield s' ∧ New f s') : Good (New f) (forIn l g body) := by
  rw [← Array.forIn_toList]
  induction l.toList generalizing g with
  | nil => exact Good.pure a
  | cons b l ih =>
    rw [List.forIn_cons]
    refine Good.bind fun r e => ?_
    obtain ⟨s, rfl, k⟩ := h b g r a e
    exact ih k

/-- `export_proj_method`: the same, whether it knows the method or not. -/
theorem n3_conversion_export_export_proj_method (c : Conversion α) (s t : Crs α) (f : PipelineFormatter) :
    Good (Grow2 f) (export_proj_method c s t f) := by
  unfold export_proj_method
  n3_walk
  all_goals
    rename_i g1 e1 g2 e2
    have n1 := (New.fold (New.step (α := α) (Grow.refl _) _) _ _ (by
      intro b s r k h
      split at h
      · cases h; exact ⟨_, rfl, k.add_param _ _⟩
      · cases h; exact ⟨_, rfl, k.add_flag _⟩)).out _ e1
    have n2 := ((n1.fold _ _ (by
      intro b s r k h
      cases h; exact ⟨_, rfl, k.add_param _ _⟩)).out _ e2).toGrow
    clear e1 e2 n1
    show Grow f _
    dsimp only
    n3_grow

theorem n3_Conversion_export_steps (c : Conversion α) (f : PipelineFormatter) : Good (Grow f) (Conversion.export_steps c f) := by
  unfold Conversion.export_steps
  n3_walk

theorem conversions : Conversions α := n3_Conversion_export_steps

/-- `Conversion::export_steps`: whatever the method, and in both directions, what a conversion writes is added after the steps already
there, every inversion opened is closed, the names of the grids and the settings stay. -/
theorem n3_conversion_export (c : Conversion α) (f g : PipelineFormatter) (h : Conversion.export_steps c f = .ok g) : Grow f g :=
  (n3_Conversion_export_steps c f).out g h

/-- `ConcatenatedOperation::export_steps`: the same for a chain, of any depth. -/
theorem n3_concatenated_export (o : ConcatenatedOperation α) (f g : PipelineFormatter) (h : ConcatenatedOperation.export_steps o f = .ok g) :
    Grow f g :=
  (chain_once _ conversions (all conversions Rs.loopFuel) o f).out g h

/-- `export_operation_steps`: the same for any operation. -/
theorem n3_operation_export (o : CoordinateOperation α) (f g : PipelineFormatter) (h : export_operation_steps o f = .ok g) : Grow f g :=
  (steps_once _ conversions (all conversions Rs.loopFuel) o f).out g h

/-- `export_proj_based`: the horizontal and vertical parts put together leave no inversion and no omission open. -/
theorem n3_proj_based_export (o : ProjBased α) (f g : PipelineFormatter) (h : export_proj_based o f = .ok g) : Grow f g :=
  (based_once _ (all conversions Rs.loopFuel) o f).out g h

/-- **A chain writes its steps one after the other** (`n3_chain_export` without its hypothesis on the conversions). -/
theorem n3_chain_blocks (o : ConcatenatedOperation α) (f g : PipelineFormatter) (hp : o.proj_based = none)
    (h : ConcatenatedOperation.export_steps o f = .ok g) :
    ∃ w : List (Array Step), g.steps = f.steps ++ epochStep (set_step_years o.source_epoch o.target_epoch).1 ++ w.toArray.flatten ++
        epochStep (set_step_years o.source_epoch o.target_epoch).2 ∧ List.Forall₂ Written o.steps.toList w :=
  n3_chain_export conversions o f g hp h

/-- The text of any operation, with the names of the grids of the database: that of a formatter where no inversion and no omission is
left open. An operation whose exporter refuses has no text. -/
theorem n3_operation_text (o : CoordinateOperation α) (db : factory.DatabaseContext α) (l : ProjLines) (m : TmercExport) (t : String)
    (h : CoordinateOperation.export_to_proj_string_with_tmerc o db l m = .ok t) :
    ∃ names g, select.proj_grid_names o db = .ok names ∧ t = PipelineFormatter.finish (α := α) g l ∧ g.inversions = #[] ∧
      g.omit_z_unit_depth = 0 ∧ g.omit_horizontal_depth = 0 ∧ g.tmerc = m ∧ g.grid_names = names ∧
      export_operation_steps o (PipelineFormatter.with_tmerc (α := α) (PipelineFormatter.with_grid_steps (α := α)
        (PipelineFormatter.with_grid_names (α := α) names)) m) = .ok g := by
  unfold CoordinateOperation.export_to_proj_string_with_tmerc CoordinateOperation.export_to_proj_string_with_tmerc.once at h
  obtain ⟨names, hn, h⟩ := ok_bind h
  dsimp only at h
  have k : ∃ g, export_operation_steps o (PipelineFormatter.with_tmerc (α := α) (PipelineFormatter.with_grid_steps (α := α)
        (PipelineFormatter.with_grid_names (α := α) names)) m) = .ok g ∧ t = PipelineFormatter.finish (α := α) g l := by
    unfold export_operation_steps export_operation_steps.once
    cases o <;>
    · dsimp only at h ⊢
      obtain ⟨g, e, h⟩ := ok_bind h
      cases h
      exact ⟨g, by rw [e]; rfl, rfl⟩
  obtain ⟨g, e, ht⟩ := k
  have w := n3_operation_export _ _ _ e
  have z := w.omit_z (le_refl 0)
  have y := w.omit_h (le_refl 0)
  exact ⟨names, g, hn, ht, w.inversions, le_antisymm z.2 z.1, le_antisymm y.2 y.1, w.grids.2.2, w.grids.1, e⟩

/-- `ConcatenatedOperation::export_to_proj_string`: the text is that of a formatter where no inversion and no omission is left open. -/
theorem n3_concatenated_text (o : ConcatenatedOperation α) (l : ProjLines) (t : String)
    (h : ConcatenatedOperation.export_to_proj_string o l = .ok t) :
    ∃ g, t = PipelineFormatter.finish (α := α) g l ∧
      Grow (PipelineFormatter.with_grid_steps (α := α) (PipelineFormatter.with_grid_names (α := α) #[])) g ∧ g.inversions = #[] := by
  unfold ConcatenatedOperation.export_to_proj_string ConcatenatedOperation.export_to_proj_string.once at h
  obtain ⟨g, e, h⟩ := ok_bind h
  cases h
  have w := ((all conversions Rs.loopFuel).chain o _).out g e
  exact ⟨g, rfl, w, w.inversions⟩

/-- `Conversion::export_pipeline`: the text is that of the steps `export_steps` writes from an empty formatter; when `export_steps`
refuses, nothing is written. -/
theorem n3_conversion_pipeline (c : Conversion α) (l : ProjLines) :
    (∀ t, Conversion.export_pipeline c l = .ok t → ∃ g, Conversion.export_steps c (PipelineFormatter.with_grid_names (α := α) #[]) = .ok g ∧
      t = PipelineFormatter.finish (α := α) g l ∧ g.inversions = #[]) ∧
    ∀ e, Conversion.export_steps c (PipelineFormatter.with_grid_names (α := α) #[]) = .error e → Conversion.export_pipeline c l = .error e := by
  unfold Conversion.export_pipeline
  constructor
  · intro t h
    obtain ⟨g, e, h⟩ := ok_bind h
    cases h
    exact ⟨g, e, rfl, (n3_conversion_export c _ g e).inversions⟩
  · intro e h
    dsimp only
    rw [h]; rfl

/-- `CoordinateOperation::export_to_proj_string_with_database`: the text is that of a formatter grown from an empty one with the grid
names of the database and the exact transverse Mercator; no inversion and no omission is left open there. -/
theorem n3_database_text (o : CoordinateOperation α) (db : factory.DatabaseContext α) (l : ProjLines) (t : String)
    (h : CoordinateOperation.export_to_proj_string_with_database o db l = .ok t) :
    ∃ names g, select.proj_grid_names o db = .ok names ∧ t = PipelineFormatter.finish (α := α) g l ∧
      Grow (PipelineFormatter.with_tmerc (α := α) (PipelineFormatter.with_grid_steps (α := α)
        (PipelineFormatter.with_grid_names (α := α) names)) .Exact) g ∧ g.inversions = #[] ∧ g.omit_z_unit_depth = 0 ∧
      g.omit_horizontal_depth = 0 := by
  have h : CoordinateOperation.export_to_proj_string_with_tmerc.once (Gen.crs.ignf_definition.deep (α := α) 999999) o db l .Exact = .ok t := h
  have r := all (α := α) conversions 999999
  generalize Gen.crs.ignf_definition.deep (α := α) 999999 = q at h r
  unfold CoordinateOperation.export_to_proj_string_with_tmerc.once at h
  obtain ⟨names, hn, h⟩ := ok_bind h
  dsimp only at h
  have k : ∃ g, Grow (PipelineFormatter.with_tmerc (α := α) (PipelineFormatter.with_grid_steps (α := α)
        (PipelineFormatter.with_grid_names (α := α) names)) .Exact) g ∧ t = PipelineFormatter.finish (α := α) g l := by
    cases o <;>
    · dsimp only at h
      obtain ⟨g, e, h⟩ := ok_bind h
      cases h
      refine ⟨g, ?_, rfl⟩
      first
      | exact (conversions _ _).out g e
      | exact (r.transformation _ _).out g e
      | exact (r.chain _ _).out g e
  obtain ⟨g, w, ht⟩ := k
  have z := w.omit_z (le_refl 0)
  have y := w.omit_h (le_refl 0)
  exact ⟨names, g, hn, ht, w, w.inversions, le_antisymm z.2 z.1, le_antisymm y.2 y.1⟩

end ProjModel.N3Grow
