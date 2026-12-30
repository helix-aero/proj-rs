import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.compound.s03

/-! # Reading an operation step by step: single operations, identifiers, ballpark, grids -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111

open LotC Gen.iso19111.model

/-- Concatenations at most `n` deep. -/
inductive Tower : ℕ → CoordinateOperation ℝ → Prop
  | conversion (n) (c) : Tower n (.Conversion c)
  | transformation (n) (t) : Tower n (.Transformation t)
  | concatenated (n) (c : ConcatenatedOperation ℝ) : (∀ s ∈ c.steps, Tower n s.operation) → Tower (n + 1) (.Concatenated c)

theorem compound.flat_operations_single (n : ℕ) : ∀ o : CoordinateOperation ℝ, ∀ x ∈ flat_operations.deep n o, ∀ c, x ≠ .Concatenated c := by
  induction n with
  | zero => intro o x h; exact absurd h (Array.not_mem_empty x)
  | succ n ih =>
    intro o x h
    change x ∈ flat_operations.once _ o at h
    unfold flat_operations.once at h
    cases o with
    | Concatenated c =>
      simp only [Array.mem_flatMap] at h
      obtain ⟨s, _, hs⟩ := h
      exact ih _ x hs
    | _ => simp only [Array.mem_singleton] at h; intro c e; rw [h] at e; cases e

/-- `flat_operations` gives only conversions and transformations, never a concatenation. -/
theorem compound.flat_operations_no_concatenation (o x : CoordinateOperation ℝ) (h : x ∈ flat_operations o) (c : ConcatenatedOperation ℝ) : x ≠ .Concatenated c :=
  flat_operations_single (Rs.loopFuel + 1) o x h c

/-- An operation has a ballpark part when one of its single operations is one. -/
theorem model.ballpark_deep (n : ℕ) : ∀ o : CoordinateOperation ℝ, Tower n o →
    CoordinateOperation.has_ballpark_transformation.deep (n + 1) o =
      (compound.flat_operations.deep (n + 1) o).any fun x => match x with
        | .Transformation t => t.ballpark || Rs.contains (Rs.lower t.name) (Rs.pStr "ballpark")
        | _ => false := by
  induction n with
  | zero =>
    intro o h
    show CoordinateOperation.has_ballpark_transformation.once _ o = (compound.flat_operations.once _ o).any _
    unfold CoordinateOperation.has_ballpark_transformation.once compound.flat_operations.once
    cases h <;> simp
  | succ n ih =>
    intro o h
    show CoordinateOperation.has_ballpark_transformation.once _ o = (compound.flat_operations.once _ o).any _
    unfold CoordinateOperation.has_ballpark_transformation.once compound.flat_operations.once
    cases h with
    | concatenated _ c h =>
      simp only [ConcatenatedOperation.steps', ConcatenatedStep.operation']
      rw [Bool.eq_iff_iff, Array.any_eq_true', Array.any_eq_true']
      constructor
      · rintro ⟨s, hs, e⟩
        rw [ih _ (h s hs), Array.any_eq_true'] at e
        obtain ⟨x, hx, e⟩ := e
        exact ⟨x, Array.mem_flatMap.mpr ⟨s, hs, hx⟩, e⟩
      · rintro ⟨x, hx, e⟩
        obtain ⟨s, hs, hx⟩ := Array.mem_flatMap.mp hx
        refine ⟨s, hs, ?_⟩
        rw [ih _ (h s hs), Array.any_eq_true']
        exact ⟨x, hx, e⟩
    | _ => simp

theorem compound.has_identifiers_deep (n : ℕ) : ∀ o : CoordinateOperation ℝ, (∃ x ∈ flat_operations.deep n o, x.identifiers.isEmpty = false) →
    has_identifiers.deep n o = true := by
  induction n with
  | zero => rintro o ⟨x, h, _⟩; exact absurd h (Array.not_mem_empty x)
  | succ n ih =>
    rintro o ⟨x, h, e⟩
    change x ∈ flat_operations.once _ o at h
    show has_identifiers.once _ o = true
    unfold flat_operations.once at h
    unfold has_identifiers.once
    by_cases k : o.identifiers.isEmpty = true
    · rw [if_neg (not_not_intro k)]
      cases o with
      | Concatenated c =>
        simp only [Array.mem_flatMap] at h
        obtain ⟨s, hs, hx⟩ := h
        simp only [id_run, id_pure]
        rw [Array.any_eq_true']
        exact ⟨s, hs, ih _ ⟨x, hx, e⟩⟩
      | _ =>
        simp only [Array.mem_singleton] at h
        subst h
        rw [e] at k; cases k
    · rw [if_pos k]; rfl

/-- An operation one of whose single operations has an identifier is seen as having one. -/
theorem compound.has_identifiers_of_single (o x : CoordinateOperation ℝ) (h : x ∈ flat_operations o) (e : x.identifiers.isEmpty = false) :
    has_identifiers o = true :=
  has_identifiers_deep (Rs.loopFuel + 1) o ⟨x, h, e⟩

private theorem appends {β γ : Type} (l : List β) (f : β → Array γ → Id (ForInStep (Array γ))) (h : ∀ x ∈ l, ∃ t, ∀ s, f x s = .yield (s ++ t)) :
    ∃ t, ∀ s, Id.run (forIn l s f) = s ++ t := by
  induction l with
  | nil => exact ⟨#[], fun s => by simp⟩
  | cons b l ih =>
    obtain ⟨t, ht⟩ := h b (by simp)
    obtain ⟨u, hu⟩ := ih fun x hx => h x (by simp [hx])
    refine ⟨t ++ u, fun s => ?_⟩
    rw [List.forIn_cons]
    simp only [ht, id_bind]
    exact (hu (s ++ t)).trans (Array.append_assoc)

private theorem appends_array {β γ : Type} (a : Array β) (f : β → Array γ → Id (ForInStep (Array γ))) (h : ∀ x ∈ a, ∃ t, ∀ s, f x s = .yield (s ++ t)) :
    ∃ t, ∀ s, Id.run (forIn a s f) = s ++ t := by
  obtain ⟨t, ht⟩ := appends a.toList f fun x hx => h x (Array.mem_toList_iff.mp hx)
  exact ⟨t, fun s => by rw [← Array.forIn_toList]; exact ht s⟩

private theorem grids_one (r : CoordinateOperation ℝ → Array String → Array String) (o : CoordinateOperation ℝ)
    (h : ∀ c, o = .Concatenated c → ∀ s ∈ c.steps, ∃ t, ∀ names, r s.operation names = names ++ t) :
    ∃ t, ∀ names, select.collect_grids.once r o names = names ++ t := by
  unfold select.collect_grids.once
  cases o with
  | Conversion c => exact ⟨#[], fun s => by simp⟩
  | Concatenated c =>
    simp only
    obtain ⟨t, ht⟩ := appends_array c.steps (fun s names => (pure (.yield (r s.operation names)) : Id _)) fun s hs => by
      obtain ⟨t, ht⟩ := h c rfl s hs
      exact ⟨t, fun names => by rw [ht]; rfl⟩
    exact ⟨t, fun names => ht names⟩
  | Transformation x =>
    simp only
    have step (f : Parameter ℝ → Array String → Id (ForInStep (Array String)))
        (hf : ∀ p names, f p names = if p.code' = select.NADCON_LONGITUDE_FILE_PARAMETER (α := ℝ) then .yield names
          else match p.value' with
            | .Filename text => .yield (names ++ (((Rs.split text (Rs.pChar ',')).filter (fun (name : String) => (!name.isEmpty) && (decide (name ≠ "null")))).map (fun (x__ : String) => x__)))
            | _ => .yield names) (g : Array String → Array String) (hg : ∃ u, ∀ names, g names = names ++ u) :
        ∃ t, ∀ names, Id.run (forIn x.parameters' (g names) f) = names ++ t := by
      suffices h : ∃ t, ∀ names, Id.run (forIn x.parameters' names f) = names ++ t by
        obtain ⟨t, ht⟩ := h
        obtain ⟨u, hu⟩ := hg
        exact ⟨u ++ t, fun names => (ht _).trans (by rw [hu, Array.append_assoc])⟩
      refine appends_array _ f fun p hp => ?_
      simp only [hf]
      by_cases k : p.code' = select.NADCON_LONGITUDE_FILE_PARAMETER (α := ℝ)
      · exact ⟨#[], fun s => by rw [if_pos k]; simp⟩
      · simp only [if_neg k]
        cases p.value' <;> first | exact ⟨_, fun s => rfl⟩ | exact ⟨#[], fun s => by simp⟩
    cases x.method.proj_based_text with
    | none =>
      simp only [id_bind, id_pure, id_run]
      refine step _ ?_ (fun names => names) ⟨#[], fun names => by simp⟩
      exact fun p names => by split_ifs <;> first | rfl | (cases p.value' <;> rfl)
    | some text =>
      simp only [id_bind, id_pure, id_run]
      refine step _ ?_ (fun names => names ++ pipeline.used_grid_names (α := ℝ) text) ⟨_, fun names => rfl⟩
      exact fun p names => by split_ifs <;> first | rfl | (cases p.value' <;> rfl)

/-- `collect_grids` keeps the names it is given and adds the same ones after them, whatever they are. -/
theorem select.collect_grids_deep (n : ℕ) : ∀ (o : CoordinateOperation ℝ) (m : ℕ), Tower n o → ∃ t, ∀ names, collect_grids.deep (n + 1 + m) o names = names ++ t := by
  induction n with
  | zero =>
    intro o m h
    rw [show 0 + 1 + m = m + 1 by omega]
    refine grids_one (collect_grids.deep m) o fun c e => ?_
    rw [e] at h; cases h
  | succ n ih =>
    intro o m h
    rw [show n + 1 + 1 + m = (n + 1 + m) + 1 by omega]
    refine grids_one (collect_grids.deep (n + 1 + m)) o fun c e s hs => ?_
    rw [e] at h
    cases h with
    | concatenated _ _ h => exact ih _ m (h s hs)

theorem select.collect_grids_appends (o : CoordinateOperation ℝ) (h : Tower Rs.loopFuel o) (names : Array String) :
    collect_grids o names = names ++ collect_grids o #[] := by
  obtain ⟨t, ht⟩ := collect_grids_deep Rs.loopFuel o 0 h
  have a : ∀ names, collect_grids o names = names ++ t := ht
  rw [a, a #[]]; simp

private theorem files_one (r : CoordinateOperation ℝ → Array String → Array String) (o : CoordinateOperation ℝ)
    (h : ∀ c, o = .Concatenated c → ∀ s ∈ c.steps, ∃ t, ∀ names, r s.operation names = names ++ t) :
    ∃ t, ∀ names, select.collect_file_parameters.once r o names = names ++ t := by
  have step (values : Array (ParameterValue ℝ)) (f : ParameterValue ℝ → Array String → Id (ForInStep (Array String)))
      (hf : ∀ p names, f p names = match p with
          | .Filename text => .yield (names ++ (((Rs.split text (Rs.pChar ',')).filter (fun (name : String) => !name.isEmpty)).map (fun (x__ : String) => x__)))
          | _ => .yield names) (g : Array String → Array String) (hg : ∃ u, ∀ names, g names = names ++ u) :
      ∃ t, ∀ names, Id.run (forIn values (g names) f) = names ++ t := by
    suffices h : ∃ t, ∀ names, Id.run (forIn values names f) = names ++ t by
      obtain ⟨t, ht⟩ := h
      obtain ⟨u, hu⟩ := hg
      exact ⟨u ++ t, fun names => (ht _).trans (by rw [hu, Array.append_assoc])⟩
    refine appends_array _ f fun p hp => ?_
    simp only [hf]
    cases p <;> first | exact ⟨_, fun s => rfl⟩ | exact ⟨#[], fun s => by simp⟩
  unfold select.collect_file_parameters.once
  cases o with
  | Concatenated c =>
    simp only
    obtain ⟨t, ht⟩ := appends_array c.steps (fun s names => (pure (.yield (r s.operation names)) : Id _)) fun s hs => by
      obtain ⟨t, ht⟩ := h c rfl s hs
      exact ⟨t, fun names => by rw [ht]; rfl⟩
    exact ⟨t, fun names => ht names⟩
  | Transformation x =>
    simp only
    cases x.method.proj_based_text with
    | none =>
      simp only [id_bind, id_pure, id_run]
      refine step _ _ ?_ (fun names => names) ⟨#[], fun names => by simp⟩
      exact fun p names => by cases p <;> rfl
    | some text =>
      simp only [id_bind, id_pure, id_run]
      refine step _ _ ?_ (fun names => names ++ pipeline.used_grid_names (α := ℝ) text) ⟨_, fun names => rfl⟩
      exact fun p names => by cases p <;> rfl
  | Conversion x =>
    simp only
    cases x.method.proj_based_text with
    | none =>
      simp only [id_bind, id_pure, id_run]
      refine step _ _ ?_ (fun names => names) ⟨#[], fun names => by simp⟩
      exact fun p names => by cases p <;> rfl
    | some text => exact ⟨select.proj_based_grid_names (α := ℝ) text, fun names => rfl⟩

theorem select.collect_file_parameters_deep (n : ℕ) : ∀ (o : CoordinateOperation ℝ) (m : ℕ), Tower n o →
    ∃ t, ∀ names, collect_file_parameters.deep (n + 1 + m) o names = names ++ t := by
  induction n with
  | zero =>
    intro o m h
    rw [show 0 + 1 + m = m + 1 by omega]
    refine files_one (collect_file_parameters.deep m) o fun c e => ?_
    rw [e] at h; cases h
  | succ n ih =>
    intro o m h
    rw [show n + 1 + 1 + m = (n + 1 + m) + 1 by omega]
    refine files_one (collect_file_parameters.deep (n + 1 + m)) o fun c e s hs => ?_
    rw [e] at h
    cases h with
    | concatenated _ _ h => exact ih _ m (h s hs)

/-- `collect_file_parameters` keeps the names it is given and adds after them those it would give alone. -/
theorem select.collect_file_parameters_appends (o : CoordinateOperation ℝ) (h : Tower Rs.loopFuel o) (names : Array String) :
    collect_file_parameters o names = names ++ collect_file_parameters o #[] := by
  obtain ⟨t, ht⟩ := collect_file_parameters_deep Rs.loopFuel o 0 h
  have a : ∀ names, collect_file_parameters o names = names ++ t := ht
  rw [a, a #[]]; simp

/-- `has_ballpark_transformation`: a ballpark flag or name in one of the single operations of `flat_operations` (concatenations at most a million deep). -/
theorem model.has_ballpark_iff (o : CoordinateOperation ℝ) (h : Tower Rs.loopFuel o) :
    o.has_ballpark_transformation = (compound.flat_operations o).any fun x => match x with
      | .Transformation t => t.ballpark || Rs.contains (Rs.lower t.name) (Rs.pStr "ballpark")
      | _ => false :=
  model.ballpark_deep Rs.loopFuel o h

end ProjModel.Gen.iso19111
