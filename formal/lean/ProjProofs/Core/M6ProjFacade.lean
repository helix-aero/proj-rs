import ProjProofs.LemmasC
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s07

/-! # `proj`: small functions of the object the crate gives

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6ProjFacade

open Gen.proj LotC

variable {α : Type} [Num α]

/-! ## Options -/

theorem take_append (a b : List Char) : Rs.takeBytes (a ++ b) (a.map Char.utf8Size).sum = some a := by
  induction a with
  | nil => cases b <;> rfl
  | cons c a ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    rw [List.cons_append, List.map_cons, List.sum_cons]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + (a.map Char.utf8Size).sum = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [hn]
    simp only [Rs.takeBytes, Nat.succ_eq_add_one]
    rw [← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    rfl

theorem size_eq (s : String) : s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  have key : ∀ l : List Char, (String.ofList l).utf8ByteSize = (l.map Char.utf8Size).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      have : String.ofList (c :: l) = String.singleton c ++ String.ofList l := by
        apply String.toList_injective; simp
      rw [this, String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton, List.map_cons, List.sum_cons]
  have := key s.toList
  rwa [String.ofList_toList] at this

/-- The value of an option is what follows its name, whatever the case the name is written in. -/
theorem m6_option_value (head name value : String) (hs : head.utf8ByteSize = name.utf8ByteSize)
    (h : Rs.eqIgnoreCase head name = true) : option_value (α := α) (head ++ value) name = some value := by
  have t1 : Rs.takeBytes (head ++ value).toList name.utf8ByteSize = some head.toList := by
    rw [← hs, size_eq, String.toList_append]; exact take_append _ _
  have t2 : Rs.takeBytes (head ++ value).toList (head ++ value).utf8ByteSize = some (head ++ value).toList := by
    have := take_append (head ++ value).toList []
    rwa [List.append_nil, ← size_eq] at this
  have t0 : ∀ l, Rs.takeBytes l 0 = some [] := fun l => by cases l <;> rfl
  have g1 : Rs.getStr (head ++ value) 0 (Rs.slen name) = some head := by
    unfold Rs.getStr Rs.slen
    rw [ite_eq_right (by simp)]
    simp only [Int.toNat_natCast, t1, Int.toNat_zero, t0]
    simp
  have g2 : Rs.sliceStr (head ++ value) (Rs.slen name) (Rs.slen (head ++ value)) = value := by
    unfold Rs.sliceStr Rs.getStr Rs.slen
    rw [ite_eq_right (by simp [← hs])]
    simp only [Int.toNat_natCast, t1, t2]
    simp
  unfold option_value
  rw [g1, g2]
  simp [h]

/-- Without options (none, or only empty ones) the request is the default one. -/
theorem m6_options_none : (crs_to_crs_options (α := α) none).toOption.map (fun r => (r.1, r.2.authority, r.2.epochs)) =
    some (.No, "", (none, none)) := by
  unfold crs_to_crs_options
  rfl

/-- Whatever the options, an accuracy kept in the request is not below zero (a negative one asks for nothing), and the
options never give an epoch. -/
theorem m6_options_accuracy (o : Option (Array String)) (r : ForceOver × Gen.iso19111.select.FacadeRequest α)
    (h : crs_to_crs_options (α := α) o = .ok r) :
    (∀ a, r.2.filter.accuracy = some a → a ≥ (0.0 : α)) ∧ r.2.epochs = (none, none) ∧ r.2.filter.area_of_interest = none := by
  unfold crs_to_crs_options at h
  dsimp only at h
  obtain ⟨s, hs, hr⟩ := bind_eq_ok h
  have key : (∀ a, s.2.1.accuracy = some a → a ≥ (0.0 : α)) ∧ s.2.1.area_of_interest = none := by
    refine array_inv_e _ _ s _ (fun _ s => (∀ a, s.2.1.accuracy = some a → a ≥ (0.0 : α)) ∧ s.2.1.area_of_interest = none)
      (fun s => (∀ a, s.2.1.accuracy = some a → a ≥ (0.0 : α)) ∧ s.2.1.area_of_interest = none) ?_ (fun _ h => h) ?_ hs
    · refine ⟨fun a h => ?_, rfl⟩
      exact nomatch (show (none : Option α) = some a from h)
    · intro i hi s t hp ht
      split at ht
      · split at ht <;> (cases ht; exact hp)
      split at ht
      · obtain ⟨x, -, hx⟩ := bind_eq_ok ht
        cases hx
        refine ⟨fun a ha => ?_, hp.2⟩
        replace ha : (if decide (x ≥ (0.0 : α)) = true then some x else none) = some a := ha
        by_cases c : decide (x ≥ (0.0 : α)) = true
        · rw [ite_eq_left c] at ha; cases ha; exact of_decide_eq_true c
        · rw [ite_eq_right c] at ha; exact nomatch ha
      split at ht
      · split at ht
        · cases ht; exact hp
        · split at ht
          · cases ht; exact hp
          · exact nomatch ht
      split at ht
      · split at ht
        · cases ht; exact hp
        · split at ht
          · cases ht; exact hp
          · exact nomatch ht
      split at ht
      · cases ht; exact hp
      · exact nomatch ht
  cases hr
  exact ⟨key.1, rfl, key.2⟩

/-! ## The object -/

theorem m6_direction (d : Direction) : (d.opposite (α := α)).opposite (α := α) = d ∧ d.opposite (α := α) ≠ d := by
  cases d <;> exact ⟨rfl, by simp [Direction.opposite]⟩

/-- What a direction reads in degrees is what the other one gives in degrees. -/
theorem m6_degree_input (p : Proj α) (d : Direction) :
    p.degree_input d = p.degree_output (d.opposite (α := α)) ∧ p.degree_input (d.opposite (α := α)) = p.degree_output d := by
  cases d <;> exact ⟨rfl, rfl⟩

/-- Only an operation between two known CRS takes an area; nothing else of the object changes. -/
theorem m6_area_set (p : Proj α) (a : Area α) :
    p.area_set_bbox a = { p with area := if p.known = true then some a else p.area } := by
  unfold Proj.area_set_bbox
  by_cases h : p.known = true
  · simp only [h, ite_true]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- An object built says its CRS are known exactly when it was selected between two CRS. -/
theorem m6_built (b : Body α) (d : String) (a : Option (Area α)) :
    ((built (α := α) b d a).known = true ↔ ∃ i, b = .Iso i) ∧ (built (α := α) b d a).epoch = none ∧
      (built (α := α) b d a).over = .No ∧ (built (α := α) b d a).definition = d := by
  refine ⟨?_, rfl, rfl, rfl⟩
  cases b <;> simp [built]

/-- One answer of `force_over` per candidate, all the same as that of the object; none for the other objects. -/
theorem m6_alternatives_force_over (p : Proj α) :
    (∀ o ∈ p.alternatives_force_over, o = p.force_over) ∧
      (∀ i, p.body = .Iso i → p.alternatives_force_over.size = i.alternative_count.toNat) ∧
      ((∀ i, p.body ≠ .Iso i) → p.alternatives_force_over = #[]) := by
  unfold Proj.alternatives_force_over Proj.force_over
  cases h : p.body with
  | Iso i => simp
  | Native o => simp
  | Single => simp

/-- A PROJ string is given exactly by an operation written as one. -/
theorem m6_as_proj_string (p : Proj α) (l : Gen.iso19111.pipeline.ProjStringLayout) :
    (p.as_proj_string l).toOption.isSome = true ↔ (∃ o, p.body = .Native o) ∧ p.pipeline.isSome = true := by
  unfold Proj.as_proj_string
  cases h : p.body <;> cases h2 : p.pipeline <;> simp [Except.toOption]

/-- Two operations written as PROJ strings, or two CRS: equivalent when their definitions are the same text. That is
reflexive and symmetric, and a CRS is never equivalent to an operation. -/
theorem m6_equivalent (p q : Proj α) (hp : ∀ i, p.body ≠ .Iso i) (hq : ∀ i, q.body ≠ .Iso i) :
    p.is_equivalent_to p = true ∧ p.is_equivalent_to q = q.is_equivalent_to p ∧
      (p.is_equivalent_to q = true → p.definition = q.definition ∧ p.is_transform = q.is_transform) := by
  unfold Proj.is_equivalent_to Proj.is_transform
  cases h : p.body <;> cases h2 : q.body <;> first
    | exact absurd h (hp _)
    | exact absurd h2 (hq _)
    | (refine ⟨by simp, by simp [eq_comm], by simp⟩)

/-- An epoch is only given to a CRS, and it is the one read back; the rest of the CRS is kept. -/
theorem m6_metadata (p : Proj α) (e : α) :
    (p.body = .Single → ∃ q, p.coordinate_metadata_create e = .ok q ∧ q.coordinate_metadata_get_epoch = e ∧
      q = { p with epoch := some e }) ∧
    (p.is_transform = true → p.coordinate_metadata_create e = .error .MetadataObjectCreation) := by
  unfold Proj.coordinate_metadata_create Proj.is_transform
  constructor
  · intro h; simp only [h]; exact ⟨{ p with epoch := some e }, rfl, rfl, by simp [h]⟩
  · cases h : p.body <;> intro h1
    · rfl
    · rfl
    · simp at h1

/-- The names, CRS and swaps of a pair are only given by an operation selected between two CRS. -/
theorem m6_not_a_pair (p : Proj α) (h : ∀ i, p.body ≠ .Iso i) (d : Direction) :
    p.source_crs = none ∧ p.target_crs = none ∧ p.single_operation = none ∧ p.pair_axis_swaps = none ∧
      p.normalized_description = none ∧ p.normalized_time d = none ∧ p.last_used_iso = none ∧ p.last_used_operation = none := by
  unfold Proj.source_crs Proj.target_crs Proj.single_operation Proj.pair_axis_swaps Proj.normalized_description
    Proj.normalized_time Proj.last_used_iso Proj.last_used_operation
  cases hb : p.body <;> first
    | exact absurd hb (h _)
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Errors -/

/-- Each error writes a sentence, after what the text already held, and never fails. -/
theorem m6_error_text (e : ProjError) (f : String) : ∃ s, s ≠ "" ∧ e.fmt (α := α) f = .ok (f ++ s) := by
  cases e <;> refine ⟨_, ?_, rfl⟩ <;> intro h <;> simpa using congrArg String.length h

/-- The number of an error is one of PROJ: never zero, in the range of operations, transformations or the network. -/
theorem m6_error_code (e : ProjError) :
    e.code (α := α) ∈ [1027, 1029, 2048, 2049, 2050, 4099] := by
  cases e <;> simp [ProjError.code, Gen.errno.PROJ_ERR_INVALID_OP, Gen.errno.PROJ_ERR_COORD_TRANSFM, Gen.errno.PROJ_ERR_OTHER,
    Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN, Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID,
    Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR, Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD, Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE]

/-- A failure of the network is told as such whatever was asked; the others name what was asked. -/
theorem m6_facade_error (e : Gen.engine.TransformError) (r : Report) :
    (Proj.facade_error (α := α) e r = .Network ↔ e = .NetworkUnavailable) ∧
      (e ≠ .NetworkUnavailable → ∃ m, Proj.facade_error (α := α) e r = match r with | .Projection => .Projection m | .Conversion => .Conversion m) := by
  unfold Proj.facade_error
  by_cases h : e = .NetworkUnavailable
  · subst h; cases r <;> exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
  · simp only [h, ite_false, id_run, id_pure]
    cases r <;> exact ⟨by simp, fun _ => ⟨_, rfl⟩⟩

end ProjModel.M6ProjFacade
