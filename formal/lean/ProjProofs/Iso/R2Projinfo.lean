import ProjModel.Gen.projinfo
import Mathlib.Tactic

/-! # `projinfo`: the object described and the operations listed -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Projinfo

open ProjModel Gen.projinfo Gen.iso19111 Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem r2_mapError {ε δ β : Type} {f : ε → δ} {x : Except ε β} {r : β} (h : Except.mapError f x = .ok r) : x = .ok r := by
  cases x with
  | error e => cases h
  | ok a => cases h; rfl

private theorem r2_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {r : γ} (h : (x >>= k) = .ok r) :
    ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem r2_epoch {ε β γ : Type} {f : β → Except ε γ} {e : Option β} {m : Option γ}
    (h : Rs.transposeO (Option.map f e) = .ok m) : (e = none ∧ m = none) ∨ ∃ x y, e = some x ∧ f x = .ok y ∧ m = some y := by
  cases e with
  | none => cases h; exact .inl ⟨rfl, rfl⟩
  | some x =>
    simp only [Option.map_some, Rs.transposeO] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y => rw [hx] at h; cases h; exact .inr ⟨x, y, rfl, hx, rfl⟩

/-- The search asked for on the command line: area, test on it, accuracy, grids, and no ballpark exactly with `--hide-ballpark`. -/
def R2Asked (db : DatabaseContext α) (o : Options α) (area : Option (model.ObjectDomain α)) (test : SpatialTest)
    (c : CoordinateOperationContext α) : Prop :=
  c.db = db ∧ c.area_of_interest = area ∧ (c.spatial_criterion = .StrictContainment ↔ test = .Contains) ∧
  c.desired_accuracy = o.accuracy.getD (0.0 : α) ∧ (c.ballpark = .Forbid ↔ o.hide_ballpark = true) ∧
  c.grid_availability = o.grid_check.getD default ∧ c.crs_extent_use = o.crs_extent_use.getD default ∧
  c.grid_names = o.alternative_grid_names

/-- Every list of operations given is, whole and in its order, the one of the factory for this pair, dated by the epochs given, under
the search asked for on the command line. -/
theorem r2_candidate_operations (db : DatabaseContext α) (s t : model.Crs α) (es et : Option α) (o : Options α)
    (area : Option (model.ObjectDomain α)) (test : SpatialTest) (ops : Array (model.CoordinateOperation α))
    (h : candidate_operations db (s, t) (es, et) o area test = .ok ops) :
    ∃ c, R2Asked db o area test c ∧
      ((es = none ∧ et = none ∧ (CoordinateOperationFactory.create (α := α)).create_operations (α := α) s t c = .ok ops) ∨
       (∃ x a, es = some x ∧ et = none ∧ coordinate_metadata.CoordinateMetadata.create s x db = .ok a ∧
          (CoordinateOperationFactory.create (α := α)).create_operations_from_metadata (α := α) a t c = .ok ops) ∨
       (∃ y b, es = none ∧ et = some y ∧ coordinate_metadata.CoordinateMetadata.create t y db = .ok b ∧
          (CoordinateOperationFactory.create (α := α)).create_operations_to_metadata (α := α) s b c = .ok ops) ∨
       (∃ x y a b, es = some x ∧ et = some y ∧ coordinate_metadata.CoordinateMetadata.create s x db = .ok a ∧
          coordinate_metadata.CoordinateMetadata.create t y db = .ok b ∧
          (CoordinateOperationFactory.create (α := α)).create_operations_between_metadata (α := α) a b c = .ok ops)) := by
  unfold candidate_operations at h
  dsimp only at h
  generalize hc : (CoordinateOperationContext.set_ballpark_use (α := α) _ _).2 = ctx at h
  obtain ⟨a, ha, h⟩ := r2_bind h
  obtain ⟨b, hb, h⟩ := r2_bind h
  replace ha := r2_epoch (r2_mapError ha)
  replace hb := r2_epoch (r2_mapError hb)
  replace h := r2_mapError h
  refine ⟨ctx, ?_, ?_⟩
  rotate_left
  · rcases ha with ⟨rfl, rfl⟩ | ⟨x, a, rfl, ha, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨y, b, rfl, hb, rfl⟩
    · exact .inl ⟨rfl, rfl, h⟩
    · exact .inr (.inr (.inl ⟨y, b, rfl, rfl, hb, h⟩))
    · exact .inr (.inl ⟨x, a, rfl, rfl, ha, h⟩)
    · exact .inr (.inr (.inr ⟨x, y, a, b, rfl, rfl, ha, hb, h⟩))
  · subst hc
    refine ⟨rfl, rfl, ?_, rfl, ?_, rfl, rfl, rfl⟩
    · cases test
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun k => (by cases k), fun k => by cases k⟩
    · show (if o.hide_ballpark = true then BallparkUse.Forbid else BallparkUse.Allow) = _ ↔ _
      split <;> simp_all

/-- Every object given: with `-k` for an ellipsoid, a datum or an ensemble and a text `authority:code`, the object of this kind the
database has under this code; a longer text with a colon is read as a CRS; a text without colon is looked for by name. -/
theorem r2_build_object (db : DatabaseContext α) (text : String) (kind : Option ObjectKind) (o : AuthorityObject α)
    (h : build_object db text kind = .ok o) :
    (kind = none ∧ create_default db text = .ok o) ∨ (kind = some .Operation ∧ operation_object db text = .ok o) ∨
    (kind = some .Crs ∧ (create_crs db text = .ok o ∨
      Rs.contains text (Rs.pChar ':') = false ∧ named_object db text .Crs = .ok o)) ∨
    ∃ k, kind = some k ∧ (k = .Ellipsoid ∨ k = .Datum ∨ k = .Ensemble) ∧
      if (Rs.split text (Rs.pChar ':')).size = 2 then
        let f := AuthorityFactory.create db (Rs.idx (Rs.split text (Rs.pChar ':')) 0)
        let code := Rs.idx (Rs.split text (Rs.pChar ':')) 1
        (k = .Ellipsoid ∧ ∃ e, f.create_ellipsoid code = .ok e ∧ o = .Ellipsoid e) ∨
        (k = .Datum ∧ ∃ d, f.create_datum code = .ok d ∧ o = .Datum d) ∨
        (k = .Ensemble ∧ ∃ e, f.create_datum_ensemble code = .ok e ∧ o = .DatumEnsemble e)
      else if Rs.contains text (Rs.pChar ':') = true then create_crs db text = .ok o else named_object db text k = .ok o := by
  have key : ∀ {β : Type} {x : Except model.FactoryError β} {f : β → AuthorityObject α}, Except.map f x = .ok o → ∃ e, x = .ok e ∧ o = f e := by
    intro β x f h
    cases x with
    | error e => cases h
    | ok a => cases h; exact ⟨a, rfl, rfl⟩
  revert h
  unfold build_object
  generalize Rs.split text (Rs.pChar ':') = parts
  generalize Rs.contains text (Rs.pChar ':') = colon
  cases kind with
  | none => intro h; exact .inl ⟨rfl, h⟩
  | some k =>
    cases k
    case Operation => intro h; exact .inr (.inl ⟨rfl, h⟩)
    case Crs =>
      intro h
      refine .inr (.inr (.inl ⟨rfl, ?_⟩))
      simp only [Bool.false_eq_true, or_self, ite_false] at h
      split at h
      · rename_i hc
        exact .inr ⟨by simpa using hc.1, h⟩
      · exact .inl h
    all_goals
      intro h
      refine .inr (.inr (.inr ⟨_, rfl, by simp, ?_⟩))
      simp only [Bool.false_eq_true, or_false, ite_true, or_true] at h
      split at h
      · rename_i hc
        rw [ite_eq_left hc]
        have h := key (r2_mapError (by simpa using h))
        simpa using h
      · rename_i hc
        rw [ite_eq_right hc]
        split at h
        · rename_i hk; rw [ite_eq_left hk]; exact h
        · rename_i hk; rw [ite_eq_right hk]; exact h

private theorem r2_down {ι σ : Type} (l : List ι) (f : ι → σ → Id (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → I (Id.run (f i s)).value) : I (Id.run (forIn l s f)) := by
  induction l generalizing s with
  | nil => exact h0
  | cons i l ih =>
    have h := step i List.mem_cons_self s h0
    rw [List.forIn_cons]
    show I (match f i s with | ForInStep.done b => (pure b : Id σ) | ForInStep.yield b => forIn l b f)
    revert h
    show I (ForInStep.value (f i s)) → _
    cases f i s with
    | done b => exact fun h => h
    | yield b => exact fun h => ih b h fun i hi => step i (List.mem_cons_of_mem _ hi)

/-- The text completed is the last word, or, from a word that opens a quote, all that follows the quote, the words put back with one
space between them. -/
theorem r2_completion_phrase (args : Array String) :
    completion_phrase (α := α) args = args.back?.getD default ∨
    ∃ i : Int, 0 ≤ i ∧ i < args.size ∧ Rs.startsWith (Rs.idx args i) (Rs.pChar '"') = true ∧
      completion_phrase (α := α) args = (Rs.slice args (i + 1) args.size).foldl (fun p w => p.push ' ' ++ w)
        (Rs.sliceStr (Rs.idx args i) 1 (Rs.slen (Rs.idx args i))) := by
  let P (r : String) : Prop := r = args.back?.getD default ∨ ∃ i : Int, 0 ≤ i ∧ i < args.size ∧
    Rs.startsWith (Rs.idx args i) (Rs.pChar '"') = true ∧ r = (Rs.slice args (i + 1) args.size).foldl (fun p w => p.push ' ' ++ w)
        (Rs.sliceStr (Rs.idx args i) 1 (Rs.slen (Rs.idx args i)))
  show P (completion_phrase (α := α) args)
  unfold completion_phrase
  dsimp only
  rw [← Array.forIn_toList]
  refine r2_down _ _ P _ (.inl rfl) ?_
  intro i hi s hs
  have hi : 0 ≤ i ∧ i < args.size := by
    simp only [Array.toList_reverse, List.mem_reverse, Array.mem_toList_iff, Rs.rangeI, Array.mem_map, Array.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    simp at hk
    omega
  split
  · exact hs
  · split
    · rename_i hq
      refine .inr ⟨i, hi.1, hi.2, hq.2, ?_⟩
      simp
    · exact hs

end ProjModel.R2Projinfo
