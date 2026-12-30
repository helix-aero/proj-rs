import ProjModel.Gen.projinfo
import Mathlib.Tactic

/-! # `projinfo`: what its options, its texts and its objects mean -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.Q3Projinfo

open ProjModel Gen.iso19111 Gen.projinfo

variable {α : Type} [Num α]

local notation "Db" => factory.DatabaseContext α
local notation "Obj" => factory.AuthorityObject α
local notation "User" => Gen.iso19111.json.UserObject α

private def Q3Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

private theorem q3e_bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : Q3Ens x P)
    (hk : ∀ a, P a → Q3Ens (k a) Q) : Q3Ens (x >>= k) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => exact hk a (h a rfl) r e

private theorem q3e_any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, Q3Ens (k a) Q) :
    Q3Ens (x >>= k) Q := q3e_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

private theorem q3e_pure {a : β} {Q : β → Prop} (h : Q a) : Q3Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

private theorem q3e_throw {e : ε} {Q : β → Prop} : Q3Ens (throw e : Except ε β) Q := by
  intro r e; cases e

private theorem q3e_yield {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.yield a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_done {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.done a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_throw_bind {e : ε} {k : β → Except ε γ} {Q : γ → Prop} : Q3Ens ((throw e : Except ε β) >>= k) Q := by
  intro r e; cases e

private theorem q3e_ite {c : Prop} [Decidable c] {a b : Except ε β} {Q : β → Prop} (ha : c → Q3Ens a Q) (hb : ¬c → Q3Ens b Q) :
    Q3Ens (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

private theorem q3e_list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact q3e_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine q3e_bind (step i s h0) ?_
    rintro (b | b) hb
    · exact q3e_pure hb
    · exact ih b hb

private theorem q3e_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [← Array.forIn_toList]
  exact q3e_list l.toList f I s h0 step

private theorem q3e_range {σ : Type} (l : Std.Legacy.Range) (f : Nat → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact q3e_list _ f I s h0 step

private theorem q3e_mem {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact q3e_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine q3e_bind (step i List.mem_cons_self s h0) ?_
    rintro (b | b) hb
    · exact q3e_pure hb
    · exact ih b hb fun i hi => step i (List.mem_cons_of_mem _ hi)

/-- A loop that may leave early with an answer. -/
private theorem q3e_loop {ι ρ : Type} (l : Array ι) (f : ι → Option ρ × Unit → Except ε (ForInStep (Option ρ × Unit))) (P : ρ → Prop)
    (keep : ∀ i ∈ l, ∀ s : Option ρ × Unit, Q3Ens (f i s) fun r => ∀ x, r.value.1 = some x → P x) :
    Q3Ens (forIn l (none, ()) f) fun s => ∀ x, s.1 = some x → P x := by
  rw [← Array.forIn_toList]
  exact q3e_mem _ _ _ _ (by simp) fun i hi s _ => keep i (Array.mem_toList_iff.1 hi) s

private theorem q3e_true {x : Except ε β} {Q : β → Prop} (h : ∀ r, Q r) : Q3Ens x Q := fun r _ => h r

private theorem q3e_self {x : Except ε β} : Q3Ens x fun r => x = .ok r := fun _ h => h

end ens

/-! ### Options -/

/-- The name of a dialect is read without regard to case and to the space around it, and a simplified WKT is refused. -/
theorem q3_classify_dialect (s t : String) :
    (Rs.lower (Rs.trim s) = Rs.lower (Rs.trim t) →
      (classify_dialect (α := α) s).toOption = (classify_dialect (α := α) t).toOption) ∧
    (Rs.lower (Rs.trim s) ∈ ["wkt_all", "wkt2:2015_simplified", "wkt2:2019_simplified", "wkt2:2018_simplified"] →
      ∃ e, classify_dialect (α := α) s = .error e) := by
  constructor
  · intro h
    unfold classify_dialect
    simp only [h]
    split
    · rfl
    · split <;> rfl
  · intro h
    unfold classify_dialect
    have : (#["wkt_all", "wkt-all", "wkt2_2015_simplified", "wkt2-2015_simplified", "wkt2:2015_simplified", "wkt2_2019_simplified",
        "wkt2-2019_simplified", "wkt2:2019_simplified", "wkt2_2018_simplified", "wkt2-2018_simplified", "wkt2:2018_simplified"].contains
        (Rs.lower (Rs.trim s))) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> rw [h] <;> simp
    dsimp only
    rw [ite_eq_left this]
    exact ⟨_, rfl⟩

/-- The kinds of `-k`, without regard to case, and no other. -/
theorem q3_classify_kind (t : String) :
    (∃ k, classify_kind (α := α) t = .ok k) ↔ Rs.lower t ∈ ["crs", "srs", "operation", "ellipsoid", "datum", "ensemble"] := by
  unfold classify_kind
  constructor
  · rintro ⟨k, h⟩
    dsimp only at h
    split at h <;> first | (next e => rw [e]; decide) | cases h
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;> exact ⟨_, rfl⟩

/-- Two dialects never share a header nor a name in a message. -/
theorem q3_dialect_names : Function.Injective (dialect_header (α := α)) ∧ Function.Injective (export_label (α := α)) := by
  constructor <;> intro a b h <;> cases a <;> cases b <;> first | rfl | simp [dialect_header, export_label] at h

/-- `--single-line` chooses one line in PROJ, WKT and PROJJSON alike. -/
theorem q3_lines (o : Options α) : (proj_lines o = .Single ↔ o.single_line = true) ∧ (wkt_lines o = .Single ↔ o.single_line = true) := by
  unfold proj_lines wkt_lines
  cases o.single_line <;> simp

/-- Without `--3d` and `--normalize-axis-order` a CRS is described as it is, and without `--3d` a dated one too. -/
theorem q3_build_crs (db : Db) (c : model.Crs α) (m : coordinate_metadata.CoordinateMetadata α) (o : Options α) (h : o.promote_3d = false) :
    (o.normalize_axis_order = false → build_crs db c o = c) ∧ promoted_metadata db m o = m := by
  unfold build_crs promoted_metadata
  simp only [h, Bool.false_eq_true, ite_false, and_true]
  intro k
  simp [k]

/-! ### Which CRSs are listed -/

/-- With an extent, a CRS is kept only when its four bounds are known, and when they lie in the extent (or meet it, with
`--spatial-test intersects`); an extent without a box keeps every CRS that has one. -/
theorem q3_scope_admits (f : Option (model.BoundingBox α)) (i : factory.CrsInfo α) (t : SpatialTest) :
    (Scope.Extent f).admits i t = true ↔ ∃ b, crs_box i = some b ∧ ∀ e, f = some e →
      (t = .Contains → e.contains b = true) ∧ (t = .Intersects → e.intersects b = true) := by
  unfold Scope.admits
  dsimp only
  cases hb : crs_box i with
  | none => simp [Id.run, pure]
  | some b => cases f <;> cases t <;> simp [Id.run, pure]

/-- `--bbox` wins over `--area`: its four numbers are the area asked for; and there is no area exactly when neither is given. -/
theorem q3_candidate_area (db : Db) (o : Options α) (r : Option (model.ObjectDomain α)) (h : candidate_area db o = .ok r) :
    (∀ t, o.bbox = some t → ∃ b, parse_bbox t = .ok b ∧ r = some (model.ObjectDomain.from_bounding_box b)) ∧
    (r = none ↔ o.bbox = none ∧ o.area = none) := by
  revert h
  suffices Q3Ens (candidate_area db o) fun r =>
      (∀ t, o.bbox = some t → ∃ b, parse_bbox t = .ok b ∧ r = some (model.ObjectDomain.from_bounding_box b)) ∧
      (r = none ↔ o.bbox = none ∧ o.area = none) from fun h => this _ h
  unfold candidate_area
  split
  · next b hb =>
    refine q3e_bind q3e_self fun x hx => q3e_pure ⟨?_, by simp [hb]⟩
    rintro t ht
    rw [hb] at ht; cases ht
    exact ⟨x, hx, rfl⟩
  · next hb =>
    have hn : o.bbox = none := by cases k : o.bbox <;> simp_all
    dsimp only
    split
    · next a ha =>
      have some_ok : ∀ d : model.ObjectDomain α, (∀ t, o.bbox = some t → ∃ b, parse_bbox t = .ok b ∧
          some d = some (model.ObjectDomain.from_bounding_box b)) ∧ (some d = none ↔ o.bbox = none ∧ o.area = none) := by
        intro d
        simp [hn, ha]
      have any_ok : ∀ (x : Except String (model.ObjectDomain α)), Q3Ens (Except.map some x) fun r =>
          (∀ t, o.bbox = some t → ∃ b, parse_bbox t = .ok b ∧ r = some (model.ObjectDomain.from_bounding_box b)) ∧
          (r = none ↔ o.bbox = none ∧ o.area = none) := by
        intro x r hr
        cases x with
        | error e => cases hr
        | ok d => cases hr; exact some_ok d
      have err_ok : ∀ (f : model.FactoryError → String) (x : Except model.FactoryError (model.ObjectDomain α)),
          Q3Ens (Except.mapError f (Except.map some x)) fun r =>
          (∀ t, o.bbox = some t → ∃ b, parse_bbox t = .ok b ∧ r = some (model.ObjectDomain.from_bounding_box b)) ∧
          (r = none ↔ o.bbox = none ∧ o.area = none) := by
        intro f x r hr
        cases x with
        | error e => cases hr
        | ok d => cases hr; exact some_ok d
      repeat' first
        | with_reducible exact q3e_throw
        | with_reducible exact q3e_throw_bind
        | with_reducible refine q3e_pure (some_ok _)
        | with_reducible exact err_ok _ _
        | with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible refine q3e_any (fun _ => ?_)
    · next ha =>
      have : o.area = none := by cases k : o.area <;> simp_all
      exact q3e_pure ⟨by simp [hn], by simp [hn, this]⟩

/-- At most one newline is taken off the end of the text, and nothing else. -/
theorem q3_without_final_newline (t : String) :
    without_final_newline (α := α) t = t ∨ t = without_final_newline (α := α) t ++ "\n" := by
  unfold without_final_newline
  split
  · next s h =>
    right
    unfold Rs.stripSuffix at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    have hp := List.find?_some hk
    have hm := List.mem_of_find?_eq_some hk
    rw [List.mem_range] at hm
    simp only [beq_iff_eq] at hp
    have hd : t.toList.drop k = ['\n'] := by
      cases e : t.toList.drop k with
      | nil => rw [e] at hp; simp [Rs.pChar, Rs.pFn] at hp
      | cons c r =>
        rw [e] at hp
        have hl := congrArg List.length e
        simp only [List.length_drop, List.length_cons, String.length_toList] at hl
        simp only [Rs.pChar, Rs.pFn, beq_iff_eq] at hp
        split at hp
        · next hc =>
          simp only [Option.some.injEq] at hp
          have : r = [] := List.length_eq_zero_iff.1 (by omega)
          rw [hc, this]
        · cases hp
    apply String.toList_injective
    rw [String.toList_append, String.toList_ofList]
    conv_lhs => rw [← List.take_append_drop k t.toList, hd]
    rfl
  · left; rfl

/-- The text of an area is only shortened, from its end. -/
theorem q3_cut_at_dash (t : String) : (cut_at_dash (α := α) t).toList <+: t.toList := by
  have key : ∀ (s : List Char) (n : ℕ) (l), Rs.takeBytes s n = some l → l <+: s := by
    intro s
    induction s with
    | nil =>
      intro n l h
      cases n with
      | zero => cases h; exact List.prefix_rfl
      | succ n => cases h
    | cons c s ih =>
      intro n l h
      cases n with
      | zero => cases h; exact List.nil_prefix
      | succ n =>
        unfold Rs.takeBytes at h
        split at h
        · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
          exact List.cons_prefix_cons.2 ⟨rfl, ih _ _ hm⟩
        · cases h
  unfold cut_at_dash
  split
  · next pos _ =>
    unfold Rs.sliceStr Rs.getStr
    split
    · exact List.nil_prefix
    · cases h : Rs.takeBytes t.toList pos.toNat with
      | none => exact List.nil_prefix
      | some l =>
        have h0 : Rs.takeBytes t.toList (Int.toNat 0) = some [] := by
          cases t.toList <;> rfl
        rw [h0]
        simpa [bind, pure] using key _ _ _ h
  · exact List.prefix_rfl

/-! ### Objects -/

/-- What `create_crs` gives is a CRS, the one read from the text. -/
theorem q3_create_crs (db : Db) (t : String) (o : Obj) (h : create_crs db t = .ok o) :
    ∃ c, o = .Crs c ∧ Gen.iso19111.json.create_from_user_input t db = .ok c := by
  unfold create_crs at h
  cases k : Gen.iso19111.json.create_from_user_input t db with
  | error e => rw [k] at h; cases h
  | ok c => rw [k] at h; cases h; exact ⟨c, rfl, rfl⟩

/-- Every object that is read is described, but for a parametric or temporal datum and a dated CRS, and it is described as what it is. -/
theorem q3_described (u : User) :
    (∃ e, described u = .error e) ↔ (∃ d, u = .ParametricDatum d) ∨ (∃ d, u = .TemporalDatum d) ∨ ∃ d, u = .CoordinateMetadata d := by
  unfold described
  cases u <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind, Except.bind]

/-- Of two CRSs, at most one is made 3D, only when the other is 3D and it is not, and it is promoted with the database; else both are left. -/
theorem q3_promote_by_name (db : Db) (s t : String) (a b : model.Crs α) :
    promote_by_name db s t a b = (a, b) ∨
    (promote_by_name db s t a b = (promote db a, b) ∧ is_3d b = true ∧ is_3d a = false) ∨
    (promote_by_name db s t a b = (a, promote db b) ∧ is_3d a = true ∧ is_3d b = false) := by
  unfold promote_by_name
  simp only [Id.run]
  split
  · next h =>
    split
    · right; left; exact ⟨rfl, h.1.1.1, by simpa using h.1.1.2⟩
    · left; rfl
  · split
    · next h =>
      split
      · right; right; exact ⟨rfl, h.1.1.1, by simpa using h.1.1.2⟩
      · left; rfl
    · left; rfl

/-- The text of a PROJ-based operation is only given for a conversion that has neither a source nor a target CRS. -/
theorem q3_proj_based_text (o : model.CoordinateOperation α) (t : String) (h : proj_based_text o = some t) :
    ∃ c, o = .Conversion c ∧ c.source_crs = none ∧ c.target_crs = none ∧ (model.OperationMethod.proj_based_text c.method') = some t := by
  unfold proj_based_text at h
  simp only [Id.run] at h
  split at h
  · next c =>
    split at h
    · cases h
    · next k =>
      refine ⟨c, rfl, ?_, ?_, ?_⟩
      · cases e : c.source_crs <;> simp_all
      · cases e : c.target_crs <;> simp_all
      · simpa [pure] using h
  · cases h

/-- A PROJ text exists for a CRS, an ellipsoid and an operation only; WKT for these, a datum and an ensemble only. -/
theorem q3_text_kinds (db : Db) (o : Obj) (opt : Options α) (l : pipeline.ProjLines) (c : wkt.WktConvention) :
    ((∃ t, proj_text o db l = .ok (some t)) → (∃ x, o = .Crs x) ∨ (∃ x, o = .Ellipsoid x) ∨ ∃ x, o = .Operation x) ∧
    ((∃ t, Gen.projinfo.wkt o db opt c = .ok t) → (∃ x, o = .Crs x) ∨ (∃ x, o = .Ellipsoid x) ∨ (∃ x, o = .Operation x) ∨
      (∃ x, o = .Datum x) ∨ ∃ x, o = .DatumEnsemble x) := by
  constructor
  · rintro ⟨t, h⟩
    unfold proj_text at h
    cases o <;> first | simp; done | cases h
  · rintro ⟨t, h⟩
    unfold Gen.projinfo.wkt at h
    cases o <;> first | simp; done | (dsimp only at h; split at h <;> cases h)

/-- SQL is written only with `--output-id`. -/
theorem q3_sql_text (db : Db) (o : Obj) (opt : Options α) (t : String) (h : sql_text o db opt = .ok t) : opt.output_id.isSome = true := by
  unfold sql_text at h
  split at h
  · next k => simp [k]
  · cases h

/-- A dated CRS is only looked for in a text that has an `@` or is JSON, and what is found is what the text says. -/
theorem q3_read_dated (db : Db) (t : String) (m : coordinate_metadata.CoordinateMetadata α) (h : read_dated db t = .ok (some m)) :
    (Rs.contains t (Rs.pChar '@') = true ∨ looks_like_json (α := α) t = true) ∧
      Gen.iso19111.json.create_object_from_user_input t db = .ok (.CoordinateMetadata m) := by
  unfold read_dated at h
  split at h
  · cases h
  · next k =>
    refine ⟨by by_contra q; push Not at q; exact k q, ?_⟩
    split at h
    · next e => cases h; exact e
    · cases h
    · cases h

/-- The callback of a run never changes its status. -/
theorem q3_run_with_callback (c : Option Gen.context.Context) (a : Array String) (f : Option (LogLevel → String → Unit)) :
    run_with_callback (α := α) c a f = (run_on (α := α) c a).status := by
  unfold run_with_callback
  cases f with
  | none => rfl
  | some g => simp only [Id.run]; first | rfl | (split <;> rfl)

/-- No line of the search path is empty. -/
theorem q3_searchpaths (p : String) (h : p ∈ searchpaths (α := α)) : p ≠ "" := by
  unfold searchpaths at h
  simp only [Id.run] at h
  split at h
  · next proj _ =>
    cases k : Gen.proj.Proj.lib_info (α := α) proj with
    | error e => simp [k, pure, Except.map, Except.toOption] at h; cases h; rename_i h; cases h
    | ok i =>
      simp [k, pure, Except.map, Except.toOption] at h
      rintro rfl
      simp at h
  · simp [pure] at h

end ProjModel.Q3Projinfo
