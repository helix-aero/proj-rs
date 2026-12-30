import ProjModel.Gen.iso19111.json.s16
import ProjModel.Gen.iso19111.json.s17
import Mathlib.Tactic

/-! # Reading what a user writes: which reader answers, and what it can give -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.Q3Json

open ProjModel Gen.iso19111 Gen.iso19111.json

variable {α : Type} [Num α]

local notation "Db" => factory.DatabaseContext α
local notation "Js" => Gen.crs_text.Object α
local notation "CrsG" => Gen.iso19111.model.Crs α
local notation "deep" => Gen.crs.ignf_definition.deep (α := α)
/-- The functions of the same recursive group, one level down. -/
local notation "sub" => Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()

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

private theorem q3e_mono {x : Except ε β} {P Q : β → Prop} (h : Q3Ens x P) (k : ∀ a, P a → Q a) : Q3Ens x Q := fun r e => k r (h r e)

private theorem q3e_map {x : Except ε β} {f : β → γ} {Q : γ → Prop} (h : ∀ a, x = .ok a → Q (f a)) : Q3Ens (Except.map f x) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => cases e; exact h a rfl

private theorem q3e_self {x : Except ε β} : Q3Ens x fun r => x = .ok r := fun _ h => h

end ens

/-! ### The text of the user -/

/-- The space around a text never changes what is read. -/
theorem q3_read_user_object_trim (a b : String) (db : Option Db) (r : InitRules) (h : Rs.trim a = Rs.trim b) :
    read_user_object a db r = read_user_object b db r ∧ create_user_object a db r = create_user_object b db r := by
  have : read_user_object a db r = read_user_object b db r := by
    unfold read_user_object read_user_object.once
    rw [h]
  exact ⟨this, this⟩

/-- PROJJSON is refused without a database. -/
theorem q3_read_user_object_json (a : String) (r : InitRules) (h : Rs.startsWith (Rs.trim a) (Rs.pChar '{') = true) :
    ∃ e, read_user_object (α := α) a none r = .error e := by
  unfold read_user_object read_user_object.once
  dsimp only
  rw [ite_cond_eq_true _ _ (eq_true h)]
  exact ⟨_, rfl⟩

/-- A CRS is given for a text only when the text is read as a CRS: any other object is an error. -/
theorem q3_create_from_user_input (t : String) (db : Db) (c : CrsG) (h : create_from_user_input t db = .ok c) :
    ∃ n, (deep n ()).part2.iso19111_json_read_user_object t (some db) .Iso19111 = .ok (.Crs c) := by
  have step : ∀ n (db : Option Db) r (c : CrsG), create_from_user_input_with_optional_database.once (deep n) t db r = .ok c →
      (deep n ()).part2.iso19111_json_read_user_object t db r = .ok (.Crs c) := by
    intro n db r c h
    unfold create_from_user_input_with_optional_database.once at h
    cases e : (deep n ()).part2.iso19111_json_read_user_object t db r with
    | error e' => rw [e] at h; cases h
    | ok u => rw [e] at h; cases u <;> cases h; rfl
  exact ⟨999998, step 999998 _ _ _ h⟩

/-- The same with or without a database, and with the rules of `init` asked for. -/
theorem q3_create_with_optional_database (t : String) (db : Option Db) (r : InitRules) (c : CrsG) :
    create_from_user_input_with_optional_database t db r = .ok c ↔ (sub).part2.iso19111_json_read_user_object t db r = .ok (.Crs c) := by
  unfold create_from_user_input_with_optional_database create_from_user_input_with_optional_database.once
  cases e : (sub).part2.iso19111_json_read_user_object t db r with
  | error e' => constructor <;> intro h <;> cases h
  | ok u =>
    cases u <;> constructor <;> intro h <;> first | cases h; rfl | cases h

/-- Without an `@`, a text with a date is only the trimmed text read as an object. With one, the answer is that of the whole text, or a CRS
dated by what follows the first `@`. -/
theorem q3_create_object (t : String) (db : Db) (r : InitRules) (u : UserObject α)
    (h : create_object_from_user_input_with_init_rules t db r = .ok u) :
    read_user_object (Rs.trim t) (some db) r = .ok u ∨
    ∃ a b c m, Rs.splitOnce (Rs.trim t) (Rs.pChar '@') = some (a, b) ∧ read_user_object (Rs.trimEnd a) (some db) r = .ok (.Crs c) ∧
      dated_crs c (Rs.trimStart b) db = .ok m ∧ u = .CoordinateMetadata m := by
  revert h
  have plain : ∀ x : UserObject α → Prop, Q3Ens (read_user_object (Rs.trim t) (some db) r) (fun u => read_user_object (Rs.trim t) (some db) r = .ok u ∨ x u) :=
    fun x => q3e_mono q3e_self fun _ => .inl
  suffices Q3Ens (create_object_from_user_input_with_init_rules t db r) fun u => read_user_object (Rs.trim t) (some db) r = .ok u ∨
    ∃ a b c m, Rs.splitOnce (Rs.trim t) (Rs.pChar '@') = some (a, b) ∧ read_user_object (Rs.trimEnd a) (some db) r = .ok (.Crs c) ∧
      dated_crs c (Rs.trimStart b) db = .ok m ∧ u = .CoordinateMetadata m from fun h => this _ h
  unfold create_object_from_user_input_with_init_rules
  dsimp only
  split
  · next a b e =>
    split
    · next x hx => with_reducible exact q3e_pure (.inl hx)
    · with_reducible refine q3e_ite (fun _ => ?_) (fun _ => plain _)
      with_reducible refine q3e_bind q3e_self (fun v hv => ?_)
      split
      · next c =>
        with_reducible refine q3e_map (fun m hm => ?_)
        with_reducible exact .inr ⟨a, b, c, m, e, hv, hm, rfl⟩
      · with_reducible exact plain _
  · with_reducible exact plain _

/-- The date of a dated CRS is a number, and the dated CRS is the one built from this CRS and this number. -/
theorem q3_dated_crs (c : CrsG) (t : String) (db : Db) (m : coordinate_metadata.CoordinateMetadata α) (h : dated_crs c t db = .ok m) :
    ∃ e : α, (Rs.parseF t : Except Unit α) = .ok e ∧ coordinate_metadata.CoordinateMetadata.create c e db = .ok m := by
  unfold dated_crs at h
  cases e : (Rs.parseF t : Except Unit α) with
  | error e' => rw [e] at h; cases h
  | ok x =>
    rw [e] at h
    refine ⟨x, rfl, ?_⟩
    dsimp only [bind, Except.bind, Except.mapError] at h
    cases k : coordinate_metadata.CoordinateMetadata.create c x db with
    | error e' => rw [k] at h; cases h
    | ok y => rw [k] at h; cases h; rfl

/-! ### Other readers -/

/-- Every object of a WKT is given, but for an identifier alone and a node that is not known. -/
theorem q3_wkt_object (o : wkt_import.WktObject α) :
    (∃ e, wkt_object o = .error e) ↔ (∃ i, o = .Identifier i) ∨ o = .Unknown := by
  unfold wkt_object
  cases o <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind, Except.bind]

/-- What is read as WKT is an object of the parser that `wkt_object` accepts. -/
theorem q3_wkt_user_object (t : String) (db : Option Db) (u : UserObject α) (h : wkt_user_object t db = .ok u) :
    ∃ p w q, (sub).part2.iso19111_wkt_import_WktParser_create_from_wkt p t = .ok (w, q) ∧ wkt_object w = .ok u := by
  unfold wkt_user_object wkt_user_object.once at h
  dsimp only at h
  have key : ∀ p, ((sub).part2.iso19111_wkt_import_WktParser_create_from_wkt p t >>= fun x => wkt_object x.1) = .ok u →
      ∃ p w q, (sub).part2.iso19111_wkt_import_WktParser_create_from_wkt p t = .ok (w, q) ∧ wkt_object w = .ok u := by
    intro p h
    cases e : (sub).part2.iso19111_wkt_import_WktParser_create_from_wkt p t with
    | error e' => rw [e] at h; cases h
    | ok x => rw [e] at h; exact ⟨p, x.1, x.2, e, h⟩
  split at h <;> exact key _ h

/-- An object given for a name is the CRS of a compound name, or one that the database finds for the name; when it was found by an approximate
name, its own name is shorter than twice the text. -/
theorem q3_object_from_name (t : String) (db : Db) (u : UserObject α) (h : object_from_name t db = .ok (some u)) :
    (∃ c, (sub).part1.iso19111_json_compound_of_names t db = some c ∧ u = .Crs c) ∨
    ∃ m k o, (sub).part2.iso19111_json_search_object db t m k = .ok (some o) ∧ user_object_of o = .ok u ∧
      (m = .Exact ∨ Rs.slen (authority_object_name (α := α) o) < 2 * Rs.slen t) := by
  revert h
  let K : UserObject α → Prop := fun u =>
    (∃ c, (sub).part1.iso19111_json_compound_of_names t db = some c ∧ u = .Crs c) ∨
    ∃ m k o, (sub).part2.iso19111_json_search_object db t m k = .ok (some o) ∧ user_object_of o = .ok u ∧
      (m = .Exact ∨ Rs.slen (authority_object_name (α := α) o) < 2 * Rs.slen t)
  suffices Q3Ens (object_from_name t db) fun r => ∀ u, r = some u → K u from fun h => this _ h _ rfl
  unfold object_from_name object_from_name.once
  dsimp only
  refine q3e_bind (q3e_loop _ _ (fun r => ∀ u, r = some u → K u) ?_) ?_
  · intro p _ s
    refine q3e_bind q3e_self (fun f hf => ?_)
    have nothing : ∀ x, (ForInStep.yield ((none : Option (Option (UserObject α))), ())).value.1 = some x → ∀ u, x = some u → K u := by
      simp [ForInStep.value]
    have byname : ∀ (z : Option CrsG) (C : CrsG → Prop) [∀ c, Decidable (C c)], (∀ c, z = some c → K (.Crs c)) →
        Q3Ens (match z with
          | some crs => if C crs then pure (ForInStep.done (some (some (UserObject.Crs crs)), ())) else pure (ForInStep.yield (none, ()))
          | _ => pure (ForInStep.yield (none, ())) : Except model.FactoryError _) fun r => ∀ x, r.value.1 = some x → ∀ u, x = some u → K u := by
      intro z C _ hz
      split
      · next c =>
        refine q3e_ite (fun _ => q3e_pure ?_) (fun _ => q3e_pure nothing)
        rintro _ ⟨⟩ _ ⟨⟩
        exact hz c rfl
      · exact q3e_pure nothing
    split
    · next o =>
      refine q3e_ite (fun k => ?_) (fun _ => byname _ _ fun c hc => .inl ⟨c, hc, rfl⟩)
      refine q3e_bind (q3e_map (Q := fun z => ∀ u, z = some u → K u) ?_) (fun a ha => q3e_pure ?_)
      · rintro u hu _ ⟨⟩
        refine .inr ⟨_, _, o, hf, hu, ?_⟩
        rcases k with k | k
        · left; rw [ite_cond_eq_false _ _ (eq_false k)]
        · exact .inr k
      · rintro _ ⟨⟩; exact ha
    · exact byname _ _ fun c hc => .inl ⟨c, hc, rfl⟩
  · intro s hs
    split
    · next r hr => exact q3e_pure (hs _ hr)
    · exact q3e_pure (by simp)

/-- A dated CRS in PROJJSON has a `crs`; without a `coordinateEpoch` it has no epoch, and with one its epoch is this number. -/
theorem q3_read_coordinate_metadata (o : Js) (db : Db) (m : coordinate_metadata.CoordinateMetadata α)
    (h : read_coordinate_metadata o db = .ok m) :
    (o.get "crs").isSome = true ∧ ∃ c, (o.get "coordinateEpoch" = none ∧ coordinate_metadata.CoordinateMetadata.create_without_epoch c = .ok m) ∨
      ∃ v x, o.get "coordinateEpoch" = some v ∧ v.as_f64 = some x ∧
        (sub).part0.iso19111_coordinate_metadata_CoordinateMetadata_create c x db = .ok m := by
  revert h
  suffices Q3Ens (read_coordinate_metadata o db) fun m => (o.get "crs").isSome = true ∧ ∃ c, (o.get "coordinateEpoch" = none ∧
      coordinate_metadata.CoordinateMetadata.create_without_epoch c = .ok m) ∨ ∃ v x, o.get "coordinateEpoch" = some v ∧ v.as_f64 = some x ∧
        (sub).part0.iso19111_coordinate_metadata_CoordinateMetadata_create c x db = .ok m from fun h => this _ h
  unfold read_coordinate_metadata read_coordinate_metadata.once
  dsimp only
  with_reducible refine q3e_bind q3e_self (fun w hw => ?_)
  have some_crs : (o.get "crs").isSome = true := by
    cases e : o.get "crs" with
    | none => rw [e] at hw; cases hw
    | some v => rfl
  have value : ∀ (v : Option α) (e : Gen.iso19111.model.FactoryError) x, Rs.okOr v e = .ok x → v = some x := by
    intro v e x h
    cases v with
    | none => cases h
    | some y => cases h; rfl
  split
  · split
    · next k => with_reducible exact q3e_mono q3e_self fun m hm => ⟨some_crs, _, .inl ⟨k, hm⟩⟩
    · next v k =>
      with_reducible refine q3e_bind q3e_self (fun x hx => ?_)
      with_reducible exact q3e_mono q3e_self fun m hm => ⟨some_crs, _, .inr ⟨v, x, k, value _ _ _ hx, hm⟩⟩
  · with_reducible refine q3e_any fun _ => ?_
    with_reducible refine q3e_any fun _ => ?_
    split
    · next k => with_reducible exact q3e_mono q3e_self fun m hm => ⟨some_crs, _, .inl ⟨k, hm⟩⟩
    · next v k =>
      with_reducible refine q3e_bind q3e_self (fun x hx => ?_)
      with_reducible exact q3e_mono q3e_self fun m hm => ⟨some_crs, _, .inr ⟨v, x, k, value _ _ _ hx, hm⟩⟩

/-- The members found for the name of an ensemble are those of one ensemble that the database finds for this name, or none. -/
theorem q3_ensemble_members (db : Db) (n : String) (a : Array (model.Datum α)) (h : ensemble_members_by_name db n = .ok a) :
    a = #[] ∨ ∃ e l, (sub).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (factory.AuthorityFactory.create db "") n
      #[factory.ObjectType.DatumEnsemble] factory.NameMatch.Approximate 1 = .ok l ∧ factory.AuthorityObject.DatumEnsemble e ∈ l ∧
      a = e.members' := by
  revert h
  suffices Q3Ens (ensemble_members_by_name db n) fun a => a = #[] ∨ ∃ e l,
      (sub).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (factory.AuthorityFactory.create db "") n
        #[factory.ObjectType.DatumEnsemble] factory.NameMatch.Approximate 1 = .ok l ∧ factory.AuthorityObject.DatumEnsemble e ∈ l ∧
      a = e.members' from fun h => this _ h
  unfold ensemble_members_by_name ensemble_members_by_name.once
  dsimp only
  with_reducible refine q3e_bind q3e_self (fun l hl => q3e_pure ?_)
  split
  · next e he => exact .inr ⟨e, l, hl, Array.mem_of_getElem? he, rfl⟩
  · exact .inl rfl

/-- A URN of several objects gives a compound CRS, unless it is a CRS with a system of coordinates and an operation: then a derived one. -/
theorem q3_urn_combination (t : String) (db : Db) (c : CrsG) (h : crs_from_urn_combination t db = .ok c) :
    (∃ x, c = .Compound x) ∨ (sub).part1.iso19111_json_crs_from_urn_derived (Rs.split t (Rs.pChar ',')) db = .ok c := by
  revert h
  suffices Q3Ens (crs_from_urn_combination t db) fun c => (∃ x, c = .Compound x) ∨
    (sub).part1.iso19111_json_crs_from_urn_derived (Rs.split t (Rs.pChar ',')) db = .ok c from fun h => this _ h
  unfold crs_from_urn_combination crs_from_urn_combination.once
  dsimp only
  refine q3e_ite (fun _ => ?_) (fun _ => ?_)
  · with_reducible exact q3e_mono q3e_self fun x hx => .inr hx
  · with_reducible exact q3e_any fun s => q3e_any fun x => q3e_pure (.inl ⟨x, rfl⟩)

/-- An object read for a URN is the answer of the reader for one authority: that of the URN or a versioned one. -/
theorem q3_read_urn_object {T : Type} [Inhabited T] (db : Db) (a v : String) (read : factory.AuthorityFactory α → Except model.FactoryError T)
    (x : T) (h : read_urn_object db a v read = .ok x) : ∃ b, read (factory.AuthorityFactory.create db b) = .ok x := by
  have key : ∀ n a v, Q3Ens ((read_urn_object.deep n ()).iso19111_json_read_urn_object db a v read) fun x =>
      ∃ b, read (factory.AuthorityFactory.create db b) = .ok x := by
    intro n
    induction n with
    | zero => intro a v x h; cases h
    | succ n ih =>
      intro a v
      change Q3Ens (read_urn_object.once (read_urn_object.deep n) db a v read) _
      unfold read_urn_object.once
      dsimp only
      split
      · next y hy => exact q3e_pure ⟨a, hy⟩
      · refine q3e_ite (fun _ => ?_) (fun _ => ?_)
        · refine q3e_bind (q3e_loop _ _ (fun x => ∃ b, read (factory.AuthorityFactory.create db b) = .ok x) ?_) ?_
          · intro i _ s
            split
            · next y hy => exact q3e_pure (by rintro _ ⟨⟩; exact ih _ _ _ hy)
            · exact q3e_pure (by simp [ForInStep.value])
          · intro s hs
            split
            · next y hy => exact q3e_pure (hs _ hy)
            · exact q3e_throw
        · split
          · exact ih _ _
          · exact q3e_throw
  exact key (Rs.loopFuel + 1) a v x h

/-- A URN of the authority OGC with a code `AUTO…` becomes a text that begins by `AUTO:`; no other URN does. -/
theorem q3_auto_from_urn (t r : String) (h : auto_from_urn (α := α) t = some r) :
    (∃ b, r = "AUTO:" ++ b) ∧ 7 < (Rs.split t (Rs.pChar ':')).size ∧ Rs.getO (Rs.split t (Rs.pChar ':')) 4 = some "OGC" := by
  unfold auto_from_urn at h
  dsimp only at h
  cases e : Rs.getO (Rs.split t (Rs.pChar ':')) 6 with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    dsimp only [bind, Option.bind] at h
    split at h
    · cases h
    · next k =>
      push Not at k
      obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k
      cases f : Rs.find t (Rs.pStr ":AUTO") with
      | none => rw [f] at h; cases h
      | some m =>
        rw [f] at h
        cases h
        refine ⟨⟨_, rfl⟩, by simpa using k1, ?_⟩
        cases g : Rs.getO (Rs.split t (Rs.pChar ':')) 4 with
        | none => rw [g] at k3; simp at k3
        | some a => rw [g] at k3; simpa using k3

/-- A PROJ string read as an operation is a conversion, and the text has no `init=`. -/
theorem q3_operation_of_text (t : String) (o : model.CoordinateOperation α) (h : proj_based_operation_of_text t = some (.ok o)) :
    (∃ c, o = .Conversion c ∧ model.Conversion.create_proj_based (α := α) (buildop.OpProps.new (α := α)) (Rs.trim t) = .ok c) ∧
      Rs.contains (Rs.trim t) (Rs.pStr "init=") = false := by
  unfold proj_based_operation_of_text at h
  simp only [Id.run] at h
  split at h
  · cases h
  · next k =>
    push Not at k
    refine ⟨?_, by simpa using k.1.2⟩
    have key : (some (Except.map model.CoordinateOperation.Conversion (model.Conversion.create_proj_based (α := α) (buildop.OpProps.new (α := α)) (Rs.trim t))) :
        Option (Except model.FactoryError (model.CoordinateOperation α))) = some (.ok o) →
        ∃ c, o = .Conversion c ∧ model.Conversion.create_proj_based (α := α) (buildop.OpProps.new (α := α)) (Rs.trim t) = .ok c := by
      intro h
      cases e : model.Conversion.create_proj_based (α := α) (buildop.OpProps.new (α := α)) (Rs.trim t) with
      | error e' => rw [e] at h; cases h
      | ok c => rw [e] at h; cases h; exact ⟨c, rfl, rfl⟩
    split at h
    · split at h
      · cases h
      · exact key h
    · exact key h

/-- A Cartesian system without axes is east, north in metres. -/
theorem q3_read_cartesian_cs (o : Js) (h : (o.get "axis").bind (Gen.crs_text.Value.as_array) = none) :
    read_cartesian_cs o = .ok (model.CartesianCS.create_easting_northing model.UnitOfMeasure.metre) := by
  unfold read_cartesian_cs
  rw [h]
  rfl

/-- A datum has the name written, WGS 84 when no ellipsoid is written and Greenwich when no meridian is, and no frame epoch. -/
theorem q3_read_datum (o : Js) (db : Db) (d : model.GeodeticReferenceFrame α) (h : read_datum o db = .ok d) :
    (o.get "ellipsoid" = none → d.ellipsoid = model.Ellipsoid.wgs84) ∧
    (o.get "prime_meridian" = none → d.prime_meridian = model.PrimeMeridian.greenwich) ∧ d.frame_epoch = none := by
  revert h
  suffices Q3Ens (read_datum o db) fun d => (o.get "ellipsoid" = none → d.ellipsoid = model.Ellipsoid.wgs84) ∧
    (o.get "prime_meridian" = none → d.prime_meridian = model.PrimeMeridian.greenwich) ∧ d.frame_epoch = none from fun h => this _ h
  unfold read_datum
  dsimp only
  refine q3e_bind q3e_self fun e he => ?_
  refine q3e_bind q3e_self fun p hp => ?_
  refine q3e_any fun i => ?_
  have h1 : o.get "ellipsoid" = none → e = none := by
    intro k; rw [k] at he; cases he; rfl
  have h2 : o.get "prime_meridian" = none → p = none := by
    intro k; rw [k] at hp; cases hp; rfl
  split <;> split <;> exact q3e_pure ⟨fun k => by simp [h1 k], fun k => by simp [h2 k], rfl⟩

end ProjModel.Q3Json
