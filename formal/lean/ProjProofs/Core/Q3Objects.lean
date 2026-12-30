import ProjModel.Gen.projinfo
import Mathlib.Tactic

/-! # projinfo: the object read for each kind, the heading of an operation, the names suggested -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Q3Objects

open ProjModel Gen.iso19111 Gen.projinfo

variable {α : Type} [Num α]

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

/-- With `-k operation`, JSON and WKT are read as without it; else `authority:code` is an operation of the database, any other text with a
colon or an equals sign is read as without `-k`, and the rest is a name. -/
theorem q3_operation_object (db : factory.DatabaseContext α) (t : String) (o : factory.AuthorityObject α) (h : operation_object db t = .ok o) :
    ((looks_like_json (α := α) t = true ∨ json.opens_as_wkt (α := α) t = true) ∧ create_default db t = .ok o) ∨
    (¬ (looks_like_json (α := α) t = true ∨ json.opens_as_wkt (α := α) t = true) ∧
      ((∃ a c p, Rs.split t (Rs.pChar ':') = #[a, c] ∧ o = .Operation p ∧
        factory.AuthorityFactory.create_coordinate_operation (factory.AuthorityFactory.create db a) c .Proj = .ok p) ∨
      (Rs.contains t (Rs.pAny #[':', '=']) = true ∧ create_default db t = .ok o) ∨
      (Rs.contains t (Rs.pAny #[':', '=']) ≠ true ∧ named_object db t .Operation = .ok o))) := by
  revert h
  have same : ∀ x : Except String (factory.AuthorityObject α), (do return (← x)) = x := fun _ => rfl
  unfold operation_object
  dsimp only
  by_cases k : looks_like_json (α := α) t = true ∨ json.opens_as_wkt (α := α) t = true
  · rw [if_pos k]
    intro h
    exact .inl ⟨k, (same _).symm.trans h⟩
  rw [if_neg k]
  intro h
  refine .inr ⟨k, ?_⟩
  revert h
  generalize hs : Rs.split t (Rs.pChar ':') = s
  split
  · next h2 =>
    obtain ⟨a, c, rfl⟩ : ∃ a c, s = #[a, c] := by
      obtain ⟨l⟩ := s
      match l, h2 with
      | [a, c], _ => exact ⟨a, c, rfl⟩
    intro e
    change (Except.mapError _ (Except.map _ (factory.AuthorityFactory.create_coordinate_operation (factory.AuthorityFactory.create db a) c .Proj)) = _) at e
    cases k : factory.AuthorityFactory.create_coordinate_operation (factory.AuthorityFactory.create db a) c .Proj with
    | error x => rw [k] at e; cases e
    | ok p => rw [k] at e; cases e; exact .inl ⟨a, c, p, rfl, rfl, k⟩
  · by_cases w : Rs.contains t (Rs.pAny #[':', '=']) = true
    · rw [if_pos w]
      intro h
      exact .inr (.inl ⟨w, (same _).symm.trans h⟩)
    · rw [if_neg w]
      intro h
      exact .inr (.inr ⟨w, h⟩)

/-- A text that the engine reads as an operation is one, or is refused: it is not tried as a CRS or as a name. -/
theorem q3_create_default (db : factory.DatabaseContext α) (t : String) (x : Except model.FactoryError (model.CoordinateOperation α))
    (h : json.proj_based_operation_of_text t = some x) (o : factory.AuthorityObject α) :
    create_default db t = .ok o ↔ ∃ p, x = .ok p ∧ o = .Operation p := by
  unfold create_default
  rw [h]
  cases x with
  | error e =>
    constructor
    · intro k
      cases k
    · rintro ⟨p, k, _⟩
      cases k
  | ok p =>
    constructor
    · intro k
      cases k
      exact ⟨p, rfl, rfl⟩
    · rintro ⟨q, k, l⟩
      cases k
      rw [l]
      rfl

/-- A text looks like WKT when a bracket opens after a keyword that is not empty, of letters and `_` alone. -/
theorem q3_looks_like_wkt (t : String) : looks_like_wkt (α := α) t = true ↔
    ∃ k r, Rs.splitOnce (Rs.trimStart t) (Rs.pChar '[') = some (k, r) ∧ (Rs.trimEnd k).isEmpty = false ∧
      ∀ c ∈ Rs.chars (Rs.trimEnd k), Rs.isAlpha (Rs.cp c) = true ∨ c = '_' := by
  unfold looks_like_wkt
  simp only [Id.run]
  cases h : Rs.splitOnce (Rs.trimStart t) (Rs.pChar '[') with
  | none => simp [pure]
  | some p =>
    obtain ⟨k, r⟩ := p
    simp only [pure, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨k, r, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨e, _⟩, h⟩ => e ▸ h⟩

/-- The heading of an operation is its identifier, its name, its accuracy and its area, then a warning exactly when it is ballpark, a word on the
grids only when they are checked, and one exactly when it depends on the time. -/
theorem q3_operation_heading (db : factory.DatabaseContext α) (o : model.CoordinateOperation α) (g : Option factory.GridAvailabilityUse) :
    ∃ i a d n : String, operation_heading db o g = i ++ ", " ++ o.name ++ ", " ++ a ++ ", " ++ d ++
      (if o.has_ballpark_transformation = true then ", has ballpark transformation" else "") ++ n ++
      (if o.requires_per_coordinate_input_time = true then ", time-dependent operation" else "") ∧
      (n = "" ∨ n = ", at least one grid missing" ∨ n = ", at least one grid missing on the system, but available on CDN") ∧
      (g = none → n = "") := by
  unfold operation_heading
  dsimp only [Id.run]
  generalize (Option.map (fun (identifier : model.Identifier) => (model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (model.Identifier.code' (α := α) identifier)) (Rs.getO (model.CoordinateOperation.identifiers o) 0)).getD "unknown id" = i
  have key : ∀ y : String, y ++ ", at least one grid missing" ++ " on the system, but available on CDN" =
      y ++ ", at least one grid missing on the system, but available on CDN" := by
    intro y
    rw [String.append_assoc]
    rfl
  have area : ∃ d, (Rs.getO o.domains 0).bind model.ObjectDomain.area' = some d ∨
      (Rs.getO o.domains 0).bind model.ObjectDomain.area' = none ∧ d = "unknown domain of validity" := by
    cases (Rs.getO o.domains 0).bind model.ObjectDomain.area' with
    | none => exact ⟨_, .inr ⟨rfl, rfl⟩⟩
    | some d => exact ⟨d, .inl rfl⟩
  have none' : ∀ y : String, y ++ ", unknown domain of validity" = y ++ ", " ++ "unknown domain of validity" := by
    intro y
    rw [String.append_assoc]
    rfl
  obtain ⟨d, hd⟩ := area
  rcases hd with hd | ⟨hd, rfl⟩ <;> rw [hd] <;> by_cases hb : o.has_ballpark_transformation = true <;>
    by_cases ht : o.requires_per_coordinate_input_time = true <;>
    simp only [hb, ht, ite_true, ite_false, Bool.false_eq_true, String.append_empty, key, none'] <;>
    (split
     · next policy =>
        split
        · split
          · exact ⟨i, _, _, ", at least one grid missing on the system, but available on CDN", rfl, .inr (.inr rfl), by simp⟩
          · exact ⟨i, _, _, ", at least one grid missing", rfl, .inr (.inl rfl), by simp⟩
        · first
          | exact ⟨i, _, _, "", congrArg (· ++ ", time-dependent operation") String.append_empty.symm, .inl rfl, by simp⟩
          | exact ⟨i, _, _, "", String.append_empty.symm, .inl rfl, by simp⟩
     · first
       | exact ⟨i, _, _, "", congrArg (· ++ ", time-dependent operation") String.append_empty.symm, .inl rfl, by simp⟩
       | exact ⟨i, _, _, "", String.append_empty.symm, .inl rfl, by simp⟩)

/-- The names suggested to complete `horizontal+` are those of vertical CRSs that are not deprecated and have known bounds, separated by spaces;
nothing is written when there is none. -/
theorem q3_vertical_suggestions (db : factory.DatabaseContext α) (t s : String) (h : vertical_suggestions db t = .ok s) :
    s = "" ∨ ∃ (a : String) (w : Array String), w ≠ #[] ∧ s = Rs.join w " " ++ "\n" ∧
      ∀ x ∈ w, ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧ i.deprecated ≠ true ∧
        i.west_lon.isNone ≠ true ∧ i.type_name = "vertical" := by
  revert h
  suffices Q3Ens (vertical_suggestions db t) fun s => s = "" ∨ ∃ (a : String) (w : Array String), w ≠ #[] ∧ s = Rs.join w " " ++ "\n" ∧
      ∀ x ∈ w, ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧ i.deprecated ≠ true ∧
        i.west_lon.isNone ≠ true ∧ i.type_name = "vertical" from fun h => this _ h
  unfold vertical_suggestions
  with_reducible refine q3e_any fun c => ?_
  dsimp only
  split
  · next crs _ =>
    with_reducible refine q3e_ite (fun _ => q3e_pure (.inl rfl)) (fun _ => ?_)
    with_reducible refine q3e_ite (fun _ => q3e_pure (.inl rfl)) (fun _ => ?_)
    generalize (Option.map (fun (identifier : model.Identifier) => model.Identifier.code_space' (α := α) identifier) (Rs.getO (model.Crs.identifiers crs) 0)).getD default = a
    with_reducible refine q3e_bind (P := fun w : Array String => ∀ x ∈ w, ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧
        i.deprecated ≠ true ∧ i.west_lon.isNone ≠ true ∧ i.type_name = "vertical") ?_ ?_
    · with_reducible refine q3e_array _ _ _ _ (by simp) fun n w hw => ?_
      with_reducible refine q3e_ite (fun _ => q3e_done (I := fun w : Array String => ∀ x ∈ w, ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧
        i.deprecated ≠ true ∧ i.west_lon.isNone ≠ true ∧ i.type_name = "vertical") hw) (fun _ => ?_)
      with_reducible refine q3e_bind (P := fun w : Array String => ∀ x ∈ w, ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧
        i.deprecated ≠ true ∧ i.west_lon.isNone ≠ true ∧ i.type_name = "vertical") ?_ (fun v hv => q3e_yield (I := fun w : Array String => ∀ x ∈ w, ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧
        i.deprecated ≠ true ∧ i.west_lon.isNone ≠ true ∧ i.type_name = "vertical") hv)
      rw [← Array.forIn_toList]
      with_reducible refine q3e_mem _ _ _ _ hw fun i hi v hv => ?_
      have hi := Array.mem_toList_iff.1 hi
      with_reducible refine q3e_ite (fun _ => q3e_yield (I := fun w : Array String => ∀ x ∈ w, ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧
        i.deprecated ≠ true ∧ i.west_lon.isNone ≠ true ∧ i.type_name = "vertical") hv) (fun k => ?_)
      have hp : ∀ x ∈ v.push (escape_space (α := α) i.name), ∃ i ∈ (crs_infos db a).toOption.getD default, x = escape_space (α := α) i.name ∧
          i.deprecated ≠ true ∧ i.west_lon.isNone ≠ true ∧ i.type_name = "vertical" := by
        intro x hx
        simp only [not_or, not_not] at k
        rcases Array.mem_push.1 hx with hx | rfl
        · exact hv x hx
        · exact ⟨i, hi, rfl, k.1.1.1, k.1.1.2, k.1.2⟩
      with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
      · exact fun r e => by cases e; exact hp
      · exact fun r e => by cases e; exact hv
    · intro w hw
      with_reducible refine q3e_ite (fun _ => q3e_pure (.inl rfl)) (fun k => q3e_pure (.inr ⟨a, w, ?_, rfl, hw⟩))
      rintro rfl
      exact k rfl
  · with_reducible exact q3e_pure (.inl rfl)

end ProjModel.Q3Objects
