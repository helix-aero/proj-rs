import ProjModel.Gen.iso19111.projstring.s16
import Mathlib.Tactic

/-! # PROJ strings: which are refused, what they give, and the steps written for a pair of CRSs -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Q3ProjString

open ProjModel Gen.iso19111 Gen.iso19111.projstring

variable {α : Type} [Num α]

local notation "Db" => factory.DatabaseContext α
local notation "CrsG" => Gen.iso19111.model.Crs α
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

private theorem q3_id_loop {ι σ : Type} (l : Array ι) (f : ι → σ → Id (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → I (ForInStep.value (f i s))) : I (forIn (m := Id) l s f) := by
  rw [← Array.forIn_toList]
  have step : ∀ i ∈ l.toList, ∀ s, I s → I (ForInStep.value (f i s)) := fun i hi => step i (Array.mem_toList_iff.1 hi)
  generalize l.toList = l at step
  induction l generalizing s with
  | nil => exact h0
  | cons i l ih =>
    rw [List.forIn_cons]
    have k := step i List.mem_cons_self s h0
    change I (match (f i s : ForInStep σ) with | .done b => b | .yield b => (forIn (m := Id) l b f : σ))
    generalize f i s = r at k
    cases r with
    | done b => exact k
    | yield b => exact ih b k fun i hi => step i (List.mem_cons_of_mem _ hi)

private theorem q3_ite {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {a b : β} (ha : P a) (hb : P b) : P (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-! ### Reading -/

/-- Of the parameters of a text, only some are left: none is added and none is changed; a text with steps keeps them all. -/
theorem q3_keys_read (d : String) (t : Array (String × String)) :
    (∀ x ∈ keys_read_by_proj (α := α) d t, x ∈ t) ∧
    ((∃ x ∈ t, x.1 = "step") → keys_read_by_proj (α := α) d t = t) := by
  constructor
  · unfold keys_read_by_proj keys_read_by_proj.once
    simp only [Id.run]
    split
    · exact fun x h => h
    split
    · split
      · exact fun x h => h
      · simp only [ite_true]
        refine q3_id_loop _ _ (fun s : Array String × Array (String × String) => ∀ x ∈ s.2, x ∈ t) _ (by simp) ?_
        intro i hi s hs
        have hp : ∀ x ∈ s.2.push i, x ∈ t := by
          intro x hx
          rcases Array.mem_push.1 hx with hx | rfl
          · exact hs x hx
          · exact hi
        refine q3_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) hp ?_
        refine q3_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) ?_ ?_
        · exact q3_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) hp hs
        · exact q3_ite (P := fun r : ForInStep (Array String × Array (String × String)) => ∀ x ∈ r.value.2, x ∈ t) hp hs
    · exact fun x h => h
  · rintro ⟨x, hx, h⟩
    unfold keys_read_by_proj keys_read_by_proj.once
    have : (t.any (fun ((key, _) : (String × String)) => decide (key = "step"))) = true := by
      rw [Array.any_eq_true']
      exact ⟨x, hx, by simpa using h⟩
    simp only [Id.run]
    rw [this]
    rfl

/-- A PROJ string from which the engine makes an operation is never refused. -/
theorem q3_proj_string_refusal (d : String) (o : Gen.engine.Operation α)
    (h : (sub).part0.engine_Operation_create_keeping_unknown d = .ok o) : proj_string_refusal (α := α) d = none := by
  unfold proj_string_refusal proj_string_refusal.once
  dsimp only
  unfold Gen.log_channel.muted
  rw [h]
  rfl

/-- A PROJ string read as a CRS is a vertical one, or one that the engine does not refuse. -/
theorem q3_crs_from_proj_string (d : String) (db : Option Db) (c : CrsG) (h : crs_from_proj_string d db = .ok c) :
    bound_import.vertical_from_units (proj_tokens (α := α) d) = .ok (some c) ∨
      (sub).part2.iso19111_projstring_proj_string_refusal d = none := by
  cases hr : (sub).part2.iso19111_projstring_proj_string_refusal d with
  | none => exact .inr rfl
  | some x =>
    left
    revert h
    suffices Q3Ens (crs_from_proj_string d db) fun c => bound_import.vertical_from_units (proj_tokens (α := α) d) = .ok (some c) from
      fun h => this _ h
    unfold crs_from_proj_string crs_from_proj_string.once
    with_reducible refine q3e_bind q3e_self (fun v hv => ?_)
    split
    · with_reducible exact q3e_pure hv
    · rw [hr]
      obtain ⟨a, b⟩ := x
      dsimp only
      with_reducible exact q3e_throw_bind

/-- A pipeline reads as an operation only when its reader as a CRS refuses it for being unsupported as a CRS. -/
theorem q3_reads_as_operation (d : String) (h : pipeline_reads_as_operation (α := α) d = true) :
    pipeline_crs (α := α) d = .error (.Invalid (UNSUPPORTED_PIPELINE_CRS (α := α))) := by
  unfold pipeline_reads_as_operation at h
  simp only [Id.run, pure] at h
  have key : (match pipeline_crs (α := α) d with
      | .error (.Invalid text) => if text = UNSUPPORTED_PIPELINE_CRS (α := α) then true else false
      | _ => false) = true → pipeline_crs (α := α) d = .error (.Invalid (UNSUPPORTED_PIPELINE_CRS (α := α))) := by
    intro h
    split at h
    · next t e =>
      split at h
      · next k => rw [e, k]
      · cases h
    · cases h
  split at h <;> first | exact absurd h Bool.false_ne_true | (refine key ?_; rw [← h]; cases pipeline_crs (α := α) d with | ok c => rfl | error e => cases e <;> first | rfl | (rename_i f; by_cases q : f = UNSUPPORTED_PIPELINE_CRS (α := α) <;> simp [q]))

/-- The method of a derived geographic `ob_tran` gives a derived CRS, and the other PROJ-based projections a projected one. -/
theorem q3_proj_based (t : Array (String × String)) (c : CrsG) :
    (derived_geographic_ob_tran t = .ok (some c) → ∃ d, c = .Derived d) ∧ (proj_based_projected t = .ok c → ∃ p, c = .Projected p) := by
  constructor
  · intro h
    revert h
    suffices Q3Ens (derived_geographic_ob_tran (α := α) t) fun r => ∀ c, r = some c → ∃ d, c = .Derived d from fun h => this _ h _ rfl
    unfold derived_geographic_ob_tran
    with_reducible refine q3e_any fun s => ?_
    dsimp only
    with_reducible refine q3e_ite (fun _ => q3e_pure (by simp)) (fun _ => ?_)
    split
    · with_reducible refine q3e_map fun d _ => ?_
      rintro _ ⟨⟩
      exact ⟨d, rfl⟩
    · with_reducible exact q3e_pure (by simp)
  · intro h
    revert h
    suffices Q3Ens (proj_based_projected (α := α) t) fun c => ∃ p, c = .Projected p from fun h => this _ h
    unfold proj_based_projected
    with_reducible refine q3e_any fun s => ?_
    dsimp only
    split <;> with_reducible exact q3e_pure ⟨_, rfl⟩

/-- Only the methods of a rotated pole in geographic coordinates give this step, and only when their PROJ text is known. -/
theorem q3_ob_tran_step (p : model.ProjectedCRS α) (s b : model.GeographicCRS α) (t : String) (h : ob_tran_geographic_step p s b = some t) :
    geographic_ob_tran (α := α) p.deriving_conversion.method'.name' = true ∧ p.conversion.identified.extension_proj4.isSome = true := by
  unfold ob_tran_geographic_step at h
  dsimp only at h
  split at h
  · cases h
  · next k =>
    refine ⟨not_not.1 k, ?_⟩
    cases e : p.conversion.identified.extension_proj4 with
    | none => rw [e] at h; cases h
    | some x => rfl

/-! ### Steps -/

/-- Nothing is written between two geographic CRSs exactly when neither has its axes to swap nor its angles to convert. -/
theorem q3_geographic_steps (s t : model.GeographicCRS α) :
    geographic_steps s t = #[] ↔ geographic_axis_order s = none ∧ angular_text s = none ∧ angular_text t = none ∧ geographic_axis_order t = none := by
  unfold geographic_steps angular_to_radians radians_to_angular
  simp only [Id.run]
  cases geographic_axis_order s <;> cases angular_text s <;> cases angular_text t <;> cases geographic_axis_order t <;> simp [pure]

/-- Longitude then latitude, eastings then northings: no swap. -/
theorem q3_no_swap (g : model.GeographicCRS α) (p : model.ProjectedCRS α) :
    ((Rs.idx g.coordinate_system'.axes' 0).direction' = "east" → (Rs.idx g.coordinate_system'.axes' 1).direction' = "north" →
      geographic_axis_order g = none) ∧
    ((Rs.idx p.coordinate_system'.axes' 0).direction' = "east" → (Rs.idx p.coordinate_system'.axes' 1).direction' = "north" →
      projected_axis_order p = none) := by
  constructor
  · intro h k
    unfold geographic_axis_order axis_order_text
    dsimp only
    rw [h, k]
    split <;> rfl
  · intro h k
    unfold projected_axis_order axes_order
    dsimp only
    rw [h, k]
    split <;> rfl

/-- A geocentric CRS is reached only from a geographic one that has the same ellipsoid and the same prime meridian. -/
theorem q3_geocentric_steps (s : CrsG) (t : model.GeocentricCRS α) (l : Array String) (h : geocentric_steps s t = .ok l) :
    ∃ g a b, geographic_of s = some g ∧ g.datum' = some a ∧ t.datum' = some b ∧ same_ellipsoid_and_meridian a b = true := by
  revert h
  suffices Q3Ens (geocentric_steps s t) fun _ => ∃ g a b, geographic_of s = some g ∧ g.datum' = some a ∧ t.datum' = some b ∧
    same_ellipsoid_and_meridian a b = true from fun h => this _ h
  unfold geocentric_steps
  split
  · next g hg =>
    dsimp only
    with_reducible refine q3e_ite (fun _ => q3e_throw_bind) (fun k => q3e_true fun _ => ?_)
    refine ⟨g, ?_⟩
    cases e : g.datum' with
    | none => rw [e] at k; simp at k
    | some a =>
      cases f : t.datum' with
      | none => rw [e, f] at k; simp at k
      | some b => rw [e, f] at k; exact ⟨a, b, hg, rfl, rfl, not_not.1 k⟩
  · with_reducible exact q3e_throw

/-- A spherical CRS has steps only when it has an axis in degrees or in grads. -/
theorem q3_spherical_steps (s : model.SphericalGeodeticCRS α) (l : Array String) (h : inverted_spherical_steps s = .ok l) :
    ∃ x, Rs.getO (model.SphericalCS.axes' s.coordinate_system) 0 = some x ∧
      (Gen.projections.conversions.angular_proj_unit (α := α) x.unit'.conversion_to_si = some "deg" ∨
        Gen.projections.conversions.angular_proj_unit (α := α) x.unit'.conversion_to_si = some "grad") := by
  unfold inverted_spherical_steps at h
  dsimp only at h
  split at h
  · next x hx =>
    refine ⟨x, hx, ?_⟩
    split at h
    · next k => exact .inl k
    · next k => exact .inr k
    · cases h
  · cases h

/-- A derived CRS that is not geographic has no such steps. -/
theorem q3_derived_steps (s : CrsG) (d : niche.DerivedCRS α) (l : Array String) (h : derived_geographic_steps s d = .ok (some l)) :
    d.kind = .Geographic ∧ (geographic_of s).isSome = true := by
  unfold derived_geographic_steps at h
  split at h
  · cases h
  · next k =>
    refine ⟨not_not.1 k, ?_⟩
    split at h
    · next g hg => rw [hg]; rfl
    · cases h

/-- Steps for a topocentric CRS are written for the methods 9836 and 9837 alone, and the second needs a geographic source. -/
theorem q3_topocentric_steps (s : CrsG) (p : model.ProjectedCRS α) (l : Array String) (h : topocentric_steps s p = .ok (some l)) :
    p.deriving_conversion.method'.epsg_number = 9836 ∨
      (p.deriving_conversion.method'.epsg_number = 9837 ∧ (geographic_of s).isSome = true) := by
  revert h
  suffices Q3Ens (topocentric_steps s p) fun r => r ≠ none → (p.deriving_conversion.method'.epsg_number = 9836 ∨
      (p.deriving_conversion.method'.epsg_number = 9837 ∧ (geographic_of s).isSome = true)) from fun h => this _ h (by simp)
  unfold topocentric_steps
  dsimp only
  split
  · next k => exact fun _ _ _ => .inl k
  · next k =>
    split
    · next g hg => exact fun _ _ _ => .inr ⟨k, by rw [hg]; rfl⟩
    · exact q3e_throw
  · exact q3e_pure (by simp)

/-- An ensemble named as a datum has the token of that datum, a geodetic one. -/
theorem q3_ensemble_token (e : model.DatumEnsemble α) (t : String) (h : ensemble_as_datum_token e = some t) :
    ∃ f, e.as_datum = some (.Geodetic f) ∧ datum_code_token f = some t := by
  unfold ensemble_as_datum_token at h
  cases k : e.as_datum with
  | none => rw [k] at h; cases h
  | some d => rw [k] at h; cases d <;> first | exact ⟨_, rfl, h⟩ | cases h

/-- Without a key read as projected, a key of a geographic CRS is one of every PROJ string, the CRS of a geoid grid that is there, or `approx` with a
transverse Mercator: `wktext` never is. -/
theorem q3_recognized (p k : String) (t : Array (String × String)) (h : recognized (α := α) p .Geographic k t = true) :
    k ≠ "wktext" ∧ ((Gen.engine.GLOBAL_KEYS (α := α)).contains k = true ∨ (k = "geoid_crs" ∧ (param_token (α := α) t "geoidgrids").isSome = true) ∨
      (k = "approx" ∧ (p = "tmerc" ∨ p = "utm"))) := by
  unfold recognized at h
  simp only [Id.run, pure] at h
  have glob : (if (Gen.engine.GLOBAL_KEYS (α := α)).contains k = true then true else false) = true → (Gen.engine.GLOBAL_KEYS (α := α)).contains k = true := by
    intro h; by_contra q; rw [ite_cond_eq_false _ _ (eq_false q)] at h; cases h
  split at h
  · cases h
  · exact ⟨by decide, .inr (.inl ⟨rfl, h⟩)⟩
  · refine ⟨by decide, ?_⟩
    split at h
    · exact .inr (.inr ⟨rfl, .inl rfl⟩)
    · exact .inr (.inr ⟨rfl, .inr rfl⟩)
    · rw [ite_cond_eq_false _ _ (eq_false Bool.false_ne_true)] at h
      exact .inl (glob h)
  · next h1 _ _ => exact ⟨fun e => h1 e, .inl (glob h)⟩

end ProjModel.Q3ProjString
