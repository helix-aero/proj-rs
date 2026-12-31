import ProjModel.Gen.iso19111.projstring.s06
import Mathlib.Tactic

/-! # The PROJ text of a projected CRS, the Krovak pipeline and the topocentric CRS -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Q3Export

open ProjModel Gen.iso19111 Gen.iso19111.projstring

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

/-- A list of parameters without `step` is no Krovak pipeline, whatever its projection. -/
theorem q3_krovak_needs_a_step (t : Array (String × String)) (h : ∀ x ∈ t, x.1 ≠ "step") (r : Option (model.Crs α))
    (e : krovak_from_pipeline t = .ok r) : r = none := by
  revert e
  suffices Q3Ens (krovak_from_pipeline (α := α) t) fun r => r = none from fun e => this _ e
  unfold krovak_from_pipeline
  dsimp only
  with_reducible refine q3e_bind (P := fun s => s = (#[], none)) ?_ ?_
  · rw [← Array.forIn_toList]
    with_reducible refine q3e_mem _ _ (fun s => s = (#[], none)) _ rfl fun i hi s hs => ?_
    subst hs
    dsimp only
    rw [ite_eq_right (h i (Array.mem_toList_iff.1 hi))]
    with_reducible exact q3e_yield (I := fun s => s = (#[], none)) rfl
  · rintro _ rfl
    exact fun r e => by cases e; rfl

/-- A topocentric CRS is projected, over a geocentric CRS that keeps the name and the datum of the base, with three axes in the unit given. -/
theorem q3_topocentric_crs (n : String) (b : model.GeographicCRS α) (c : model.Conversion α) (u : model.UnitOfMeasure α) (p : model.ProjectedCRS α)
    (h : topocentric_crs n b c u = .ok p) :
    ∃ g cs, p = .create n (.Geocentric g) c cs ∧ g.identified = b.identified ∧ g.datum = b.datum ∧
      model.CartesianCS.create_allowing_mixed_units #[.new "topocentric East" "U" "east" u, .new "topocentric North" "V" "north" u,
        .new "topocentric Up" "W" "up" u] = .ok cs := by
  revert h
  suffices Q3Ens (topocentric_crs n b c u) fun p => ∃ g cs, p = .create n (.Geocentric g) c cs ∧ g.identified = b.identified ∧ g.datum = b.datum ∧
      model.CartesianCS.create_allowing_mixed_units #[.new "topocentric East" "U" "east" u, .new "topocentric North" "V" "north" u,
        .new "topocentric Up" "W" "up" u] = .ok cs from fun h => this _ h
  unfold topocentric_crs
  with_reducible refine q3e_bind q3e_self fun cs hcs => ?_
  with_reducible exact q3e_pure ⟨_, cs, rfl, rfl, rfl, hcs⟩

/-- The projection text is the one that needs the ellipsoid (Belgian Lambert, polar stereographic variant C) when there is one; else the approximate transverse Mercator when it was asked for;
else the text of the conversion. -/
theorem q3_conversion_text (p : model.ProjectedCRS α) :
    (∀ e t, p.base_crs.ellipsoid = some e → p.deriving_conversion.on_ellipsoid e = some t → p.conversion_proj_string = .ok t) ∧
    ((∀ e, p.base_crs.ellipsoid = some e → p.deriving_conversion.on_ellipsoid e = none) → p.conversion.with_positive_scale = none →
      p.conversion_proj_string =
        if p.conversion.identified.proj_method_override = some "tmerc approx" ∨ p.conversion.identified.proj_method_override = some "utm approx"
        then p.conversion.export_to_proj_string_approx_tmerc else p.conversion.export_to_proj_string) := by
  constructor
  · intro e t h k
    unfold model.ProjectedCRS.conversion_proj_string
    rw [h]
    dsimp only
    rw [k]
    rfl
  · intro h s
    unfold model.ProjectedCRS.conversion_proj_string
    have key : (match p.conversion.identified.proj_method_override with
        | some "tmerc approx" | some "utm approx" => p.conversion.export_to_proj_string_approx_tmerc
        | _ => p.conversion.export_to_proj_string) =
        if p.conversion.identified.proj_method_override = some "tmerc approx" ∨ p.conversion.identified.proj_method_override = some "utm approx"
        then p.conversion.export_to_proj_string_approx_tmerc else p.conversion.export_to_proj_string := by
      generalize p.conversion.identified.proj_method_override = o
      split
      · simp
      · simp
      · next h1 h2 => rw [ite_eq_right]; rintro (k | k); exacts [h1 k, h2 k]
    rw [← key]
    cases e : p.base_crs.ellipsoid with
    | none => dsimp only; rw [s]; rfl
    | some x => dsimp only; rw [h x e, s]; rfl

/-- A transverse Mercator of negative scale, on axes east then north, is written with the scale made positive and its two axes turned round: `+axis=wsu` in
front of `+lat_0`. -/
theorem q3_negative_scale (p : model.ProjectedCRS α) (positive : model.Conversion α) (text : String)
    (h : ∀ e, p.base_crs.ellipsoid = some e → p.deriving_conversion.on_ellipsoid e = none) (s : p.conversion.with_positive_scale = some positive)
    (o : p.conversion.identified.proj_method_override = none) (two : 2 ≤ p.coordinate_system'.axes'.size)
    (east : (Rs.idx p.coordinate_system'.axes' 0).direction' = "east") (north : (Rs.idx p.coordinate_system'.axes' 1).direction' = "north")
    (t : positive.export_to_proj_string = .ok text) :
    p.conversion_proj_string = .ok (Rs.join (Rs.splitn text (1 + 1) (Rs.pStr " +lat_0=")) " +axis=wsu +lat_0=") := by
  unfold model.ProjectedCRS.conversion_proj_string
  cases e : p.base_crs.ellipsoid with
  | none => dsimp only; rw [s, o]; dsimp only; rw [ite_eq_left (ite_eq_left ⟨two, east, north⟩), t]; rfl
  | some x => dsimp only; rw [h x e, s, o]; dsimp only; rw [ite_eq_left (ite_eq_left ⟨two, east, north⟩), t]; rfl

/-- The operation between two CRSs is refused when its steps are, for the same reason. -/
theorem q3_operation_text (s t : model.Crs α) (e : model.FactoryError) (h : projection_steps s t = .error e) :
    operation_proj_string s t = .error e := by
  unfold operation_proj_string
  rw [h]
  rfl

end ProjModel.Q3Export
