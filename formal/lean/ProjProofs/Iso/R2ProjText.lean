import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projfam.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.proj_iso.s17
import Mathlib.Tactic

/-! # PROJ strings: the method of a PROJ-based CRS, the keys that are read, the axes -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2ProjText

open ProjModel Gen.iso19111 Gen.iso19111.projstring

variable {α : Type} [Num α]

private theorem r2_loop {ι σ : Type} (l : List ι) (f : ι → σ → Id (ForInStep σ)) (I : List ι → σ → Prop) (d : List ι) (s : σ) (h0 : I d s)
    (step : ∀ i d s, I d s → ∃ t, f i s = ForInStep.yield t ∧ I (d ++ [i]) t) : I (d ++ l) (Id.run (forIn l s f)) := by
  induction l generalizing s d with
  | nil => simpa using h0
  | cons i l ih =>
    obtain ⟨t, e, ht⟩ := step i d s h0
    have := ih (d ++ [i]) t ht
    have e' : Id.run (forIn (i :: l) s f) = Id.run (forIn l t f) := by
      rw [List.forIn_cons]
      show (match f i s with | ForInStep.done b => pure b | ForInStep.yield b => forIn l b f) = forIn l t f
      rw [e]
    rw [e']
    simpa using this

private theorem r2_run {ι σ δ : Type} {l : List ι} {f : ι → σ → Id (ForInStep σ)} {s : σ} {g : σ → Id δ} (P : δ → Prop)
    (I : List ι → σ → Prop) (h0 : I [] s) (step : ∀ i d s, I d s → ∃ t, f i s = ForInStep.yield t ∧ I (d ++ [i]) t)
    (last : ∀ s, I l s → P (Id.run (g s))) : P (Id.run (forIn l s f >>= g)) :=
  last _ (by have h := r2_loop l f I [] s h0 step; rw [List.nil_append] at h; exact h)

private theorem r2_three {β : Type} {c d : Prop} [Decidable c] [Decidable d] (x y z : β) :
    (if c then x else if d then y else z) = x ∨ (if c then x else if d then y else z) = y ∨ (if c then x else if d then y else z) = z := by
  split_ifs <;> simp

/-- What `tokens` read as a PROJ-based method: its name begins with `PROJ ` and the name of the projection; its parameters are keys of
the string, in its order, each with the number written there, as a length, a scale or an angle; the keys to skip give none. -/
def R2Based (pre : String) (skip : Array String) (tokens : List (String × String)) (r : String × Array (model.Parameter α)) : Prop :=
  pre.toList <+: r.1.toList ∧ (r.2.toList.map fun p => p.name').Sublist (tokens.map Prod.fst) ∧
  ∀ p ∈ r.2, ∃ v x, (p.name', v) ∈ tokens ∧ skip.contains p.name' = false ∧ v ≠ "" ∧ (Rs.parseF v : Except Unit α) = .ok x ∧
    (p.value' = model.ParameterValue.length x ∨ p.value' = model.ParameterValue.scale x ∨ p.value' = model.ParameterValue.angle x)

/-- The method and the parameters of a PROJ-based CRS come from its string: no key invented, none moved, no number changed. -/
theorem r2_proj_based_method (tokens : Array (String × String)) :
    R2Based ("PROJ " ++ token (α := α) tokens "proj") (PROJ_BASED_SKIP (α := α)) tokens.toList (proj_based_method (α := α) tokens) := by
  unfold proj_based_method
  dsimp only
  generalize PROJ_BASED_SKIP (α := α) = skip
  generalize KNOWN_PROJ_FLAGS (α := α) = flags
  generalize "PROJ " ++ token (α := α) tokens "proj" = pre
  rw [← Array.forIn_toList]
  refine r2_run (R2Based pre skip tokens.toList) (R2Based pre skip) ⟨List.prefix_rfl, by simp, by simp⟩ ?_ fun s h => h
  rintro ⟨key, value⟩ d ⟨n, ps⟩ ⟨h1, h2, h3⟩
  have stay : ∀ n' : String, pre.toList <+: n'.toList → R2Based (α := α) pre skip (d ++ [(key, value)]) (n', ps) := fun n' h =>
    ⟨h, h2.trans (by simp), fun p hp => by
      obtain ⟨v, x, a, b⟩ := h3 p hp
      exact ⟨v, x, List.mem_append_left _ a, b⟩⟩
  have grow : ∀ t : List Char, pre.toList <+: n.toList ++ t := fun t => h1.trans (List.prefix_append _ _)
  dsimp only
  split
  · exact ⟨_, rfl, stay _ h1⟩
  · rename_i hk
    split
    · exact ⟨_, rfl, stay _ h1⟩
    · split
      · exact ⟨_, rfl, stay _ (by simpa using grow _)⟩
      · rename_i hv
        split
        · exact ⟨_, rfl, stay _ (by simpa using grow _)⟩
        · split
          · rename_i x hx
            refine ⟨_, rfl, h1, ?_, ?_⟩
            · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
              exact h2.append (List.Sublist.refl _)
            · intro p hp
              rcases Array.mem_push.1 hp with hp | rfl
              · obtain ⟨v, x, a, b⟩ := h3 p hp
                exact ⟨v, x, List.mem_append_left _ a, b⟩
              · refine ⟨value, x, List.mem_append_right _ (List.mem_singleton.2 rfl), (by show skip.contains key = false; simpa using hk), fun e => hv (by rw [e]; rfl), hx, ?_⟩
                exact r2_three _ _ _
          · exact ⟨_, rfl, stay _ h1⟩

/-- Every key a method of this PROJ name takes is among the keys read, whatever the flags of the string. -/
theorem r2_method_keys (proj : String) (tokens : Array (String × String)) (m : parammap.MethodMap) (hm : m ∈ named_methods (α := α) proj)
    (q : parammap.ParamMap) (hq : q ∈ m.params) (k : String) (hk : q.proj_name = some k) : k ∈ method_keys (α := α) proj tokens := by
  unfold method_keys
  generalize named_methods (α := α) proj = methods at hm ⊢
  dsimp only
  rw [← Array.forIn_toList]
  refine r2_run (fun r => k ∈ r) (fun _ s => s.1 = none ∧ k ∈ s.2) ⟨rfl, ?_⟩ ?_ ?_
  · exact Array.mem_flatMap.2 ⟨m, hm, Array.mem_filterMap.2 ⟨q, hq, hk⟩⟩
  · rintro aux d ⟨o, keys⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    generalize Rs.splitOnce aux (Rs.pChar '=') = so
    cases so with
    | none =>
      dsimp only
      split
      · exact ⟨_, rfl, rfl, Array.mem_push_of_mem _ h2⟩
      · exact ⟨_, rfl, rfl, h2⟩
    | some kv =>
      obtain ⟨a, b⟩ := kv
      dsimp only
      split
      · exact ⟨_, rfl, rfl, Array.mem_push_of_mem _ h2⟩
      · exact ⟨_, rfl, rfl, h2⟩
  · rintro ⟨o, keys⟩ ⟨h1, h2⟩
    dsimp only at h1
    subst h1
    exact h2

/-- An axis order is two numbers of a signed byte. -/
theorem r2_axis_order (c : model.ProjectedCRS α) (o : Array Int) (h : c.axis_order = some o) :
    ∃ a b, o = #[a, b] ∧ (-128 ≤ a ∧ a ≤ 127) ∧ -128 ≤ b ∧ b ≤ 127 := by
  have byte : ∀ (s : String) (a : Int), (Rs.parseInt (-(2 ^ 7)) (2 ^ 7 - 1) s).toOption = some a → -128 ≤ a ∧ a ≤ 127 := by
    intro s a h
    unfold Rs.parseInt at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hr
        cases h
        norm_num at hr
        exact hr
      · cases h
    · cases h
  unfold model.ProjectedCRS.axis_order at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, _, ⟨x, y⟩, _, a, ha, b, hb, h⟩ := h
  cases h
  exact ⟨a, b, rfl, byte _ _ ha, byte _ _ hb⟩

/-- At a pole or not, the first axis is the easting and the second the northing, both in the unit given. -/
theorem r2_east_north (pole : Option projfam.Pole) (unit : model.UnitOfMeasure α) :
    (projfam.east_north pole unit).1.name' = "Easting" ∧ (projfam.east_north pole unit).2.name' = "Northing" ∧
    (projfam.east_north pole unit).1.unit' = unit ∧ (projfam.east_north pole unit).2.unit' = unit := by
  cases pole with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some p => cases p <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A reason is given only when the key PROJ refused has a value out of its range: `lat_0` beyond a quarter turn, or a scale that is
not positive. -/
theorem r2_frame_reason (e : Gen.engine.CreateError) (tokens : Array (String × String)) (r : String)
    (h : frame_reason (α := α) e tokens = some r) :
    (e = .IllegalValue "lat_0" ∧ ∃ t, param_token (α := α) tokens "lat_0" = some t ∧
      ¬ Num.abs (Gen.dms.dmstor (α := α) (Rs.bytes t)) ≤ (Rs.fracPi2 : α)) ∨
    (e = .IllegalValue "k_0" ∧ ∃ t, (param_token (α := α) tokens "k_0").or (param_token (α := α) tokens "k") = some t ∧
      ¬ (Rs.parseF (Rs.trim t) : Except Unit α).toOption.getD (0.0 : α) > (0.0 : α)) := by
  unfold frame_reason at h
  dsimp only at h
  have some_of : ∀ {β : Type} (o : Option String) (f : String → β) (c : β → Bool), (Option.map c (Option.map f o)).getD false = true →
      ∃ t, o = some t ∧ c (f t) = true := by
    intro β o f c h
    cases o with
    | none => cases h
    | some t => exact ⟨t, rfl, h⟩
  split at h
  · split at h
    · rename_i hc
      obtain ⟨t, a, b⟩ := some_of _ _ _ hc
      exact .inl ⟨rfl, t, a, by simpa using b⟩
    · split at h
      · rename_i hh; exact absurd hh (by simp)
      · cases h
  · split at h
    · split at h
      · rename_i hc
        obtain ⟨t, a, b⟩ := some_of _ _ _ hc
        exact .inr ⟨rfl, t, a, by simpa using b⟩
      · cases h
    · cases h

end ProjModel.R2ProjText
