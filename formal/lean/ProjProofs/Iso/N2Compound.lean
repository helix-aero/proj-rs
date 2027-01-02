import ProjProofs.Iso.N2BoundOps

/-! # `iso19111::compound`: where the operations with a height come from -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.compound

open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.factory ProjModel.Gen.iso19111.bound_ops

variable {α : Type} [Num α]

private def Post {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ b, x = .ok b → P b

private theorem post_bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {f : β → Except ε γ}
    (h : ∀ a, x = .ok a → Post P (f a)) : Post P (x >>= f) := fun b e => by
  obtain ⟨a, ha, e⟩ := bind_eq_ok e
  exact h a ha b e

private theorem post_pure {ε β : Type} {P : β → Prop} {a : β} (h : P a) : Post P (pure a : Except ε β) := fun b e => by
  cases e; exact h

private theorem post_ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β}
    (hx : c → Post P x) (hy : ¬c → Post P y) : Post P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

private theorem post_loop {ε β ι : Type} {G : β → Prop} {l : Array ι} {init : Array β} {f : ι → Array β → Except ε (ForInStep (Array β))}
    (h0 : ∀ x ∈ init, G x) (h : ∀ a ∈ l, ∀ s : Array β, (∀ x ∈ s, G x) → Post (fun b => ∀ x ∈ b.value, G x) (f a s)) :
    Post (fun r => ∀ x ∈ r, G x) (forIn l init f) := fun r e => by
  rw [← Array.forIn_toList] at e
  replace h : ∀ a ∈ l.toList, ∀ s : Array β, (∀ x ∈ s, G x) → Post (fun b => ∀ x ∈ b.value, G x) (f a s) :=
    fun a ha => h a (Array.mem_toList_iff.mp ha)
  generalize l.toList = l at h e
  induction l generalizing init with
  | nil => cases e; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at e
    obtain ⟨b, hb, e⟩ := bind_eq_ok e
    have k := h a List.mem_cons_self init h0 b hb
    cases b with
    | done s => cases e; exact k
    | yield s => exact ih k (fun a ha => h a (List.mem_cons_of_mem _ ha)) e

private theorem mem_add {β : Type} {G : β → Prop} {s : Array β} {o : Option β} (h : ∀ x ∈ s, G x) (k : ∀ x, o = some x → G x) :
    ∀ x ∈ s ++ o.toArray, G x := fun x hx => by
  rcases Array.mem_append.mp hx with hx | hx
  · exact h x hx
  · cases o with
    | none => exact absurd hx (Array.not_mem_empty x)
    | some y => simp at hx; exact hx ▸ k y rfl

private theorem post_cand {r : Unit → Gen.crs.ignf_definition.Cycle α} {f : CoordinateOperationFactory} {x : CoordinateOperationContext α}
    {s t : Crs α} {G : CoordinateOperation α → Prop} (h : ∀ o, Cand r f x s t o → G o) :
    Post (fun l => ∀ o ∈ l, G o) ((r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s t x) :=
  fun l e o ho => h o ⟨l, e, ho⟩

private theorem nothing {β : Type} {G : β → Prop} : ∀ x ∈ (#[] : Array β), G x := fun x m => absurd m (Array.not_mem_empty x)

private theorem mem_push {β : Type} {G : β → Prop} {s : Array β} {o : β} (h : ∀ x ∈ s, G x) (k : G o) : ∀ y ∈ s.push o, G y := by
  intro y hy
  rcases Array.mem_push.mp hy with hy | e
  · exact h _ hy
  · rw [e]; exact k

/-- **From a vertical CRS to a geographic one**, every candidate is found by the search between the two, or is the conversion of a derived
vertical CRS on its own datum, or the ballpark that is added last when nothing better is known. -/
theorem n2_vertical_to_geog (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (v : Crs α) (vc : VerticalCRS α)
    (g : Crs α) (h : GeographicCRS α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (e : vertical_to_geog_candidates.once r f v vc g h x = .ok l) :
    ∀ o ∈ l, Cand r f x v g o ∨ same_datum_derived_vertical v g h = some o ∨
      ∃ g', geographic_of g = some g' ∧ vertical_ballpark v vc (geographic_datum_name h) (geographic_datum_name g') g' g = some o := by
  revert l
  change Post _ _
  unfold vertical_to_geog_candidates.once
  extract_lets -underBinder hd dflt J
  have j : ∀ u (l : Array (CoordinateOperation α)), (∀ o ∈ l, Cand r f x v g o ∨ same_datum_derived_vertical v g h = some o) →
      Post (fun l => ∀ o ∈ l, Cand r f x v g o ∨ same_datum_derived_vertical v g h = some o ∨
        ∃ g', geographic_of g = some g' ∧ vertical_ballpark v vc (geographic_datum_name h) (geographic_datum_name g') g' g = some o) (J u l) := by
    intro u l hl
    have hl' : ∀ o ∈ l, Cand r f x v g o ∨ same_datum_derived_vertical v g h = some o ∨
        ∃ g', geographic_of g = some g' ∧ vertical_ballpark v vc (geographic_datum_name h) (geographic_datum_name g') g' g = some o :=
      fun o ho => (hl o ho).imp id Or.inl
    dsimp -zeta only [J]
    extract_lets -underBinder ops
    refine post_ite (fun _ => ?_) (fun _ => post_pure hl')
    split
    · rename_i g' e
      exact post_pure (mem_add hl' fun o k => Or.inr (Or.inr ⟨g', e, k⟩))
    · exact post_pure hl'
  clear_value J
  split
  · rename_i o e
    exact j () _ fun q hq => Or.inr (by rw [e]; simp at hq; rw [hq])
  · exact post_bind fun l hl => j () _ fun o ho => Or.inl ⟨l, hl, ho⟩

/-- From a derived horizontal CRS with a height: every operation goes through the compound of the base and the same vertical CRS, the
first one always being the best found from the source to that compound. -/
theorem n2_derived_horizontal (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s t b v : Crs α)
    (ep : Epochs α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : derived_horizontal_to_geog.once r f s t b v ep x = .ok l) :
    ∀ o ∈ l, ∃ m firsts lasts a c, CompoundCRS.create (b.name ++ " + " ++ v.name) #[b, v] = .ok m ∧
      (r ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs f s { source := ep.source, target := ep.source }
        (.Compound m) x = .ok firsts ∧ firsts[0]? = some a ∧
      (r ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs f (.Compound m) ep t x = .ok lasts ∧ c ∈ lasts ∧
      Joined r x #[a, c] o := by
  revert l
  change Post _ _
  unfold derived_horizontal_to_geog.once
  refine post_bind fun m hm => ?_
  extract_lets -underBinder i at'
  refine post_bind fun firsts hf => ?_
  extract_lets -underBinder firsts'
  cases q : Rs.getO firsts' 0 with
  | none => exact post_pure nothing
  | some a =>
    refine post_bind fun lasts hl => post_pure fun o ho => ?_
    obtain ⟨c, hc, e⟩ := Array.mem_filterMap.mp ho
    exact ⟨m, firsts, lasts, a, c, hm, hf, q, hl, hc, e⟩

/-- A height that is not in metres: every operation is one of a geoid model of the CRS, turned so that it starts at a vertical CRS and ends at a geographic one. It is given as it is when its start is the CRS itself; otherwise the change
of unit from the CRS to that start goes first. -/
theorem n2_geoid_non_metre (r : Unit → Gen.crs.ignf_definition.Cycle α) (v : VerticalCRS α) (g : GeographicCRS α)
    (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α)) (h : geoid_vertical_non_metre.once r v g x = .ok l) :
    ∀ o ∈ l, ∃ m ∈ v.geoid_models, ∃ ops q, (r ()).part0.iso19111_compound_model_operations (vertical_metre_crs v) g m x = .ok ops ∧
      q ∈ ops ∧ ∃ q', (q' = q ∨ q' = q.inverse) ∧ ∃ w, q'.source_crs = some (.Vertical w) ∧
        ((o = q' ∧ (Crs.Vertical w).is_equivalent_to (.Vertical v) = true) ∨
          ∃ c, vertical_to_vertical (.Vertical v) (.Vertical w) x.db = some c ∧
            o = (r ()).part0.iso19111_compound_concatenate_vertical_steps #[c, q'] (.Vertical v) g) := by
  revert l
  change Post _ _
  unfold geoid_vertical_non_metre.once
  extract_lets -underBinder vc vm ops0
  refine post_bind fun res hres => post_pure ?_
  refine post_loop nothing ?_ res hres
  intro m hm s hs
  refine post_bind fun ops ho => ?_
  refine post_bind fun res hres => post_pure ?_
  refine post_loop hs ?_ res hres
  intro q hq s hs
  extract_lets -underBinder s' tv
  have htv : ∀ q', tv = some q' → q' = q ∨ q' = q.inverse := by
    intro q' e
    simp only [tv] at e
    split at e
    · cases e; exact Or.inl rfl
    · cases e; exact Or.inr rfl
    · cases e
  clear_value tv
  split
  · rename_i q'
    split
    · rename_i w hw
      refine post_ite (fun eq => post_pure ?_) (fun _ => ?_)
      · exact mem_push hs ⟨m, hm, ops, q, ho, hq, q', htv _ rfl, w, hw, Or.inl ⟨rfl, eq⟩⟩
      · split
        · rename_i c hc
          refine post_pure ?_
          exact mem_push hs ⟨m, hm, ops, q, ho, hq, q', htv _ rfl, w, hw, Or.inr ⟨c, hc, rfl⟩⟩
        · exact post_pure hs
    · exact post_pure hs
  · exact post_pure hs

/-- **The operation made for a grid** goes from the vertical CRS to the geographic CRS of the model, or to the one given, with that grid
as its only parameter. Its accuracy is the one of the model, or else the one of an operation the registry has on that grid. -/
theorem n2_proj_geoid (r : Unit → Gen.crs.ignf_definition.Cycle ℝ) (v : VerticalCRS ℝ) (g : GeographicCRS ℝ) (m : GeoidModel ℝ)
    (grid : String) (x : CoordinateOperationContext ℝ) (o : Option (CoordinateOperation ℝ))
    (h : proj_geoid_operation.once r v g m grid x = .ok o) :
    ∃ ops t, (r ()).part1.iso19111_factory_grid_name_operations x grid = .ok ops ∧ o = some (.Transformation t) ∧
      t.source = some (.Vertical v) ∧
      (∃ i, t.target = some (.Geographic i) ∧
        (m.interpolation_crs = some (.Geographic i) ∨ (i = g ∧ ∀ j, m.interpolation_crs ≠ some (.Geographic j)))) ∧
      (∃ p, t.parameters = #[p] ∧ p.value = ParameterValue.filename (α := ℝ) grid ∧ p.code = "8666") ∧
      (∀ a, m.accuracy = some a → t.accuracy = some a) ∧
      (m.accuracy = none → ∀ a, t.accuracy = some a → 0 ≤ a ∧ ∃ op ∈ ops, op.accuracy = some a) := by
  revert o
  change Post _ _
  unfold proj_geoid_operation.once
  refine post_bind fun ops ho => ?_
  extract_lets -underBinder on vd same cands best acc J
  have sub : ∀ o ∈ cands, o ∈ ops := by
    intro o h
    simp only [cands] at h
    split at h
    · exact h
    · exact (Array.mem_filter.mp h).1
  have j : ∀ u b (a : ℝ), (m.accuracy = none → 0 ≤ a → ∃ op ∈ ops, op.accuracy = some a) → Post (fun o => ∃ ops t,
      (r ()).part1.iso19111_factory_grid_name_operations x grid = .ok ops ∧ o = some (.Transformation t) ∧
      t.source = some (.Vertical v) ∧
      (∃ i, t.target = some (.Geographic i) ∧
        (m.interpolation_crs = some (.Geographic i) ∨ (i = g ∧ ∀ j, m.interpolation_crs ≠ some (.Geographic j)))) ∧
      (∃ p, t.parameters = #[p] ∧ p.value = ParameterValue.filename (α := ℝ) grid ∧ p.code = "8666") ∧
      (∀ a, m.accuracy = some a → t.accuracy = some a) ∧
      (m.accuracy = none → ∀ a, t.accuracy = some a → 0 ≤ a ∧ ∃ op ∈ ops, op.accuracy = some a)) (J u b a) := by
    intro u b a ha
    refine post_pure ⟨ops, _, ho, rfl, rfl, ⟨_, rfl, ?_⟩, ⟨_, rfl, rfl, rfl⟩, fun a' e => ?_, fun e a' e' => ?_⟩
    · split
      · exact Or.inl (by assumption)
      · rename_i no
        exact Or.inr ⟨rfl, fun j e => no j e⟩
    · show m.accuracy.or _ = _
      rw [e]; rfl
    · replace e' : m.accuracy.or (if decide (a ≥ (0.0 : ℝ)) = true then some a else none) = some a' := e'
      rw [e, Option.none_or] at e'
      split at e'
      · rename_i pos
        cases e'
        have pos : 0 ≤ a := by simpa [zero_lit] using pos
        exact ⟨pos, ha e pos⟩
      · cases e'
  clear_value J
  have neg : (acc : ℝ) < 0 := by simp only [acc]; norm_num
  refine post_ite (fun _ => ?_) (fun some' => j () _ _ fun e _ => absurd (by rw [e]; rfl) some')
  refine post_bind fun st hst => j () _ _ fun _ pos => ?_
  have inv : st.2 < 0 ∨ ∃ op ∈ ops, op.accuracy = some st.2 := by
    refine array_inv_e _ _ st _ (fun _ s => s.2 < 0 ∨ ∃ op ∈ ops, op.accuracy = some s.2) _ (Or.inl neg) (fun _ h => h) ?_ hst
    intro i hi s y hs hy
    have hi' : i < cands.size := by simpa using hi
    simp only [Array.getElem_mapIdx] at hy
    split at hy
    · cases hy
      dsimp only
      cases q : cands[i].accuracy with
      | none => exact Or.inl (by simp only [Option.getD]; norm_num)
      | some a => exact Or.inr ⟨cands[i], sub _ (Array.getElem_mem hi'), q⟩
    · cases hy; exact hs
  rcases inv with h | h
  · exact absurd pos (not_le.mpr h)
  · exact h

end ProjModel.Gen.iso19111.compound
