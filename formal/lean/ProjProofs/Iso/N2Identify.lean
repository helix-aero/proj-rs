import ProjProofs.LemmasC
import ProjProofs.Iso.M8Identify
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.identify.s16
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.factory.s19

/-! # `iso19111::identify`: every CRS proposed is one of the registry, with the confidence its comparison gives -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.identify

open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.factory

variable {α : Type} [Num α]

private def Step {σ : Type} (P : σ → Prop) (x : Id (ForInStep σ)) : Prop := P (@ForInStep.value σ x)

private theorem id_inv {ι σ : Type} {P : σ → Prop} {l : Array ι} {init : σ} {f : ι → σ → Id (ForInStep σ)}
    (h0 : P init) (h : ∀ a ∈ l, ∀ s, P s → Step P (f a s)) : P (show σ from forIn (m := Id) l init f) := by
  rw [← Array.forIn_toList]
  replace h : ∀ a ∈ l.toList, ∀ s, P s → Step P (f a s) := fun a ha => h a (Array.mem_toList_iff.mp ha)
  generalize l.toList = l at h
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    have k := h a List.mem_cons_self init h0
    match e : f a init with
    | .done s' => rw [e] at k; change P s' at k; exact k
    | .yield s' => rw [e] at k; change P s' at k; exact ih k (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Each element satisfies `G`. -/
private def Every {β : Type} (G : β → Prop) (l : Array β) : Prop := ∀ p ∈ l, G p

/-- A list given back in the middle of a loop, if any, satisfies `G`. -/
private def Early {β : Type} (G : β → Prop) (o : Option (Array β)) : Prop := ∀ l, o = some l → ∀ p ∈ l, G p

private theorem mem_push {β : Type} {G : β → Prop} {s : Array β} {o : β} (h : Every G s) (k : G o) : Every G (s.push o) := by
  intro y hy
  rcases Array.mem_push.mp hy with hy | e
  · exact h _ hy
  · rw [e]; exact k

private theorem nothing {β : Type} {G : β → Prop} : Every G #[] := fun x m => absurd m (Array.not_mem_empty x)

private theorem mem_sortBy {β : Type} {c : β → β → Ordering} {l : Array β} {x : β} (h : x ∈ Rs.sortBy c l) : x ∈ l := by
  unfold Rs.sortBy at h
  exact Array.mem_toList_iff.mp ((List.mergeSort_perm l.toList _).mem_iff.mp (List.mem_toArray.mp h))

private theorem early_none {β : Type} {G : β → Prop} : Early G none := fun _ e => by cases e

private theorem early_some {β : Type} {G : β → Prop} {l : Array β} (h : Every G l) : Early G (some l) := fun _ e => by cases e; exact h

/-- What a vertical CRS proposed says: the registry has it, under an identifier of the CRS looked for or under its name; 25 means that
it is not the same CRS, 90 or 100 that it is. -/
def Proposed (c : VerticalCRS α) (f : AuthorityFactory α) (p : Crs α × ℤ) : Prop :=
  ∃ v, p.1 = .Vertical v ∧
    ((p.2 = 25 ∧ c.is_equivalent_to_with v .Equivalent = false) ∨ ((p.2 = 90 ∨ p.2 = 100) ∧ c.is_equivalent_to_with v .Equivalent = true)) ∧
    ((∃ i ∈ c.identified.identifiers, AuthorityFactory.create_vertical_crs (AuthorityFactory.create (α := α) f.database_context i.code_space) i.code = .ok v) ∨
      ∃ mode l, AuthorityFactory.create_vertical_crs_by_name f c.name mode = .ok l ∧ v ∈ l)

/-- **`VerticalCRS::identify`**: every CRS proposed is one of the registry, with 90 or 100 exactly when it is the same CRS. -/
theorem n2_vertical_identify (c : VerticalCRS α) (o : Option (AuthorityFactory α)) :
    ∀ p ∈ c.identify_with o, ∃ f, o = some f ∧ Proposed c f p := by
  unfold VerticalCRS.identify_with
  cases o with
  | none => exact nothing
  | some f =>
    refine fun p h => ⟨f, rfl, ?_⟩
    revert p
    change Every (Proposed c f) _
    dsimp -zeta only [Id.run, pure, bind]
    extract_lets -underBinder db st name st'
    have done' : ∀ (v : VerticalCRS α) (k : ℤ), Proposed c f (.Vertical v, k) →
        Early (Proposed c f) (some #[((Crs.Vertical v, k) : Crs α × ℤ)]) := fun v k h => early_some fun p hp => by
      have : p = (.Vertical v, k) := by simpa using hp
      rw [this]; exact h
    split
    · have inv : Early (Proposed c f) st.1 := by
        refine id_inv (P := fun st : Option (Array (Crs α × ℤ)) × Unit => Early (Proposed c f) st.1)
          early_none ?_
        intro i hi s hs
        split
        · exact early_none
        · extract_lets -underBinder looked
          have hv : AuthorityFactory.create_vertical_crs (AuthorityFactory.create (α := α) f.database_context i.code_space) i.code = looked := rfl
          clear_value looked
          split
          · rename_i v
            extract_lets -underBinder k
            refine done' v k ⟨v, rfl, ?_, Or.inl ⟨i, hi, hv⟩⟩
            simp only [k]
            split
            · rename_i e; exact Or.inr ⟨Or.inr rfl, e⟩
            · rename_i e; exact Or.inl ⟨rfl, Bool.eq_false_iff.mpr e⟩
          · exact early_none
      clear_value st
      split
      · rename_i l e; exact inv l e
      · exact nothing
    · split
      · exact nothing
      · have inv : Early (Proposed c f) st'.1 := by
          refine id_inv (P := fun st : Option (Array (Crs α × ℤ)) × Unit => Early (Proposed c f) st.1)
            early_none ?_
          intro mode _ s hs
          split
          · rename_i objects ho
            extract_lets -underBinder hits0 back hits
            have inv : Early (Proposed c f) back ∧ Every (fun p => Proposed c f (.Vertical p.1, p.2)) hits := by
              refine id_inv (P := fun st : Option (Array (Crs α × ℤ)) × Array (VerticalCRS α × ℤ) =>
                Early (Proposed c f) st.1 ∧ Every (fun p => Proposed c f (.Vertical p.1, p.2)) st.2)
                (l := objects) (init := (none, hits0)) ⟨early_none, nothing⟩ ?_
              rintro v hv ⟨b, hits⟩ ⟨_, hs⟩
              have src : (∃ i ∈ c.identified.identifiers, AuthorityFactory.create_vertical_crs (AuthorityFactory.create (α := α) f.database_context i.code_space) i.code = .ok v) ∨
                ∃ mode l, AuthorityFactory.create_vertical_crs_by_name f c.name mode = .ok l ∧ v ∈ l := Or.inr ⟨mode, objects, ho, hv⟩
              dsimp -zeta only
              split
              · rename_i e
                split
                · exact ⟨done' v 100 ⟨v, rfl, Or.inr ⟨Or.inr rfl, e⟩, src⟩, hs⟩
                · exact ⟨early_none, mem_push hs ⟨v, rfl, Or.inr ⟨Or.inl rfl, e⟩, src⟩⟩
              · rename_i e
                exact ⟨early_none, mem_push hs ⟨v, rfl, Or.inl ⟨rfl, Bool.eq_false_iff.mpr e⟩, src⟩⟩
            obtain ⟨i1, i2⟩ := inv
            clear_value back hits
            split
            · exact i1
            · split
              · refine early_some fun p hp => ?_
                obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hp
                exact i2 q (mem_sortBy hq)
              · exact early_none
          · exact early_some nothing
        clear_value st'
        split
        · rename_i l e; exact inv l e
        · exact nothing

/-- **`identify_by_code`**: the CRS given is the one the registry has under an identifier of the CRS, with 100 when the two are the same and
25 when they are not. -/
theorem n2_identify_by_code (c : GeodeticCRS α) (f : AuthorityFactory α) (db : DatabaseContext α) (o : equiv.IdentifyAxisOrder)
    (p : Crs α × ℤ) (h : identify_by_code c f db o = some p) :
    ∃ i ∈ c.identifiers, ∃ d, (f.authority'.isEmpty = true ∨ i.code_space = f.authority') ∧
      AuthorityFactory.create_geodetic_crs (AuthorityFactory.create (α := α) db i.code_space) i.code = .ok d ∧
      p = (to_crs d, if db_equivalent c d o db = true then 100 else 25) := by
  let P : Option (Option (Crs α × ℤ)) × Unit → Prop := fun s => ∀ q, s.1 = some (some q) →
    ∃ i ∈ c.identifiers, ∃ d, (f.authority'.isEmpty = true ∨ i.code_space = f.authority') ∧
      AuthorityFactory.create_geodetic_crs (AuthorityFactory.create (α := α) db i.code_space) i.code = .ok d ∧
      q = (to_crs d, if db_equivalent c d o db = true then 100 else 25)
  revert h
  unfold identify_by_code
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets -underBinder st
  have inv : P st := by
    refine id_inv (P := P) (l := c.identifiers) (init := (none, ())) (fun _ e => by cases e) ?_
    intro i hi s hs
    split
    · exact fun _ e => by cases e
    · rename_i a
      extract_lets -underBinder looked
      have hd : AuthorityFactory.create_geodetic_crs (AuthorityFactory.create (α := α) db i.code_space) i.code = looked := rfl
      clear_value looked
      split
      · rename_i d
        intro q e
        cases e
        exact ⟨i, hi, d, not_not.mp a, hd, rfl⟩
      · exact fun _ e => by cases e
  clear_value st
  intro h
  refine inv p ?_
  split at h
  · rename_i x e; rw [e, h]
  · cases h

/-- **`hardcoded_match`**: without the registry only EPSG:4326, 4267 and 4269 are proposed, always with 100, when the CRS has their very
name and is the same CRS. -/
theorem n2_hardcoded_match (c : GeodeticCRS α) (o : equiv.IdentifyAxisOrder) (db : DatabaseContext α) (p : Crs α × ℤ)
    (h : hardcoded_match c o db = some p) :
    ∃ g : GeographicCRS α, (g = GeographicCRS.epsg_4326 ∨ g = GeographicCRS.epsg_4267 ∨ g = GeographicCRS.epsg_4269) ∧
      c.name = (GeodeticCRS.Geographic g).name ∧ db_equivalent c (.Geographic g) o db = true ∧ p = (.Geographic g, 100) := by
  let P : Option (Option (Crs α × ℤ)) × Unit → Prop := fun s => ∀ q, s.1 = some (some q) →
    ∃ g : GeographicCRS α, (g = GeographicCRS.epsg_4326 ∨ g = GeographicCRS.epsg_4267 ∨ g = GeographicCRS.epsg_4269) ∧
      c.name = (GeodeticCRS.Geographic g).name ∧ db_equivalent c (.Geographic g) o db = true ∧ q = (.Geographic g, 100)
  revert h
  unfold hardcoded_match
  dsimp -zeta only [Id.run, pure, bind]
  extract_lets -underBinder cs st
  have inv : P st := by
    refine id_inv (P := P) (l := cs) (init := (none, ())) (fun _ e => by cases e) ?_
    intro d hd s hs
    have hd : ∃ g : GeographicCRS α, (g = GeographicCRS.epsg_4326 ∨ g = GeographicCRS.epsg_4267 ∨ g = GeographicCRS.epsg_4269) ∧
        d = .Geographic g := by
      simp only [cs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with h | h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact ⟨_, Or.inr (Or.inr rfl), h⟩
    obtain ⟨g, hg, rfl⟩ := hd
    extract_lets -underBinder same eqv
    split
    · rename_i a
      intro q e
      cases e
      exact ⟨g, hg, of_decide_eq_true a.2, a.1.2, rfl⟩
    · exact fun _ e => by cases e
  clear_value st
  intro h
  refine inv p ?_
  split at h
  · rename_i x e; rw [e, h]
  · cases h

/-- Where a projected CRS proposed comes from. -/
def Known (r : Unit → AuthorityFactory.create_compound_crs_from_existing.Cycle α) (c : ProjectedCRS α) (f : AuthorityFactory α)
    (p : ProjectedCRS α) : Prop :=
  (∃ i ∈ c.identified.identifiers, AuthorityFactory.create_projected_crs (AuthorityFactory.create (α := α) f.database_context i.code_space) i.code = .ok p) ∨
  (∃ mode l n, AuthorityFactory.create_projected_crs_by_name_matched f c.name mode = .ok l ∧ (p, n) ∈ l) ∨
  p ∈ (r ()).iso19111_factory_AuthorityFactory_create_projected_crs_from_existing f c

private theorem added {G : ProjectedCRS α × ℤ → Prop} (c q : ProjectedCRS α) (db : DatabaseContext α) (l : Array (ProjectedCRS α × ℤ))
    (fl : CandidateFlags) (h : Every G l) (k : ∀ n, G (q, n)) : Every G (add_projected_candidate c db l q fl).2 := by
  unfold add_projected_candidate
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact mem_push h (k _)
    | exact mem_push nothing (k _)

/-- **`ProjectedCRS::identify`**: every CRS proposed is one of the registry, found by an identifier of the CRS, by its name or by its
parameters. -/
theorem n2_identify_projected (r : Unit → AuthorityFactory.create_compound_crs_from_existing.Cycle α) (c : ProjectedCRS α)
    (o : Option (AuthorityFactory α)) : ∀ p ∈ identify_projected_general.once r c o, ∃ f, o = some f ∧ Known r c f p.1 := by
  unfold identify_projected_general.once
  cases o with
  | none => exact nothing
  | some f =>
    refine fun p h => ⟨f, rfl, ?_⟩
    revert p
    change Every (fun p : ProjectedCRS α × ℤ => Known r c f p.1) _
    let G : ProjectedCRS α × ℤ → Prop := fun p => Known r c f p.1
    dsimp -zeta only [Id.run, pure, bind]
    extract_lets -underBinder db this unimportant
    split
    · extract_lets -underBinder sm fe res0 last back1 res1 back2 st2 fe2 res2
      have sorted : ∀ {l : Array (ProjectedCRS α × ℤ)}, (Every G l) → Every G (sort_projected_hits this l) :=
        fun h p hp => h p (Array.mem_toList_iff.mp ((M8Identify.m8_sort_projected_hits this _).1.mem_iff.mp (Array.mem_toList_iff.mpr hp)))
      have last_ok : ∀ u a b l, (Every G l) → Every G (last u a b l) := by
        intro u a b l hl
        dsimp -zeta only [last]
        extract_lets -underBinder l1 l2 cut k0 k1 l3 l4 l5
        have h1 : Every G l2 := sorted hl
        have cut_ok : ∀ u l, (Every G l) → Every G (cut u l) := by
          intro u l hl
          dsimp -zeta only [cut]
          split
          · exact fun p hp => hl p (Array.mem_filter.mp hp).1
          · exact hl
        clear_value cut
        split
        · have h3 : Every G l3 := by
            refine id_inv (P := Every G) h1 ?_
            intro q hq s hs
            have new : Every G (add_projected_candidate c db s q ⟨unimportant, b⟩).2 := added _ _ _ _ _ hs fun n => Or.inr (Or.inr hq)
            extract_lets -underBinder s' J
            have j : ∀ u, Step (Every G) (J u) := fun u => new
            clear_value J
            split
            · extract_lets -underBinder key
              split
              · exact hs
              · exact j ()
            · exact j ()
          exact cut_ok _ _ (sorted h3)
        · exact cut_ok _ _ h1
      clear_value last
      let P : Option (Array (ProjectedCRS α × ℤ)) × Bool × Array (ProjectedCRS α × ℤ) → Prop := fun st => Early G st.1 ∧ Every G st.2.2
      have h1 : Early G back1 ∧ Every G res1 := by
        refine id_inv (P := fun st : Option (Array (ProjectedCRS α × ℤ)) × Array (ProjectedCRS α × ℤ) => Early G st.1 ∧ Every G st.2)
          (l := c.identifiers) (init := (none, res0)) ⟨early_none, nothing⟩ ?_
        rintro i hi ⟨b, l⟩ ⟨_, hl⟩
        dsimp -zeta only
        split
        · exact ⟨early_none, hl⟩
        · extract_lets -underBinder res looked
          have hq : AuthorityFactory.create_projected_crs (AuthorityFactory.create (α := α) f.database_context i.code_space) i.code = looked := rfl
          clear_value looked
          split
          · rename_i q
            extract_lets -underBinder same l'
            have hl' : Every G l' := mem_push hl (Or.inl ⟨i, hi, hq⟩)
            clear_value l'
            split
            · exact ⟨early_some hl', hl'⟩
            · exact ⟨early_none, hl'⟩
          · exact ⟨early_none, hl⟩
      have h2 : Early G back2 ∧ Every G st2.2 := by
        refine id_inv (P := P) (l := #[false, true]) (init := (none, fe, res0)) ⟨early_none, nothing⟩ ?_
        rintro a ha ⟨b, n, l⟩ ⟨_, hl⟩
        dsimp -zeta only
        extract_lets -underBinder mode
        split
        · rename_i objects ho
          extract_lets -underBinder back st n' l'
          have h : Early G back ∧ Every G st.2 := by
            refine id_inv (P := P) (l := objects) (init := (none, n, l)) ⟨early_none, hl⟩ ?_
            rintro ⟨q, qn⟩ hq ⟨b, n, l⟩ ⟨_, hl⟩
            dsimp -zeta only
            extract_lets -underBinder s0 n0 l0 eq n' fsm t6 J
            have j : ∀ u l t, Every G l → Step P (J u l t) := by
              intro u l t hl
              dsimp -zeta only [J]
              split
              · exact ⟨early_some hl, hl⟩
              · exact ⟨early_none, hl⟩
            clear_value J
            split
            · exact j _ _ _ (added _ _ _ _ _ hl fun k => Or.inr (Or.inl ⟨_, _, _, ho, hq⟩))
            · exact j _ _ _ hl
          obtain ⟨h1, h2⟩ := h
          have h2 : Every G l' := h2
          clear_value back st n' l'
          split
          · exact ⟨h1, h2⟩
          · split
            · exact ⟨early_none, h2⟩
            · exact ⟨early_none, h2⟩
        · exact ⟨early_none, hl⟩
      obtain ⟨h11, h12⟩ := h1
      obtain ⟨h21, h22⟩ := h2
      have h22 : Every G res2 := h22
      clear_value back1 res1 back2 res2 fe2
      split
      · split
        · exact h11 _ rfl
        · exact last_ok _ _ _ _ h12
      · split
        · split
          · exact h21 _ rfl
          · exact last_ok _ _ _ _ h22
        · exact last_ok _ _ _ _ nothing
    · exact nothing

/-- **`ProjectedCRS::identify_with`**: every CRS proposed is one of the answer for a UTM zone, or a projected one of the registry, found by an
identifier of the CRS, by its name or by its parameters. -/
theorem n2_projected_identify_with (c : ProjectedCRS α) (o : Option (AuthorityFactory α)) : ∀ p ∈ ProjectedCRS.identify_with c o,
      (∃ base l, identify_utm_zone c base o = some l ∧ p ∈ l) ∨
      ∃ n f d, o = some f ∧ p.1 = .Projected d ∧ Known (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) c f d := by
  intro p hp
  unfold ProjectedCRS.identify_with ProjectedCRS.identify_with.once at hp
  dsimp only [Id.run, pure, bind] at hp
  split at hp
  · rename_i l hl
    exact Or.inl ⟨_, l, hl, hp⟩
  · obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hp
    obtain ⟨n, hn⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨Rs.loopFuel - 1, (Nat.succ_pred_eq_of_pos (by unfold Rs.loopFuel; norm_num)).symm⟩
    rw [hn] at hq
    obtain ⟨f, hf, k⟩ := n2_identify_projected (AuthorityFactory.create_compound_crs_from_existing.deep (α := α) n) c o q hq
    exact Or.inr ⟨n, f, q.1, hf, rfl, k⟩

end ProjModel.Gen.iso19111.identify
