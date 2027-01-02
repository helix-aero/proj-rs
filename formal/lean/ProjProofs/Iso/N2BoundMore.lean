import ProjProofs.Iso.N2BoundOps

/-! # `iso19111::bound_ops`: which rule answers for a pair with a bound CRS, and the operations to a compound CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.bound_ops

open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.factory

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

private theorem map_some {ε β : Type} {x : Except ε β} {o : Option β} (h : Except.map some x = .ok o) : ∃ y, x = .ok y ∧ o = some y := by
  cases x with
  | error _ => cases h
  | ok y => cases h; exact ⟨y, rfl, rfl⟩

private theorem components_of_create (n : String) (l : Array (Crs α)) (k : CompoundCRS α) (h : CompoundCRS.create n l = .ok k) :
    k.components = l := by
  revert k
  change Post _ _
  unfold CompoundCRS.create
  refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
  refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
  refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
  exact post_pure rfl

/-- What a list answered by `bound_candidates` is made of. -/
def Rule (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (x : CoordinateOperationContext α) (s t : Crs α)
    (l : Array (CoordinateOperation α)) : Prop :=
  (∃ b b', s = .Bound b ∧ t = .Bound b' ∧ (r ()).part0.iso19111_bound_ops_bound_to_bound f s b t b' x = .ok l) ∨
  (∃ b c, s = .Bound b ∧ t = .Compound c ∧ (r ()).part0.iso19111_bound_ops_bound_to_compound f s b t c x = .ok l) ∨
  (∃ b, s = .Bound b ∧ (geographic_of t).isSome = true ∧ (r ()).part0.iso19111_bound_ops_bound_to_geog f s b t x = .ok l) ∨
  (∃ b g, s = .Bound b ∧ t = .Geodetic g ∧ (r ()).part0.iso19111_bound_ops_bound_to_geod f s g t x = .ok l) ∨
  (∃ b v, s = .Bound b ∧ t = .Vertical v ∧ (r ()).part0.iso19111_bound_ops_bound_to_vertical f b t x = .ok l) ∨
  (∃ b l', t = .Bound b ∧ (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f t s x = .ok l' ∧
    l = l'.map CoordinateOperation.inverse)

/-- **One rule answers for a pair with a bound CRS**: the rule of the kind of the target when the source is bound; when only the target
is, the inverse of every operation found the other way round. Without a bound CRS there is no answer here. -/
theorem n2_bound_candidates (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s t : Crs α)
    (x : CoordinateOperationContext α) (o : Option (Array (CoordinateOperation α))) (h : bound_candidates.once r f s t x = .ok o) :
    ∀ l, o = some l → Rule r f x s t l := by
  revert o
  change Post _ _
  unfold bound_candidates.once
  extract_lets p
  have inv : ∀ b, t = .Bound b → Post (fun o => ∀ l, o = some l → Rule r f x s t l)
      ((r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f t s x >>= fun l =>
        pure (some (l.map CoordinateOperation.inverse))) := fun b hb =>
    post_bind fun l' h => post_pure fun l e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, l', hb, h, (Option.some.inj e).symm⟩))))
  have none' : Post (ε := FactoryError) (fun o => ∀ l, o = some l → Rule r f x s t l) (pure none) := post_pure fun _ e => by cases e
  have ans : ∀ {q : Except FactoryError (Array (CoordinateOperation α))}, (∀ l, q = .ok l → Rule r f x s t l) →
      Post (fun o => ∀ l, o = some l → Rule r f x s t l) (Except.map some q) := by
    intro q k o h l e
    obtain ⟨y, h, e'⟩ := map_some h
    rw [e'] at e; cases e
    exact k _ h
  dsimp only [p]
  split
  · rename_i b b' e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ans fun l h => Or.inl ⟨b, b', rfl, rfl, h⟩
  · rename_i b c e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ans fun l h => Or.inr (Or.inl ⟨b, c, rfl, rfl, h⟩)
  · rename_i b t' _ _ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine post_ite (fun g => ans fun l h => Or.inr (Or.inr (Or.inl ⟨b, rfl, g, h⟩))) (fun _ => ?_)
    split
    · rename_i b' g e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      exact ans fun l h => Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, rfl, rfl, h⟩)))
    · rename_i b' v e
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      cases e1
      exact ans fun l h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, v, rfl, rfl, h⟩))))
    · rename_i e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      exact post_ite (fun _ => inv _ rfl) (fun _ => none')
    · exact none'
  · rename_i n _ _
    split
    · rename_i b g e
      exact absurd e (fun e => by simp_all)
    · rename_i b v e
      exact absurd e (fun e => by simp_all)
    · rename_i e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      exact post_ite (fun _ => inv _ rfl) (fun _ => none')
    · exact none'

/-- Where an operation from a bound CRS to a compound one may come from. -/
inductive ToCompound (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (x : CoordinateOperationContext α)
    (s : Crs α) (b : BoundCRS α) (t : Crs α) (c : CompoundCRS α) : CoordinateOperation α → Prop
  | base {o} : Cand r f x b.source t o → ToCompound r f x s b t c o
  | bases {o c'} : c'.components = #[Rs.idx c.components 0, Rs.idx c.components 1] → Cand r f x b.source (.Compound c') o →
      ToCompound r f x s b t c (set_endpoints o s t)
  | two {o m a d} : Cand r f x s m a → Cand r f x m t d → Joined r x #[a, d] o → ToCompound r f x s b t c o
  | three {o m m1 m2 a e d} : Cand r f x s m a → Cand r f x m1 m2 e → a.target_crs = some m1 → d.source_crs = some m2 →
      Cand r f x m t d → Joined r x #[a, e, d] o → ToCompound r f x s b t c o

/-- **Every operation from a bound CRS to a compound one has a known origin**: found from the base to the target, or to the compound of
its two first components; or two operations that meet at a CRS between, with one more to join them when they do not end and start at
the same CRS. -/
theorem n2_bound_to_compound (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s : Crs α) (b : BoundCRS α)
    (t : Crs α) (c : CompoundCRS α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : bound_to_compound.once r f s b t c x = .ok l) : ∀ o ∈ l, ToCompound r f x s b t c o := by
  revert l
  change Post _ _
  unfold bound_to_compound.once
  extract_lets -underBinder components res t1 part J1
  have push : ∀ {l : Array (CoordinateOperation α)} {o}, (∀ o ∈ l, ToCompound r f x s b t c o) → ToCompound r f x s b t c o →
      ∀ q ∈ l.push o, ToCompound r f x s b t c q := fun h k q ho => by
    rcases Array.mem_push.mp ho with ho | e
    · exact h _ ho
    · rw [e]; exact k
  have none' : ∀ o ∈ res, ToCompound r f x s b t c o := fun _ m => absurd m (Array.not_mem_empty _)
  have j1 : ∀ u l, (∀ o ∈ l, ToCompound r f x s b t c o) → Post (fun l => ∀ o ∈ l, ToCompound r f x s b t c o) (J1 u l) := by
    intro u l hl
    dsimp -zeta only [J1]
    extract_lets -underBinder J2
    have j2 : ∀ u l, Post (fun l => ∀ o ∈ l, ToCompound r f x s b t c o) (J2 u l) := fun u l => post_cand fun _ h => .base h
    clear_value J2
    split
    · rename_i first _
      extract_lets -underBinder J3
      have j3 : ∀ u l, (∀ o ∈ l, ToCompound r f x s b t c o) → Post (fun l => ∀ o ∈ l, ToCompound r f x s b t c o) (J3 u l) := by
        intro u l hl
        dsimp -zeta only [J3]
        extract_lets -underBinder sg hg cg
        clear_value sg hg cg
        split
        · extract_lets -underBinder sg' cg'
          refine post_ite (fun _ => ?_) (fun _ => j2 () _)
          refine post_bind fun ops1 h1 => ?_
          refine post_bind fun ops2 h2 => ?_
          refine post_bind fun res hres => ?_
          refine post_ite (fun _ => post_pure ?_) (fun _ => j2 () _)
          refine post_loop hl ?_ res hres
          intro a ha s' hs
          refine post_bind fun res hres => post_pure ?_
          refine post_loop hs ?_ res hres
          intro d hd s' hs
          dsimp only
          split
          · rename_i o e
            exact post_pure (push hs (.two ⟨_, h1, ha⟩ ⟨_, h2, hd⟩ e))
          · exact post_pure hs
        · exact j2 () _
      clear_value J3
      split
      · split
        · refine post_ite (fun _ => ?_) (fun _ => j3 () _ hl)
          refine post_bind fun g hg => ?_
          extract_lets -underBinder m
          refine post_bind fun ops1 h1 => ?_
          refine post_bind fun ops2 h2 => ?_
          refine post_bind fun res hres => post_pure ?_
          refine post_loop hl ?_ res hres
          intro a ha s' hs
          refine post_bind fun res hres => post_pure ?_
          refine post_loop hs ?_ res hres
          intro d hd s' hs
          have ca : Cand r f x s m a := ⟨_, h1, ha⟩
          have cd : Cand r f x m t d := ⟨_, h2, hd⟩
          extract_lets -underBinder dflt ends J4
          have j4 : ∀ u (o : Option (Array (CoordinateOperation α))), (∀ l, o = some l → l = #[a, d] ∨
              ∃ m1 m2 e, Cand r f x m1 m2 e ∧ a.target_crs = some m1 ∧ d.source_crs = some m2 ∧ l = #[a, e, d]) →
              Post (fun q => ∀ o ∈ q.value, ToCompound r f x s b t c o) (J4 u o) := by
            intro u o ho
            dsimp -zeta only [J4]
            extract_lets -underBinder steps
            split
            · rename_i k e
              obtain ⟨l, q, e⟩ := Option.bind_eq_some_iff.mp e
              refine post_pure (push hs ?_)
              rcases ho l q with rfl | ⟨m1, m2, e', h3, h4, h5, rfl⟩
              · exact .two ca cd e
              · exact .three ca h3 h4 h5 cd e
            · exact post_pure hs
          have two : ∀ l, some #[a, d] = some l → l = #[a, d] ∨
              ∃ m1 m2 e, Cand r f x m1 m2 e ∧ a.target_crs = some m1 ∧ d.source_crs = some m2 ∧ l = #[a, e, d] :=
            fun l e => Or.inl (Option.some.inj e).symm
          have hends : ends = (a.target_crs, d.source_crs) := rfl
          clear_value J4 ends
          split
          · rename_i m1 m2
            obtain ⟨e1, e2⟩ := Prod.mk.inj hends
            refine post_ite (fun _ => post_bind fun l3 h3 => ?_) (fun _ => j4 () _ two)
            refine j4 () _ fun l e => ?_
            obtain ⟨e', q, rfl⟩ := Option.map_eq_some_iff.mp e
            exact Or.inr ⟨m1, m2, e', ⟨_, h3, Array.mem_of_getElem? q⟩, e1.symm, e2.symm, rfl⟩
          · exact j4 () _ two
        · exact j3 () _ hl
      · exact j3 () _ hl
    · exact j2 () _
  clear_value J1
  refine post_ite (fun _ => ?_) (fun _ => j1 () _ none')
  dsimp -zeta only
  extract_lets -underBinder hub1
  split
  · extract_lets -underBinder cg
    refine post_ite (fun _ => ?_) (fun _ => j1 () _ none')
    extract_lets -underBinder sn
    refine post_bind fun k hk => ?_
    extract_lets -underBinder dn
    refine post_bind fun ops h1 => ?_
    refine post_bind fun res hres => post_pure ?_
    refine post_loop none' ?_ res hres
    intro a ha s' hs
    refine post_pure (push hs (.bases (c' := k) ?_ ⟨_, h1, ha⟩))
    exact components_of_create _ _ _ hk
  · exact j1 () _ none'

/-- The rule NAD27 to NAD83 holds only for a base on the Clarke 1866 ellipsoid, a hub on the datum of WGS 84 and a target on the one of
NAD83. -/
theorem n2_is_clarke_66 (g hub t : Crs α) (h : is_clarke_66_nad27_to_nad83 g hub t = true) :
    (∃ d, equiv.geodetic_frame g = some d ∧ equiv.ellipsoid_equivalent_loose d.ellipsoid Ellipsoid.clarke_1866 = true) ∧
      equiv.datum_equivalent_to_frame hub GeodeticReferenceFrame.epsg_6326 = true ∧
      equiv.datum_equivalent_to_frame t GeodeticReferenceFrame.epsg_6269 = true := by
  unfold is_clarke_66_nad27_to_nad83 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  cases q : equiv.geodetic_frame g with
  | none => rw [q] at h1; cases h1
  | some d => rw [q] at h1; exact ⟨d, rfl, h1⟩

end ProjModel.Gen.iso19111.bound_ops
