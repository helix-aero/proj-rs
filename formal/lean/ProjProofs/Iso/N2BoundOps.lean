import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `iso19111::bound_ops`: where every operation found from or to a bound CRS comes from -/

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

/-- The search from `s` to `t` finds `o`. -/
def Cand (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (x : CoordinateOperationContext α)
    (s t : Crs α) (o : CoordinateOperation α) : Prop :=
  ∃ l, (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s t x = .ok l ∧ o ∈ l

theorem post_search {r : Unit → Gen.crs.ignf_definition.Cycle α} {f : CoordinateOperationFactory} {x : CoordinateOperationContext α}
    {s t : Crs α} {G : CoordinateOperation α → Prop} (h : ∀ o, Cand r f x s t o → G o) :
    Post (fun l => ∀ o ∈ l, G o) ((r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s t x) :=
  fun l e o ho => h o ⟨l, e, ho⟩

/-- `o` is the steps one after the other, with the metadata of the whole. -/
def Joined (r : Unit → Gen.crs.ignf_definition.Cycle α) (x : CoordinateOperationContext α) (steps : Array (CoordinateOperation α))
    (o : CoordinateOperation α) : Prop :=
  (r ()).part0.iso19111_compound_compute_metadata steps x = some o

/-- **Between two bound CRS**, every operation goes through the hub of the source, when both hubs are the same CRS, or is found between
the two bases, both transformations left aside. -/
theorem n2_bound_to_bound (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s : Crs α) (sb : BoundCRS α)
    (t : Crs α) (tb : BoundCRS α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : bound_to_bound.once r f s sb t tb x = .ok l) :
    ∀ o ∈ l, (∃ g g', geographic_of sb.target = some g ∧ geographic_of tb.target = some g' ∧ g.is_equivalent_to_with g' .Equivalent = true ∧
        ∃ a b, Cand r f x s sb.target a ∧ Cand r f x sb.target t b ∧ Joined r x #[a, b] o) ∨ Cand r f x sb.source tb.source o := by
  revert l
  change Post _ _
  unfold bound_to_bound.once
  extract_lets h1 h2 last found
  split
  · rename_i g g' e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine post_ite (fun eq => ?_) (fun _ => post_search fun o h => Or.inr h)
    refine post_bind fun firsts hf => ?_
    refine post_bind fun lasts hl => ?_
    refine post_bind fun res hres => ?_
    refine post_ite (fun _ => post_pure ?_) (fun _ => post_search fun o h => Or.inr h)
    refine post_loop (fun _ m => absurd m (Array.not_mem_empty _)) ?_ res hres
    intro a ha s hs
    refine post_bind fun res hres => post_pure ?_
    refine post_loop hs ?_ res hres
    intro b hb s hs
    exact post_pure (mem_add hs fun o e => Or.inl ⟨g, g', e1, e2, eq, a, b, ⟨_, hf, ha⟩, ⟨_, hl, hb⟩, e⟩)
  · exact post_search fun o h => Or.inr h

theorem geographic_create (n : String) (d e) (c : EllipsoidalCS α) (g : GeographicCRS α) (h : GeographicCRS.create n d e c = .ok g) :
    g.datum = d ∧ g.ensemble = e ∧ g.coordinate_system = c ∧ g.identified.name = n := by
  revert g
  change Post _ _
  unfold GeographicCRS.create
  cases d <;> cases e
  · exact post_bind fun _ e => by cases e
  · exact post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => post_pure ⟨rfl, rfl, rfl, rfl⟩)
  · exact post_pure ⟨rfl, rfl, rfl, rfl⟩
  · exact post_bind fun _ e => by cases e

/-- From a bound CRS to a geodetic one, every operation goes through the 3D geographic CRS of the target: a first one from the source,
then always the first one found from there to the target. -/
theorem n2_bound_to_geod (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s : Crs α) (g : GeodeticCRS α)
    (t : Crs α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α)) (h : bound_to_geod.once r f s g t x = .ok l) :
    ∀ o ∈ l, ∃ m a b, m.datum = g.datum ∧ Cand r f x s (.Geographic m) a ∧ Cand r f x (.Geographic m) t b ∧
      Joined r x #[set_endpoints a s (.Geographic m), b] o := by
  revert l
  change Post _ _
  unfold bound_to_geod.once
  refine post_bind fun m hm => ?_
  extract_lets interm
  refine post_bind fun firsts hf => ?_
  extract_lets firsts'
  refine post_bind fun lasts hl => ?_
  extract_lets lasts'
  cases q : Rs.getO lasts' 0 with
  | none => exact post_pure fun _ m => absurd m (Array.not_mem_empty _)
  | some b =>
    refine post_pure fun o ho => ?_
    obtain ⟨a, ha, e⟩ := Array.mem_filterMap.mp ho
    exact ⟨m, a, b, (geographic_create _ _ _ _ _ hm).1, ⟨_, hf, ha⟩, ⟨_, hl, Array.mem_of_getElem? q⟩, e⟩

/-- From a bound CRS to a vertical one: the transformation of the bound CRS itself when its hub is the target, both ends vertical, or
the operations found from its base. -/
theorem n2_bound_to_vertical (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (b : BoundCRS α)
    (t : Crs α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α)) (h : bound_to_vertical.once r f b t x = .ok l) :
    (l = #[with_endpoints b] ∧ (∃ v, b.source = .Vertical v) ∧ (∃ v, b.target = .Vertical v) ∧ b.target.is_equivalent_to_with t .Equivalent = true) ∨
      ∀ o ∈ l, Cand r f x b.source t o := by
  unfold bound_to_vertical.once at h
  extract_lets c at h
  by_cases e : c = true
  · rw [ite_eq_left e] at h
    cases h
    simp only [c, Bool.and_eq_true] at e
    obtain ⟨⟨h1, h2⟩, h3⟩ := e
    refine Or.inl ⟨rfl, ?_, ?_, h3⟩
    · split at h1
      · exact ⟨_, by assumption⟩
      · cases h1
    · split at h2
      · exact ⟨_, by assumption⟩
      · cases h2
  · rw [ite_eq_right e] at h
    exact Or.inr fun o ho => ⟨l, h, ho⟩

/-- `intermediate_operation`: an operation comes only when the base is not already the source of the transformation, and it is the first
one found from the base to that source. -/
theorem n2_intermediate_operation (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (g : Crs α)
    (t o : CoordinateOperation α) (x : CoordinateOperationContext α) (h : intermediate_operation.once r f g t x = .ok (some o)) :
    ∃ s, operation_source t = some s ∧ crs_equivalent g s = false ∧ Cand r f x g s o := by
  unfold intermediate_operation.once at h
  cases q : operation_source t with
  | none => rw [q] at h; cases h
  | some s =>
    rw [q] at h
    dsimp only at h
    by_cases e : crs_equivalent g s = true
    · rw [ite_eq_left e] at h; cases h
    · rw [ite_eq_right e] at h
      obtain ⟨l, hl, h⟩ := bind_eq_ok h
      have h : Rs.getO l 0 = some o := by injection h
      exact ⟨s, rfl, Bool.eq_false_iff.mpr e, l, hl, Array.mem_of_getElem? h⟩

/-- `concatenate` is `compute_metadata`: nothing is added to the steps. -/
theorem n2_concatenate (r : Unit → Gen.crs.ignf_definition.Cycle α) (l : Array (CoordinateOperation α)) (x : CoordinateOperationContext α)
    (o : CoordinateOperation α) : concatenate.once r l x = some o ↔ Joined r x l o := Iff.rfl

/-- With the horizontal part left aside, every operation is one of those given, or one of them followed by a single conversion of the
height, from the hub to the hub with the height axis of the target. -/
theorem n2_skip_horizontal (r : Unit → Gen.crs.ignf_definition.Cycle α) (firsts : Array (CoordinateOperation α)) (hub : Crs α)
    (g t : GeographicCRS α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : skip_horizontal_transformation.once r firsts hub g t x = .ok l) :
    l = firsts ∨ ∀ o ∈ l, ∃ a ∈ firsts, ∃ c : Conversion α, c.source = some hub ∧ (∃ g', c.target = some (.Geographic g')) ∧
      (r ()).part0.iso19111_bound_ops_concatenate #[a, .Conversion c] x = some o := by
  revert l
  change Post _ _
  unfold skip_horizontal_transformation.once
  refine post_ite (fun _ => post_pure (Or.inl rfl)) (fun _ => ?_)
  dsimp -zeta only
  split
  · refine post_ite (fun _ => post_pure (Or.inl rfl)) (fun _ => ?_)
    extract_lets cs cd up down rev fac hub3
    refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
    refine post_bind fun c hc => post_pure (Or.inr fun o ho => ?_)
    obtain ⟨a, ha, e⟩ := Array.mem_filterMap.mp ho
    exact ⟨a, ha, _, rfl, ⟨_, rfl⟩, e⟩
  · exact post_pure (Or.inl rfl)

/-- From a CRS bound on a spherical one: a conversion from the source to a bound geographic CRS of the same datum and the same hub, then
an operation found from there to the target. Any other base gives nothing. -/
theorem n2_bound_of_spherical (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s : Crs α) (b : BoundCRS α)
    (t : Crs α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : bound_of_spherical_planetocentric.once r f s b t x = .ok l) :
    ∀ o ∈ l, ∃ (c : SphericalGeodeticCRS α) (g : GeographicCRS α) (b' : BoundCRS α) (k : Conversion α) (a : CoordinateOperation α),
      b.source = .Geodetic (.Spherical c) ∧ g.datum = c.datum ∧ g.ensemble = c.ensemble ∧ b'.source = .Geographic g ∧ b'.target = b.target ∧
        Cand r f x (.Bound b') t a ∧
        Joined r x #[set_endpoints (.Conversion k) s (.Bound b'), set_endpoints a (.Bound b') t] o := by
  revert l
  change Post _ _
  unfold bound_of_spherical_planetocentric.once
  extract_lets -underBinder base
  have hb : base = b.source := rfl
  clear_value base
  split
  · rename_i c
    refine post_bind fun g hg => ?_
    extract_lets -underBinder m hub T0 Tt T1 T2 b'
    refine post_bind fun k hk => ?_
    extract_lets -underBinder a1 a2 a3 none'
    refine post_bind fun l hl => ?_
    refine post_bind fun res hres => post_pure ?_
    refine post_loop (fun _ m => absurd m (Array.not_mem_empty _)) ?_ res hres
    intro a ha s' hs
    have d := geographic_create _ _ _ _ _ hg
    exact post_pure (mem_add hs fun o e => ⟨c, g, BoundCRS.create m hub T2, k, a, hb.symm, d.1, d.2.1, rfl, rfl, ⟨l, hl, ha⟩, e⟩)
  · exact post_pure fun _ m => absurd m (Array.not_mem_empty _)

/-- Where an operation from a bound CRS to a geographic one may come from. -/
inductive FromBound (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (x : CoordinateOperationContext α)
    (s : Crs α) (b : BoundCRS α) (t : Crs α) : CoordinateOperation α → Prop
  | base {o} : Cand r f x b.source t o → FromBound r f x s b t o
  | null {o} : compound.null_offset b.source t = some o → FromBound r f x s b t o
  | own : FromBound r f x s b t (with_endpoints b)
  | steps {o l} : with_endpoints b ∈ l → (∀ a ∈ l, a = with_endpoints b ∨ (∃ s' t', Cand r f x s' t' a) ∨
        ∃ g, (r ()).part0.iso19111_bound_ops_intermediate_operation f g (with_endpoints b) x = .ok (some a)) →
      (r ()).part0.iso19111_bound_ops_concatenate l x = some o → FromBound r f x s b t o
  | clarke : FromBound r f x s b t (clarke_66_transformation (with_endpoints b) b.source t)
  | clarke_steps {o a g} : Cand r f x b.source g a →
      (r ()).part0.iso19111_bound_ops_concatenate #[a, clarke_66_transformation (with_endpoints b) g t] x = some o → FromBound r f x s b t o
  | hub {o a c} : Cand r f x s b.target a → Cand r f x b.target t c →
      (r ()).part0.iso19111_bound_ops_concatenate #[a, c] x = some o → FromBound r f x s b t o
  | height {o l l' g g'} : (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s b.target x = .ok l →
      (r ()).part0.iso19111_bound_ops_skip_horizontal_transformation l b.target g g' x = .ok l' → o ∈ l' → FromBound r f x s b t o

/-- **Every operation from a bound CRS to a geographic one has a known origin**: found from the base; the null offset; the
transformation of the bound CRS, alone, renamed for NAD27 to NAD83, or among steps that all come from a search (`n2_intermediate_operation` for the one before it); or two operations that
meet at the hub. -/
theorem n2_bound_to_geog (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : CoordinateOperationFactory) (s : Crs α) (b : BoundCRS α)
    (t : Crs α) (x : CoordinateOperationContext α) (l : Array (CoordinateOperation α)) (h : bound_to_geog.once r f s b t x = .ok l) :
    ∀ o ∈ l, FromBound r f x s b t o := by
  revert l
  change Post _ _
  unfold bound_to_geog.once
  split
  · rename_i g hg
    extract_lets -underBinder base hub hub_geog t1 base_geog bt T J1
    have here : ∀ {o}, o = T → FromBound r f x s b t o := fun e => e ▸ .own
    have pair : ∀ {firsts lasts : Array (CoordinateOperation α)} (keep : CoordinateOperation α → Prop) [DecidablePred keep],
        (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s hub x = .ok firsts →
        (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f hub t x = .ok lasts →
        Post (ε := FactoryError) (fun l => ∀ o ∈ l, FromBound r f x s b t o) (forIn firsts #[] fun a found => do
          let found ← forIn lasts found fun c found =>
            if keep c then pure (ForInStep.yield (found ++ ((r ()).part0.iso19111_bound_ops_concatenate #[a, c] x).toArray))
            else pure (ForInStep.yield found)
          pure (ForInStep.yield found)) := by
      intro firsts lasts keep _ hf hl
      refine post_loop (fun _ m => absurd m (Array.not_mem_empty _)) ?_
      intro a ha s hs
      refine post_bind fun res hres => post_pure ?_
      refine post_loop hs ?_ res hres
      intro c hc s hs
      exact post_ite (fun _ => post_pure (mem_add hs fun o e => .hub ⟨_, hf, ha⟩ ⟨_, hl, hc⟩ e)) (fun _ => post_pure hs)
    have j1 : ∀ u, Post (fun l => ∀ o ∈ l, FromBound r f x s b t o) (J1 u) := by
      intro u
      dsimp -zeta only [J1]
      extract_lets -underBinder no J2
      have j2 : ∀ u v, Post (fun l => ∀ o ∈ l, FromBound r f x s b t o) (J2 u v) := by
        intro u v
        dsimp -zeta only [J2]
        extract_lets -underBinder J3
        have j3 : ∀ u, Post (fun l => ∀ o ∈ l, FromBound r f x s b t o) (J3 u) := by
          intro u
          dsimp -zeta only [J3]
          extract_lets -underBinder J4
          have j4 : ∀ u, Post (fun l => ∀ o ∈ l, FromBound r f x s b t o) (J4 u) := by
            intro u
            dsimp -zeta only [J4]
            extract_lets -underBinder J5
            have j5 : ∀ u, Post (fun l => ∀ o ∈ l, FromBound r f x s b t o) (J5 u) := fun u => post_search fun _ h => .base h
            clear_value J5
            split
            · refine post_bind fun firsts hf => ?_
              refine post_ite (fun _ => fun l e o ho => .height hf e ho) (fun _ => ?_)
              refine post_bind fun lasts hl => ?_
              refine post_bind fun res hres => ?_
              exact post_ite (fun _ => post_pure (pair _ hf hl _ hres)) (fun _ => j5 ())
            · exact j5 ()
          clear_value J4
          split
          · refine post_bind fun firsts hf => ?_
            refine post_bind fun lasts hl => ?_
            refine post_bind fun res hres => ?_
            exact post_ite (fun _ => post_pure (pair _ hf hl _ hres)) (fun _ => j4 ())
          · exact j4 ()
        clear_value J3
        split
        · refine post_ite (fun _ => ?_) (fun _ => j3 ())
          have alone : Post (ε := FactoryError) (fun l => ∀ o ∈ l, FromBound r f x s b t o) (pure #[T]) :=
            post_pure fun o ho => here (by simpa using ho)
          split
          · refine post_ite (fun _ => ?_) (fun _ => alone)
            refine post_bind fun l hl => post_pure fun o ho => ?_
            obtain ⟨a, ha, e⟩ := Array.mem_filterMap.mp ho
            refine .steps (l := #[a, T]) (by simp [T, bt]) (fun c hc => ?_) e
            rcases (by simpa using hc : c = a ∨ c = T) with rfl | rfl
            · exact Or.inr (Or.inl ⟨_, _, _, hl, ha⟩)
            · exact Or.inl rfl
          · exact alone
        · exact j3 ()
      clear_value J2
      split
      · rename_i hg' g' _ hg2
        refine post_bind fun im him => ?_
        have imo : ∀ c ∈ im.toArray, c = with_endpoints b ∨ (∃ s' t', Cand r f x s' t' c) ∨
            ∃ g, (r ()).part0.iso19111_bound_ops_intermediate_operation f g (with_endpoints b) x = .ok (some c) := by
          intro c hc
          cases im with
          | none => exact absurd hc (Array.not_mem_empty _)
          | some c' => simp at hc; subst hc; exact Or.inr (Or.inr ⟨_, him⟩)
        extract_lets -underBinder im'
        refine post_ite (fun _ => ?_) (fun _ => post_ite (fun _ => ?_) (fun _ => post_ite (fun _ => ?_) (fun _ => j2 () _)))
        · extract_lets -underBinder yes
          refine post_ite (fun _ => post_pure ?_) (fun _ => ?_)
          · cases im with
            | none => exact fun o ho => here (by simpa [im'] using ho)
            | some c =>
              intro o ho
              have e : (r ()).part0.iso19111_bound_ops_concatenate #[c, T] x = some o := by simpa [im'] using ho
              refine .steps (l := #[c, with_endpoints b]) (by simp) (fun d hd => ?_) e
              rcases (by simpa using hd : d = c ∨ d = with_endpoints b) with rfl | rfl
              · exact imo _ (by simp)
              · exact Or.inl rfl
          · refine post_bind fun firsts hf => ?_
            refine post_bind fun res hres => ?_
            refine post_ite (fun _ => post_pure ?_) (fun _ => j2 () _)
            refine post_loop (fun _ m => absurd m (Array.not_mem_empty _)) ?_ res hres
            intro a ha s hs
            refine post_pure (mem_add hs fun o e => .steps (by simp [T, bt]) (fun c hc => ?_) e)
            rcases Array.mem_push.mp hc with hc | hc
            · rcases Array.mem_append.mp hc with hc | hc
              · exact Or.inr (Or.inl ⟨_, _, _, hf, by have : c = a := by simpa using hc
                                                      exact this ▸ ha⟩)
              · exact imo c hc
            · exact Or.inl hc
        · refine post_bind fun firsts hf => ?_
          refine post_bind fun lasts hl => ?_
          extract_lets -underBinder fo J6
          have j6 : ∀ u l, (∀ o ∈ l, FromBound r f x s b t o) → Post (fun l => ∀ o ∈ l, FromBound r f x s b t o) (J6 u l) :=
            fun u l h => post_ite (fun _ => post_pure h) (fun _ => j2 () _)
          clear_value J6
          refine post_ite (fun _ => ?_) (fun _ => j6 _ _ fun _ m => absurd m (Array.not_mem_empty _))
          refine post_bind fun res hres => j6 _ _ ?_
          refine post_loop (fun _ m => absurd m (Array.not_mem_empty _)) ?_ res hres
          intro a ha s hs
          refine post_bind fun res hres => post_pure ?_
          refine post_loop hs ?_ res hres
          intro d hd s hs
          refine post_pure (mem_add hs fun o e => .steps (by simp [T, bt]) (fun c hc => ?_) e)
          rcases Array.mem_push.mp hc with hc | hc
          · rcases Array.mem_push.mp hc with hc | hc
            · rcases Array.mem_append.mp hc with hc | hc
              · exact Or.inr (Or.inl ⟨_, _, _, hf, by have : c = a := by simpa using hc
                                                      exact this ▸ ha⟩)
              · exact imo c hc
            · exact Or.inl hc
          · exact Or.inr (Or.inl ⟨_, _, _, hl, hc ▸ hd⟩)
        · refine post_ite (fun _ => post_pure fun o ho => ?_) (fun _ => ?_)
          · have : o = clarke_66_transformation T base t := by simpa using ho
            exact this ▸ .clarke
          · refine post_bind fun firsts hf => ?_
            refine post_ite (fun _ => post_pure fun o ho => ?_) (fun _ => j2 () _)
            obtain ⟨a, ha, e⟩ := Array.mem_filterMap.mp ho
            exact .clarke_steps ⟨_, hf, ha⟩ e
      · exact j2 () _
    clear_value J1 base_geog
    split
    · refine post_ite (fun _ => ?_) (fun _ => j1 ())
      refine post_bind fun l hl => ?_
      have k : ∀ o ∈ l, FromBound r f x s b t o := fun o ho => .base ⟨l, hl, ho⟩
      exact post_ite (fun _ => post_pure (mem_add k fun o e => .null e)) (fun _ => post_pure k)
    · exact j1 ()
  · exact post_pure fun _ m => absurd m (Array.not_mem_empty _)

end ProjModel.Gen.iso19111.bound_ops
