import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the objects and the operations that need each other, whatever the functions they call answer -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Cycle

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private def Q1Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

private theorem q1bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Q1Ok P (k v)) : Q1Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

private theorem q1pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1ok {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Q1Ok P (Except.ok v : Except ε β) := by
  intro w hw; cases hw; exact h

private theorem q1throw {ε β : Type} {P : β → Prop} {e : ε} : Q1Ok P (throw e : Except ε β) := by
  intro w hw; cases hw

private theorem q1ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Q1Ok P x) (h2 : ¬ c → Q1Ok P y) :
    Q1Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Q1Ok (fun t => match t with | .done s => P s | .yield s => P s) (f x s)) : Q1Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  have := step _ (Array.getElem_mem hi) s hs t ht
  cases t <;> exact this

private theorem q1loopI {β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → (match f x s with | .done s => P s | .yield s => P s)) : P (Id.run (forIn a init f)) := by
  refine LotC.array_inv a init f (fun _ => P) P h0 (fun _ h => h) ?_
  intro i hi s hs
  have := step _ (Array.getElem_mem hi) s hs
  cases h : f a[i] s with
  | done s' => rw [h] at this; exact Or.inl ⟨s', rfl, this⟩
  | yield s' => rw [h] at this; exact Or.inr ⟨s', rfl, this⟩

private theorem q1map_error {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

private theorem q1map {ε β γ : Type} {f : β → γ} {x : Except ε β} {v : γ} (h : Except.map f x = .ok v) : ∃ b, x = .ok b ∧ v = f b := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem q1find {ε β γ : Type} {Q : γ → Prop} (a : Array β) (f : β → Option γ × Unit → Except ε (ForInStep (Option γ × Unit)))
    (step : ∀ x ∈ a, Q1Ok (fun t => match t with | .done s => ∀ r, s.1 = some r → Q r | .yield s => s.1 = none) (f x (none, ()))) :
    Q1Ok (fun s : Option γ × Unit => ∀ r, s.1 = some r → Q r) (forIn a (none, ()) f) := by
  intro v hv
  refine LotC.array_inv_e a _ v f (fun _ s => s.1 = none) (fun s => ∀ r, s.1 = some r → Q r) rfl (fun s h r e => by rw [h] at e; cases e) ?_ hv
  intro i hi s t hs ht
  obtain ⟨o, u⟩ := s
  cases (show o = none from hs)
  have := step _ (Array.getElem_mem hi) t ht
  cases t <;> exact this

private theorem q1if {β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : β} (h1 : c → P x) (h2 : ¬ c → P y) : P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem q1weaken {ε β : Type} {P Q : β → Prop} {x : Except ε β} (h : Q1Ok P x) (imp : ∀ v, P v → Q v) : Q1Ok Q x :=
  fun v hv => imp v (h v hv)

private theorem q1bindI {β γ : Type} {Q : γ → Prop} (P : β → Prop) {x : Id β} {k : β → Id γ} (h : P (Id.run x)) (hk : ∀ s, P s → Q (Id.run (k s))) :
    Q (Id.run (x >>= k)) := hk _ h

section any
variable {α : Type} [Num α]

private theorem q1toOption {ε β : Type} {x : Except ε β} {v : β} (h : x.toOption = some v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- A definition written as a text gives a projected CRS with the name and the mark of the row, the domains of the registry and, among its
identifiers, the authority and the code asked for; the base, the conversion and the axes are those that the text says, never changed. -/
theorem q1_projected_crs_from_definition (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code : String) :
    ∀ c, AuthorityFactory.projected_crs_from_definition.once r f code = .ok c → ∃ sql row text parsed p, f.one sql code = .ok row ∧ (Rs.idx row 1).empty = false
      ∧ (r ()).part1.iso19111_json_create_from_user_input text f.db = .ok parsed ∧ (parsed = .Projected p ∨ ∃ b, parsed = .Bound b ∧ b.source = .Projected p)
      ∧ c.base = p.base ∧ c.conversion = p.conversion ∧ c.coordinate_system = p.coordinate_system
      ∧ c.identified.name = (Rs.idx row 0).text ∧ c.identified.deprecated = (Rs.idx row 2).flag ∧ f.usages "projected_crs" code = .ok c.identified.domains
      ∧ ∃ i ∈ c.identified.identifiers, Identifier.code_space' (α := α) i = f.authority ∧ Identifier.code' (α := α) i = code := by
  show Q1Ok _ _
  unfold AuthorityFactory.projected_crs_from_definition.once
  refine q1bind fun row hr => q1ite (fun _ => q1bind fun _ h => by cases h) (fun ne => ?_)
  have ne : (Rs.idx row 1).empty = false := by simpa using ne
  have hr := q1map_error hr
  obtain ⟨W, eW⟩ : ∃ W : ProjectedCRS α → Prop, W = fun c => ∃ sql row text parsed p, f.one sql code = .ok row ∧ (Rs.idx row 1).empty = false
      ∧ (r ()).part1.iso19111_json_create_from_user_input text f.db = .ok parsed ∧ (parsed = .Projected p ∨ ∃ b, parsed = .Bound b ∧ b.source = .Projected p)
      ∧ c.base = p.base ∧ c.conversion = p.conversion ∧ c.coordinate_system = p.coordinate_system
      ∧ c.identified.name = (Rs.idx row 0).text ∧ c.identified.deprecated = (Rs.idx row 2).flag ∧ f.usages "projected_crs" code = .ok c.identified.domains
      ∧ ∃ i ∈ c.identified.identifiers, Identifier.code_space' (α := α) i = f.authority ∧ Identifier.code' (α := α) i = code := ⟨_, rfl⟩
  refine q1weaken (P := W) ?_ (fun t h => by rw [eW] at h; exact h)
  have fin : ∀ text parsed p domains (own : Identified α), (r ()).part1.iso19111_json_create_from_user_input text f.db = .ok parsed →
      (parsed = .Projected p ∨ ∃ b, parsed = .Bound b ∧ b.source = .Projected p) → f.usages "projected_crs" code = .ok domains →
      own.name = (Rs.idx row 0).text → own.deprecated = (Rs.idx row 2).flag → own.domains = domains → (∃ i ∈ own.identifiers, Identifier.code_space' (α := α) i = f.authority ∧ Identifier.code' (α := α) i = code) →
      Q1Ok W (pure ({ identified := own, base := p.base, conversion := p.conversion, coordinate_system := p.coordinate_system, implicit_cs := p.implicit_cs } : ProjectedCRS α) : Except FactoryError (ProjectedCRS α)) := by
    intro text parsed p domains own h1 h2 h3 h4 h5 h6 h7
    refine q1pure ?_
    rw [eW]
    exact ⟨_, row, text, parsed, p, hr, ne, h1, h2, rfl, rfl, rfl, h4, h5, by rw [← h6] at h3; exact h3, h7⟩
  have known : ∀ l : Array Identifier, ¬ ¬ (l.any (fun i => decide (Identifier.code_space' (α := α) i = f.authority) && decide (Identifier.code' (α := α) i = code)) = true) →
      ∃ i ∈ l, Identifier.code_space' (α := α) i = f.authority ∧ Identifier.code' (α := α) i = code := by
    intro l k
    have k := not_not.mp k
    rw [Array.any_eq_true'] at k
    obtain ⟨i, hi, k⟩ := k
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k
    exact ⟨i, hi, k⟩
  clear eW
  dsimp only
  split
  all_goals
    refine q1bind fun parsed hp => ?_
    have hp := q1map_error hp
    cases parsed with
    | Projected p =>
      obtain ⟨own0, base, conv, cs, impl⟩ := p
      dsimp only
      refine q1bind fun d hd => ?_
      refine q1ite (fun k => ?_) (fun k => ?_)
      · exact fin _ _ ⟨own0, base, conv, cs, impl⟩ d { own0 with name := (Rs.idx row 0).text, deprecated := (Rs.idx row 2).flag, domains := d, identifiers := own0.identifiers.push (Identifier.new (α := α) f.authority code) }
          hp (Or.inl rfl) hd rfl rfl rfl ⟨Identifier.new (α := α) f.authority code, Array.mem_push_self, rfl, rfl⟩
      · exact fin _ _ ⟨own0, base, conv, cs, impl⟩ d { own0 with name := (Rs.idx row 0).text, deprecated := (Rs.idx row 2).flag, domains := d }
          hp (Or.inl rfl) hd rfl rfl rfl (known _ k)
    | Bound b =>
      dsimp only
      cases hs : b.source with
      | Projected p =>
        obtain ⟨own0, base, conv, cs, impl⟩ := p
        dsimp only
        refine q1bind fun d hd => ?_
        refine q1ite (fun k => ?_) (fun k => ?_)
        · exact fin _ _ ⟨own0, base, conv, cs, impl⟩ d { own0 with name := (Rs.idx row 0).text, deprecated := (Rs.idx row 2).flag, domains := d, identifiers := own0.identifiers.push (Identifier.new (α := α) f.authority code), canonical_bound := some b }
            hp (Or.inr ⟨b, rfl, hs⟩) hd rfl rfl rfl ⟨Identifier.new (α := α) f.authority code, Array.mem_push_self, rfl, rfl⟩
        · exact fin _ _ ⟨own0, base, conv, cs, impl⟩ d { own0 with name := (Rs.idx row 0).text, deprecated := (Rs.idx row 2).flag, domains := d, canonical_bound := some b }
            hp (Or.inr ⟨b, rfl, hs⟩) hd rfl rfl rfl (known _ k)
      | _ => exact q1bind fun _ h => by cases h
    | _ => exact q1bind fun _ h => by cases h

/-- A derived projected CRS written as a text keeps the base, the conversion and the axes of the text, and wears the name, the mark and the code
of the registry; and it is only asked for when the columns of the registry do not give the CRS. -/
theorem q1_derived_projected_crs_from_definition (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code : String) :
    (∀ c, AuthorityFactory.derived_projected_crs_from_definition.once r f code = .ok c → ∃ sql row p, f.one sql code = .ok row ∧ (Rs.idx row 1).empty = false
      ∧ (r ()).part1.iso19111_json_create_from_user_input (Rs.idx row 1).text f.db = .ok (.DerivedProjected p)
      ∧ c.base = p.base ∧ c.conversion = p.conversion ∧ c.coordinate_system = p.coordinate_system
      ∧ c.identified.name = (Rs.idx row 0).text ∧ c.identified.deprecated = (Rs.idx row 2).flag
      ∧ ∃ i ∈ c.identified.identifiers, Identifier.code_space' (α := α) i = f.authority ∧ Identifier.code' (α := α) i = code)
      ∧ ∀ c, AuthorityFactory.create_derived_projected_crs.once r f code = .ok c →
        (r ()).part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs_from_columns f code = .ok c
          ∨ (∃ e, (r ()).part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs_from_columns f code = .error e)
            ∧ (r ()).part1.iso19111_factory_AuthorityFactory_derived_projected_crs_from_definition f code = .ok c := by
  constructor
  · show Q1Ok _ _
    unfold AuthorityFactory.derived_projected_crs_from_definition.once
    refine q1bind fun row hr => q1ite (fun _ => q1bind fun _ h => by cases h) (fun ne => ?_)
    have ne : (Rs.idx row 1).empty = false := by simpa using ne
    have hr := q1map_error hr
    refine q1bind fun parsed hp => ?_
    have hp := q1map_error hp
    dsimp only
    cases parsed with
    | DerivedProjected p =>
      obtain ⟨own0, base, conv, cs⟩ := p
      dsimp only
      refine q1bind fun d hd => ?_
      refine q1ite (fun k => ?_) (fun k => ?_)
      · exact q1pure ⟨_, row, _, hr, ne, hp, rfl, rfl, rfl, rfl, rfl, Identifier.new (α := α) f.authority code, Array.mem_push_self, rfl, rfl⟩
      · refine q1pure ⟨_, row, _, hr, ne, hp, rfl, rfl, rfl, rfl, rfl, ?_⟩
        have k := not_not.mp k
        rw [Array.any_eq_true'] at k
        obtain ⟨i, hi, k⟩ := k
        simp only [Bool.and_eq_true, decide_eq_true_eq] at k
        exact ⟨i, hi, k⟩
    | _ => intro v h; cases h
  · intro c h
    unfold AuthorityFactory.create_derived_projected_crs.once at h
    cases e : (r ()).part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs_from_columns f code with
    | ok c' => rw [e] at h; exact Or.inl h
    | error x =>
      rw [e] at h
      cases d : (r ()).part1.iso19111_factory_AuthorityFactory_derived_projected_crs_from_definition f code with
      | ok c' => simp only [d] at h; exact Or.inr ⟨⟨x, rfl⟩, h⟩
      | error y => simp only [d] at h; cases h

/-- A CRS is resolved only when the registry is used, and only into one that is equivalent to it: with the flag of a change on the CRS off, or
without the registry, the CRS is the one given. -/
theorem q1_resolve_crs (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (context : CoordinateOperationContext α) :
    (context.registry ≠ .Database → resolve_crs.once r crs context = (crs, crs_extent crs, false))
      ∧ ((resolve_crs.once r crs context).1 = crs ∨ (resolve_crs.once r crs context).2.2 = true
          ∧ ((resolve_crs.once r crs context).1.is_equivalent_to_with crs .Equivalent = true ∨ (resolve_crs.once r crs context).1.is_equivalent_to_db crs context.db = true)) := by
  constructor
  · intro h
    unfold resolve_crs.once
    simp only [h, ne_eq, not_false_eq_true, ite_true]; rfl
  · obtain ⟨W, eW⟩ : ∃ W : Crs α × Option (ObjectDomain α) × Bool → Prop, W = fun x => x.1 = crs ∨ x.2.2 = true
          ∧ (x.1.is_equivalent_to_with crs .Equivalent = true ∨ x.1.is_equivalent_to_db crs context.db = true) := ⟨_, rfl⟩
    suffices W (resolve_crs.once r crs context) by rw [eW] at this; exact this
    have same : ∀ e b, W (Id.run (pure (crs.share, e, b))) := fun e b => by rw [eW]; exact Or.inl rfl
    unfold resolve_crs.once
    extract_lets -underBinder extent had approx start main
    have main_ok : ∀ u t, W (Id.run (main u t)) := by
      intro u t
      dsimp -zeta only [main]
      extract_lets -underBinder kind dirs eqv geoid
      have hit : ∀ x e, eqv x crs = true → W (Id.run (pure (x, e, true))) := by
        intro x e h
        rw [eW]
        refine Or.inr ⟨rfl, ?_⟩
        dsimp only [eqv] at h
        rw [Bool.or_eq_true, Bool.and_eq_true] at h
        exact h.imp id (·.1)
      clear_value eqv geoid
      split
      · extract_lets -underBinder factory
        split
        · extract_lets -underBinder changed jp
          have jp_ok : ∀ u e c, W (Id.run (jp u e c)) := fun u e c =>
            q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun k => hit _ _ k.1) (fun _ => same _ _)
          clear_value jp
          refine q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun _ => ?_) (fun _ => jp_ok () _ _)
          split <;> exact jp_ok () _ _
        · exact same _ _
      · extract_lets -underBinder name last
        have last_ok : ∀ u e, W (Id.run (last u e)) := by
          intro u e
          dsimp -zeta only [last]
          extract_lets -underBinder fin
          have fin_ok : ∀ u, W (Id.run (fin u)) := fun u => same _ _
          clear_value fin
          split
          · refine q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun _ => ?_) (fun _ => fin_ok ())
            exact q1bindI (Q := W) (fun _ => True) trivial (fun s _ => same _ _)
          · exact fin_ok ()
        clear_value last
        refine q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun _ => ?_) (fun _ => last_ok () _)
        extract_lets -underBinder auth
        split
        · dsimp only
          repeat' first
            | exact same _ _
            | exact last_ok () _
            | refine q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun k => hit _ _ k.1) (fun _ => ?_)
            | split
        · exact last_ok () _
    clear_value main
    refine q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun _ => same _ _) (fun _ => ?_)
    split
    · exact q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun _ => main_ok () _) (fun _ => main_ok () _)
    · exact q1if (P := fun x : Id (Crs α × Option (ObjectDomain α) × Bool) => W (Id.run x)) (fun _ => main_ok () _) (fun _ => main_ok () _)
    · exact main_ok () _
    · exact main_ok () _
    · exact same _ _

/-- The name of a frame gives a code only when the search answers one frame and no other: an unknown, unnamed or empty name gives none. -/
theorem q1_datum_by_name (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (name : String) :
    (name = "unknown" ∨ name = "unnamed" ∨ name = "" → AuthorityFactory.datum_by_name.once r db name = none)
      ∧ ∀ a c, AuthorityFactory.datum_by_name.once r db name = some (a, c) → ∃ d i,
        (r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (AuthorityFactory.create db "") name #[.GeodeticReferenceFrame] .Exact 2 = .ok #[.Datum (.Geodetic d)]
          ∧ d.identifiers[0]? = some i ∧ a = Identifier.code_space' (α := α) i ∧ c = Identifier.code' (α := α) i := by
  constructor
  · intro h
    unfold AuthorityFactory.datum_by_name.once
    rw [ite_eq_left (by rcases h with rfl | rfl | rfl <;> simp)]
  · intro a c h
    unfold AuthorityFactory.datum_by_name.once at h
    split at h
    · cases h
    · obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
      have hl := q1toOption hl
      dsimp only at h
      have k1 : l.size = 1 := by
        by_contra n
        simp [n] at h
      obtain ⟨x, rfl⟩ := Array.size_eq_one_iff.mp k1
      have ix : Rs.idx #[x] 0 = x := rfl
      simp only [ix] at h
      cases x with
      | Datum d =>
        cases d with
        | Geodetic d =>
          have h : Option.map (fun i => (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i)) (Rs.getO d.identifiers 0) = some (a, c) := by simpa using h
          obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.mp h
          cases e
          exact ⟨d, i, hl, hi, rfl, rfl⟩
        | _ => simp at h
      | _ => simp at h

/-- The geographic CRS of a name is one that the registry builds for the code of a row; without an answer, none of the rows can be built. It is asked
for among the CRSs with two axes, or with three, by the two public searches. -/
theorem q1_geographic_crs_from_name (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (name kind : String) :
    (∀ o, AuthorityFactory.geographic_crs_from_name.once r f name kind = .ok o → ∃ sql rows, f.db.query sql #[name, f.authority, name, f.authority] = .ok rows
      ∧ (∀ c, o = some c → ∃ row ∈ rows, (r ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs f (Rs.idx row 0).text = .ok c)
      ∧ (o = none → ∀ row ∈ rows, ∃ e, (r ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs f (Rs.idx row 0).text = .error e))
      ∧ AuthorityFactory.create_geographic_2d_crs_from_name.once r f name = (r ()).part1.iso19111_factory_AuthorityFactory_geographic_crs_from_name f name "geographic 2D"
      ∧ AuthorityFactory.create_geographic_3d_crs_from_name.once r f name = (r ()).part1.iso19111_factory_AuthorityFactory_geographic_crs_from_name f name "geographic 3D" := by
  refine ⟨?_, rfl, rfl⟩
  show Q1Ok _ _
  unfold AuthorityFactory.geographic_crs_from_name.once
  refine q1bind fun rows hq => q1bind fun s hs => ?_
  have inv := LotC.array_inv_e rows _ s _ (fun k (s : Option (Option (GeographicCRS α)) × Unit) => s.1 = none ∧ ∀ i : ℕ, ∀ hi : i < rows.size, i < k →
        ∃ e, (r ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs f (Rs.idx rows[i] 0).text = .error e)
      (fun s => (s.1 = none ∧ ∀ row ∈ rows, ∃ e, (r ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs f (Rs.idx row 0).text = .error e)
        ∨ ∃ c, s.1 = some (some c) ∧ ∃ row ∈ rows, (r ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs f (Rs.idx row 0).text = .ok c)
      ⟨rfl, fun i _ h => absurd h (Nat.not_lt_zero i)⟩ (fun s h => Or.inl ⟨h.1, fun row hr => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
        exact h.2 i hi hi⟩) ?_ hs
  · obtain ⟨o, u⟩ := s
    rcases inv with ⟨e, no⟩ | ⟨c, e, row, hr, hc⟩
    · cases (show o = none from e)
      exact q1pure ⟨_, rows, hq, (fun c h => by cases h), fun _ => no⟩
    · cases (show o = some (some c) from e)
      exact q1pure ⟨_, rows, hq, (fun c' h => by cases h; exact ⟨row, hr, hc⟩), fun h => by cases h⟩
  · intro i hi s t ⟨a, b⟩ ht
    cases hc : (r ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs f (Rs.idx rows[i] 0).text with
    | ok c =>
      rw [hc] at ht
      cases ht
      exact Or.inr ⟨c, rfl, _, Array.getElem_mem hi, hc⟩
    | error e =>
      rw [hc] at ht
      cases ht
      refine ⟨rfl, fun j hj lt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact b j hj lt
      · exact ⟨e, hc⟩

end any

end ProjModel.Q1Cycle
