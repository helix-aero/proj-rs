import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: extents, identities of datums, texts and the ballpark answer -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1More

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

private theorem q1okOr {ε β : Type} {o : Option β} {e : ε} {v : β} (h : Rs.okOr o e = .ok v) : o = some v := by
  cases o <;> cases h; rfl

/-- The identity of a datum is always an identifier that is written somewhere: the first of the ensemble of the CRS, the first of its frame, or the first
of the one and only frame of that name in the registry, and only when the two frames are equivalent. -/
theorem q1_datum_identity (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : DatabaseContext α) :
    ∀ a c, datum_identity.once r crs db = some (a, c) → ∃ i, a = Identifier.code_space' (α := α) i ∧ c = Identifier.code' (α := α) i
      ∧ ((∃ e, ((∃ g, crs = .Geographic g ∧ g.datum_ensemble = some e) ∨ ∃ g, crs = .Geodetic g ∧ g.datum_ensemble = some e) ∧ e.identified.identifiers[0]? = some i)
        ∨ ∃ f, equiv.geodetic_frame crs = some f ∧ (f.identifiers[0]? = some i
          ∨ ∃ found, (r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (AuthorityFactory.create db "") f.name #[.GeodeticReferenceFrame] .Exact 2
              = .ok #[.Datum (.Geodetic found)] ∧ equiv.frames_equivalent_with_database f found db = true ∧ found.identifiers[0]? = some i)) := by
  intro a c
  obtain ⟨W, eW⟩ : ∃ W : String × String → Prop, W = fun p => ∃ i, p.1 = Identifier.code_space' (α := α) i ∧ p.2 = Identifier.code' (α := α) i
      ∧ ((∃ e, ((∃ g, crs = .Geographic g ∧ g.datum_ensemble = some e) ∨ ∃ g, crs = .Geodetic g ∧ g.datum_ensemble = some e) ∧ e.identified.identifiers[0]? = some i)
        ∨ ∃ f, equiv.geodetic_frame crs = some f ∧ (f.identifiers[0]? = some i
          ∨ ∃ found, (r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (AuthorityFactory.create db "") f.name #[.GeodeticReferenceFrame] .Exact 2
              = .ok #[.Datum (.Geodetic found)] ∧ equiv.frames_equivalent_with_database f found db = true ∧ found.identifiers[0]? = some i)) := ⟨_, rfl⟩
  suffices ∀ p, datum_identity.once r crs db = some p → W p by intro h; have := this _ h; rw [eW] at this; exact this
  have ens : ∀ e i, (match crs with | .Geographic g => g.datum_ensemble | .Geodetic g => g.datum_ensemble | _ => none) = some e → e.identified.identifiers[0]? = some i →
      W (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i) := by
    intro e i h hi
    rw [eW]
    refine ⟨i, rfl, rfl, Or.inl ⟨e, ?_, hi⟩⟩
    split at h
    · exact Or.inl ⟨_, rfl, h⟩
    · exact Or.inr ⟨_, rfl, h⟩
    · cases h
  have own : ∀ f i, equiv.geodetic_frame crs = some f → f.identifiers[0]? = some i → W (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i) := by
    intro f i h hi
    rw [eW]
    exact ⟨i, rfl, rfl, Or.inr ⟨f, h, Or.inl hi⟩⟩
  have named : ∀ f found i, equiv.geodetic_frame crs = some f →
      (r ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (AuthorityFactory.create db "") f.name #[.GeodeticReferenceFrame] .Exact 2 = .ok #[.Datum (.Geodetic found)] →
      equiv.frames_equivalent_with_database f found db = true → found.identifiers[0]? = some i → W (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i) := by
    intro f found i h h1 h2 hi
    rw [eW]
    exact ⟨i, rfl, rfl, Or.inr ⟨f, h, Or.inr ⟨found, h1, h2, hi⟩⟩⟩
  clear eW
  intro p h
  unfold datum_identity.once at h
  extract_lets -underBinder ensemble at h
  have last : ∀ p, (do
      let e ← ensemble
      let i ← Rs.getO e.identifiers 0
      some (Identifier.code_space' (α := α) i, Identifier.code' (α := α) i)) = some p → W p := by
    intro p h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ens e i he hi
  split at h
  · rename_i i hi
    cases h
    obtain ⟨e, he, hi⟩ := Option.bind_eq_some_iff.mp hi
    exact ens e i he hi
  · obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i i hi
      cases h
      exact own f i hf hi
    · split at h
      · split at h
        · rename_i l hl
          by_cases k1 : l.size = 1
          · obtain ⟨x, rfl⟩ := Array.size_eq_one_iff.mp k1
            have ix : Rs.idx #[x] 0 = x := rfl
            simp only [ix] at h
            cases x with
            | Datum d =>
              cases d with
              | Geodetic found =>
                rw [ite_eq_left (by simp)] at h
                by_cases k3 : equiv.frames_equivalent_with_database f found db = true
                · rw [ite_eq_left k3] at h
                  cases hi : Rs.getO found.identifiers 0 with
                  | some i =>
                    rw [hi] at h
                    cases h
                    exact named f found i hf hl k3 hi
                  | none =>
                    rw [hi] at h
                    cases crs <;> first | exact last _ h | cases h
                · rw [ite_eq_right k3] at h
                  cases crs <;> first | exact last _ h | cases h
              | _ =>
                rw [ite_eq_right (by simp)] at h
                cases crs <;> first | exact last _ h | cases h
            | _ =>
              rw [ite_eq_right (by simp)] at h
              cases crs <;> first | exact last _ h | cases h
          · rw [ite_eq_right (fun k => k1 (by simpa using k.1))] at h
            cases crs <;> first | exact last _ h | cases h
        · cases crs <;> first | exact last _ h | cases h
      · cases crs <;> first | exact last _ h | cases h

/-- The coordinate metadata of a code are those of its row: the CRS is the one of the text when the row has no code of a CRS and the registered one
otherwise, and an epoch is given exactly when the row has one. -/
theorem q1_create_coordinate_metadata (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code : String) :
    ∀ m, AuthorityFactory.create_coordinate_metadata.once r f code = .ok m → ∃ sql row crs, f.one sql code = .ok row
      ∧ (if (Rs.idx row 0).empty = true then (r ()).part1.iso19111_json_create_from_user_input (Rs.idx row 2).text f.db = .ok crs
          else (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system (AuthorityFactory.create f.db (Rs.idx row 0).text) (Rs.idx row 1).text = .ok crs)
      ∧ (((Rs.idx row 3).empty = true ∧ coordinate_metadata.CoordinateMetadata.create_without_epoch crs = .ok m)
        ∨ ((Rs.idx row 3).empty = false ∧ ∃ epoch, (Rs.idx row 3).f64 = .ok epoch ∧ (r ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_create crs epoch f.db = .ok m)) := by
  intro m h
  unfold AuthorityFactory.create_coordinate_metadata.once at h
  obtain ⟨row, hr, h⟩ := LotC.bind_eq_ok h
  have hr := q1map_error hr
  have h := q1map_error h
  dsimp only at h
  have last : ∀ crs, (if (Rs.idx row 3).empty = true then coordinate_metadata.CoordinateMetadata.create_without_epoch crs
      else do
        let e ← (Rs.idx row 3).f64
        (r ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_create crs e f.db) = .ok m → (((Rs.idx row 3).empty = true ∧ coordinate_metadata.CoordinateMetadata.create_without_epoch crs = .ok m)
        ∨ ((Rs.idx row 3).empty = false ∧ ∃ epoch, (Rs.idx row 3).f64 = .ok epoch ∧ (r ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_create crs epoch f.db = .ok m)) := by
    intro crs h
    split at h
    · exact Or.inl ⟨by assumption, h⟩
    · obtain ⟨e, he, h⟩ := LotC.bind_eq_ok h
      exact Or.inr ⟨by simpa using (by assumption : ¬ (Rs.idx row 3).empty = true), e, he, h⟩
  by_cases k : (Rs.idx row 0).empty = true
  · rw [ite_eq_left k] at h
    obtain ⟨crs, hc, h⟩ := LotC.bind_eq_ok h
    exact ⟨_, row, crs, hr, by rw [ite_eq_left k]; exact hc, last crs h⟩
  · rw [ite_eq_right k] at h
    obtain ⟨crs, hc, h⟩ := LotC.bind_eq_ok h
    exact ⟨_, row, crs, hr, by rw [ite_eq_right k]; exact hc, last crs h⟩

/-- A geodetic CRS written as a text wears the properties of the registry, not those of the text: the CRS of the text, or the source of the bound CRS
of the text, which then keeps this bound CRS; a text of any other kind is an error. -/
theorem q1_expand_geodetic_text (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code text name : String) (deprecated : Cell α) (remarks : String) :
    ∀ c, AuthorityFactory.expand_geodetic_text.once r f code text name deprecated remarks = .ok c → ∃ (own : Identified α) (object : Crs α), f.properties code name deprecated remarks "geodetic_crs" = .ok own
      ∧ (r ()).part1.iso19111_json_create_from_user_input (add_type_crs_if_needed (α := α) text) f.db = .ok object
      ∧ ((∃ b g, object = .Bound b ∧ as_geodetic b.source_crs = some g
            ∧ as_geodetic (BoundCRS.create (.Geodetic (with_identified g own)) b.target_crs b.transformation').base_crs_with_canonical_bound_crs = some c)
        ∨ ∃ g, as_geodetic object = some g ∧ c = with_identified g own) := by
  show Q1Ok _ _
  unfold AuthorityFactory.expand_geodetic_text.once
  refine q1bind fun own ho => q1bind fun object hp => ?_
  dsimp only
  split
  · rename_i b
    refine q1bind fun g hg => ?_
    intro c h
    exact ⟨own, _, ho, hp, Or.inl ⟨b, g, rfl, q1okOr hg, q1okOr h⟩⟩
  · intro c h
    obtain ⟨g, hg, e⟩ := Option.map_eq_some_iff.mp (q1okOr h)
    exact ⟨own, _, ho, hp, Or.inr ⟨g, hg, e.symm⟩⟩

/-- Without a registry to ask, the operation between two CRSs is the first of the list computed with the registry off; an empty list gives none. -/
theorem q1_create_operation (r : Unit → Gen.crs.ignf_definition.Cycle α) (s : CoordinateOperationFactory) (source target : Crs α) :
    ∀ o, CoordinateOperationFactory.create_operation.once r s source target = .ok o → ∃ context l, context.registry = .None
      ∧ (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations s source target context = .ok l ∧ o = l[0]? := by
  show Q1Ok _ _
  unfold CoordinateOperationFactory.create_operation.once
  exact q1bind fun db hd => q1bind fun l hl => q1pure ⟨_, l, rfl, hl, rfl⟩

/-- The extent of a CRS that is not compound is the one of its first domain; a compound CRS uses its own first, and without one it has none as soon as
no component has any. -/
theorem q1_crs_extent (crs : Crs α) (rec' : Crs α → Option (ObjectDomain α)) :
    ((∀ c, crs ≠ .Compound c) → crs_extent.once rec' crs = crs.domains[0]?.map extent_of)
      ∧ (∀ d, crs.domains[0]? = some d → crs_extent.once rec' crs = some (extent_of d))
      ∧ (∀ c, crs = .Compound c → crs.domains[0]? = none → (∀ x ∈ c.components', rec' x = none) → crs_extent.once rec' crs = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold crs_extent.once
    split
    · exact absurd rfl (h _)
    · rfl
  · intro d h
    have h' : Rs.getO crs.domains 0 = some d := h
    unfold crs_extent.once
    split
    · simp only [h'] <;> rfl
    · simp only [h', Option.map_some]
  · rintro c rfl h none'
    have h' : Rs.getO (Crs.Compound c).domains 0 = none := h
    unfold crs_extent.once
    simp only [h']
    have run : ∀ l : List (Crs α), ∀ k : Crs α → Option (ObjectDomain α) → Option (ForInStep (Option (ObjectDomain α))), (∀ x ∈ l, k x none = some (.yield none)) →
        forIn l (none : Option (ObjectDomain α)) k = some none := by
      intro l k
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro h
        rw [List.forIn_cons, h x List.mem_cons_self]
        exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [← Array.forIn_toList, run _ _ (fun x hx => by dsimp only; rw [none' x (Array.mem_toList_iff.mp hx)]; rfl)]
    try rfl

/-- An extent without a box meets every other; two extents with a box meet when their boxes do. -/
theorem q1_extent_intersects (a b : ObjectDomain α) :
    (a.bounding_box = none ∨ b.bounding_box = none → extent_intersects a b = true)
      ∧ (extent_intersects a b = false → ∃ x y, a.bounding_box = some x ∧ b.bounding_box = some y ∧ x.intersects y = false) := by
  unfold extent_intersects
  cases a.bounding_box <;> cases b.bounding_box <;> simp

/-- The answer is only the null operation of an ensemble when there is an operation, every one is a chain, and each chain has a step between an ensemble
and one of its members. -/
theorem q1_only_ensemble_null_operations (l : Array (CoordinateOperation α)) (h : only_ensemble_null_operations l = true) :
    l ≠ #[] ∧ ∀ o ∈ l, ∃ c, o = .Concatenated c ∧ ∃ s ∈ c.steps, ∃ a b, s.operation.source_crs = some a ∧ s.operation.target_crs = some b
      ∧ (member_of_ensemble a b = true ∨ member_of_ensemble b a = true) := by
  unfold only_ensemble_null_operations at h
  rw [Bool.and_eq_true] at h
  refine ⟨by rintro rfl; simp at h, fun o ho => ?_⟩
  have h := Array.all_eq_true'.mp h.2 o ho
  cases o with
  | Concatenated c =>
    have h : c.steps.any _ = true := h
    rw [Array.any_eq_true'] at h
    obtain ⟨s, hs, h⟩ := h
    refine ⟨c, rfl, s, hs, ?_⟩
    beta_reduce at h
    extract_lets -underBinder op own at h
    clear_value own
    split at h
    · cases h
    · split at h
      · rename_i a b e
        rw [Prod.mk.injEq] at e
        have h : (member_of_ensemble a b || member_of_ensemble b a) = true := h
        exact ⟨a, b, e.1, e.2, by simpa using h⟩
      · cases h
  | _ => cases h

/-- Each body named for an ellipsoid comes from a row of the registry whose semi-major axis can be read; a registry that fails names none. -/
theorem q1_ellipsoid_bodies_named (db : DatabaseContext α) (name : String) :
    ∀ x ∈ db.ellipsoid_bodies_named name, ∃ sql params rows, db.query sql params = .ok rows ∧ ∃ row ∈ rows, x.1 = (Rs.idx row 0).text ∧ (Rs.idx row 1).f64 = .ok x.2 := by
  intro x hx
  unfold DatabaseContext.ellipsoid_bodies_named at hx
  dsimp only at hx
  split at hx
  · rename_i rows hq
    obtain ⟨row, hr, e⟩ := Array.mem_filterMap.mp hx
    obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.mp e
    refine ⟨_, _, rows, hq, row, hr, ?_⟩
    cases k : (Rs.idx row 1).f64 with
    | error _ => rw [k] at ha; cases ha
    | ok v => rw [k] at ha; cases ha; cases e; exact ⟨rfl, rfl⟩
  · exact absurd (Array.mem_toList_iff.mpr hx) List.not_mem_nil

/-- A leg of a pivot is empty between two geographic CRSs with one prime meridian and the same order of axes, and between two CRSs that are both not
geographic; between two geographic CRSs with two prime meridians it is the first operation of their datum, not a ballpark; between a geographic one and
another it is a conversion with the two CRSs, or the leg does not exist. -/
theorem q1_pivot_leg (a b : Crs α) :
    (geographic_of a = none → geographic_of b = none → pivot_leg a b = some none)
      ∧ (∀ x y, geographic_of a = some x → geographic_of b = some y → geodetic_ops.same_prime_meridian a b = true → geodetic_ops.axis_reversal_between x y = false → pivot_leg a b = some none)
      ∧ (∀ x y, geographic_of a = some x → geographic_of b = some y → geodetic_ops.same_prime_meridian a b = false → pivot_leg a b =
          (((Gen.crs.ignf_definition.deep Rs.loopFuel ()).part1.iso19111_geodetic_ops_geodetic_operations a b (.ByDatum false)).toOption.bind fun found => (Rs.getO found 0).map some))
      ∧ ((geographic_of a).isSome ≠ (geographic_of b).isSome → pivot_leg a b = none ∨ ∃ c, geographic_geocentric a b = some c ∧ pivot_leg a b = some (some (.Conversion c))) := by
  unfold pivot_leg pivot_leg.once
  refine ⟨fun h1 h2 => by rw [h1, h2], fun x y h1 h2 m h => by rw [h1, h2]; simp [h, m], fun x y h1 h2 m => by rw [h1, h2]; simp [m], fun h => ?_⟩
  cases h1 : geographic_of a <;> cases h2 : geographic_of b <;> rw [h1, h2] at h <;> simp at h ⊢ <;>
    cases geographic_geocentric a b <;> simp

end any

end ProjModel.Q1More
