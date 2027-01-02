import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.factory.s19

/-! # `iso19111::factory`: the CRSs built from the parts of a WKT 1 text, and those asked for by codes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Frames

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

variable {α : Type} [Num α]

/-- The datum name of a WKT 1 text: WGS_1984 is always the World Geodetic System 1984, a name without an underscore is kept as it is written, and a
missing name is unnamed; the database is not asked for any of them. -/
theorem q1_wkt1_datum_name (db : DatabaseContext α) (name : String) :
    db.wkt1_datum_name (some "WGS_1984") = "World Geodetic System 1984"
      ∧ (Rs.contains name (Rs.pChar '_') = false → db.wkt1_datum_name (some name) = name)
      ∧ db.wkt1_datum_name none = "unnamed" := by
  have key : ∀ name, Rs.contains name (Rs.pChar '_') = false → db.wkt1_datum_name (some name) = name := by
    intro name h
    have n : name ≠ "WGS_1984" := by
      rintro rfl
      exact absurd h (by decide)
    unfold DatabaseContext.wkt1_datum_name
    simp only [Option.getD_some, n, h, ite_false, Bool.false_eq_true, not_false_eq_true, ite_true]
    rfl
  refine ⟨rfl, key name, ?_⟩
  exact key "unnamed" (by decide)

/-- The frame built from the parts of a text keeps them: the semi-major axis in metres, the offset of the prime meridian as it is given, and the name
of the meridian when there is one; without a name, a zero offset on the Earth is Greenwich. -/
theorem q1_geodetic_reference_frame (db : DatabaseContext α) (parts : GeodeticComponents α) :
    (db.geodetic_reference_frame parts).prime_meridian.longitude.value = parts.prime_meridian_offset
      ∧ (db.geodetic_reference_frame parts).ellipsoid.semi_major = Measure.length parts.semi_major_metre
      ∧ (db.geodetic_reference_frame parts).identified.name = db.wkt1_datum_name parts.datum_name
      ∧ (∀ n, parts.prime_meridian_name = some n → (db.geodetic_reference_frame parts).prime_meridian.identified.name = n)
      ∧ (parts.prime_meridian_name = none → Num.eq parts.prime_meridian_offset (0.0 : α) → (db.geodetic_reference_frame parts).ellipsoid.body = "Earth" →
        (db.geodetic_reference_frame parts).prime_meridian.identified.name = "Greenwich") := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · unfold DatabaseContext.geodetic_reference_frame
    dsimp only [GeodeticReferenceFrame.create]
    show Ellipsoid.semi_major (if _ then _ else _) = _
    split <;> rfl
  · intro n h
    unfold DatabaseContext.geodetic_reference_frame
    simp only [h]; rfl
  · intro h z b
    have b : projstring.guess_body_in parts.semi_major_metre (some db) = "Earth" := b
    unfold DatabaseContext.geodetic_reference_frame
    simp only [h, z, b, and_self, ite_true]; rfl

/-- The geographic and the geocentric CRS of the same parts have the same frame, and the geographic one the axes given; a name that ends with
(deprecated) loses these words and marks the CRS. -/
theorem q1_create_crs_from_parts (db : DatabaseContext α) (parts : GeodeticComponents α) (cs : EllipsoidalCS α) (unit : Option String) (factor : α) :
    (db.create_geographic_crs parts cs).datum = some (db.geodetic_reference_frame parts) ∧ (db.create_geographic_crs parts cs).coordinate_system = cs
      ∧ (∃ c, db.create_geocentric_crs parts unit factor = .Geocentric c ∧ c.datum = some (db.geodetic_reference_frame parts) ∧ c.identified = (db.create_geographic_crs parts cs).identified)
      ∧ (∀ s, parts.crs_name = some s → ∀ t, Rs.stripSuffix s (Rs.pStr " (deprecated)") = some t →
          (db.create_geographic_crs parts cs).identified.name = t ∧ (db.create_geographic_crs parts cs).identified.deprecated = true) := by
  refine ⟨rfl, rfl, ⟨_, rfl, rfl, rfl⟩, ?_⟩
  intro s h t ht
  have : object_name (α := α) parts.crs_name = (t, true) := by
    unfold object_name
    simp only [h, Option.getD_some, ht]
  unfold DatabaseContext.create_geographic_crs
  rw [this]
  exact ⟨rfl, rfl⟩

/-- Between a CRS and itself there is no operation to give; and when the target is a projected CRS whose base is the source, its own conversion is the
only answer, in the search by codes of one authority too. -/
theorem q1_operations_by_codes (f : AuthorityFactory α) (source target : String × String) (pivots : Array (String × String)) (superseded : SupersededOperations) :
    f.create_from_crs_codes_with_intermediates source source pivots = .ok #[]
      ∧ (∀ c, f.projected_deriving_conversion source target = some c → f.create_from_coordinate_reference_system_codes_in source target superseded = .ok #[.Conversion c])
      ∧ ∀ a b c, f.projected_deriving_conversion (f.authority, a) (f.authority, b) = some c → f.create_from_coordinate_reference_system_codes a b = .ok #[.Conversion c] := by
  have key : ∀ s t p c, f.projected_deriving_conversion s t = some c → f.create_from_coordinate_reference_system_codes_in s t p = .ok #[.Conversion c] := by
    intro s t p c h
    unfold AuthorityFactory.create_from_coordinate_reference_system_codes_in
    simp only [h]; rfl
  refine ⟨?_, fun c h => key _ _ _ c h, fun a b c h => key _ _ _ c h⟩
  unfold AuthorityFactory.create_from_crs_codes_with_intermediates
  simp only [ite_true]; rfl

private theorem q1collect (n : ℕ) (f : AuthorityFactory α) (sql : String) (params : Array String) :
    ∀ l, AuthorityFactory.collect_geodetic_crs.once (Gen.crs.ignf_definition.deep n) f sql params = .ok l → ∃ rows, f.db.query sql params = .ok rows
      ∧ ∀ c ∈ l, ∃ row ∈ rows, (Gen.crs.ignf_definition.deep n ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok c := by
  show Q1Ok _ _
  generalize Gen.crs.ignf_definition.deep (α := α) n = r
  unfold AuthorityFactory.collect_geodetic_crs.once
  refine q1bind fun rows hq => q1bind fun l hl => q1pure ⟨rows, hq, ?_⟩
  refine q1loop (P := fun l : Array (GeodeticCRS α) => ∀ c ∈ l, ∃ row ∈ rows, (r ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok c)
    rows _ _ (fun c hc => absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil) ?_ l hl
  intro row hrow s hs
  dsimp only
  split
  · rename_i c hc
    refine q1pure ?_
    intro x hx
    rcases Array.mem_push.mp hx with hx | rfl
    · exact hs x hx
    · exact ⟨row, hrow, hc⟩
  · exact q1pure hs

/-- Each geodetic CRS on a datum, or on an ellipsoid, is one that the factory builds for a row answered for that datum or that ellipsoid. -/
theorem q1_create_geodetic_crs_from (f : AuthorityFactory α) (auth code kind : String) :
    (∀ l, f.create_geodetic_crs_from_datum auth code kind = .ok l → ∃ sql tail rows, f.db.query sql (#[auth, code] ++ tail) = .ok rows
      ∧ ∀ c ∈ l, ∃ row ∈ rows, (Gen.crs.ignf_definition.deep 999999 ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok c)
      ∧ ∀ l, f.create_geodetic_crs_from_ellipsoid auth code kind = .ok l → ∃ sql tail rows, f.db.query sql (#[auth, code] ++ tail) = .ok rows
      ∧ ∀ c ∈ l, ∃ row ∈ rows, (Gen.crs.ignf_definition.deep Rs.loopFuel ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok c := by
  have fin : ∀ n sql params (l : Array (GeodeticCRS α)), (∃ tail, params = #[auth, code] ++ tail) →
      AuthorityFactory.collect_geodetic_crs.once (Gen.crs.ignf_definition.deep n) f sql params = .ok l → ∃ sql tail rows, f.db.query sql (#[auth, code] ++ tail) = .ok rows
      ∧ ∀ c ∈ l, ∃ row ∈ rows, (Gen.crs.ignf_definition.deep n ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs (f.child (Rs.idx row 0).text) (Rs.idx row 1).text = .ok c := by
    rintro n sql _ l ⟨tail, rfl⟩ h
    obtain ⟨rows, hq, h⟩ := q1collect n f _ _ l h
    exact ⟨sql, tail, rows, hq, h⟩
  have t0 : ∃ tail : Array String, #[auth, code] = #[auth, code] ++ tail := ⟨#[], (Array.append_empty).symm⟩
  have t1 : ∀ a : String, ∃ tail : Array String, (#[auth, code] : Array String).push a = #[auth, code] ++ tail := fun a => ⟨#[a], Array.push_eq_append⟩
  have t2 : ∀ a b : String, ∃ tail : Array String, ((#[auth, code] : Array String).push a).push b = #[auth, code] ++ tail := fun a b => ⟨#[a, b], by simp⟩
  constructor
  · intro l h
    replace h : AuthorityFactory.create_geodetic_crs_from_datum.once (Gen.crs.ignf_definition.deep (999999 + 1)) f auth code kind = .ok l := h
    unfold AuthorityFactory.create_geodetic_crs_from_datum.once at h
    dsimp only at h
    split at h <;> split at h
    · exact fin 999999 _ _ l (t2 _ _) h
    · exact fin 999999 _ _ l (t1 _) h
    · exact fin 999999 _ _ l (t1 _) h
    · exact fin 999999 _ _ l t0 h
  · intro l h
    unfold AuthorityFactory.create_geodetic_crs_from_ellipsoid at h
    dsimp only at h
    split at h <;> split at h
    · exact fin _ _ _ l (t2 _ _) h
    · exact fin _ _ _ l (t1 _) h
    · exact fin _ _ _ l (t1 _) h
    · exact fin _ _ _ l t0 h

/-- Without the registry, a context resolves a CRS into itself; and the CRS shared for a code is the one kept from before or the one that the
registry builds, never another. -/
theorem q1_shared_crs (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (crs : Crs α) (f : AuthorityFactory α) (code : String) :
    (context.registry ≠ .Database → context.resolved_crs crs = crs)
      ∧ ∀ c, AuthorityFactory.create_shared_crs.once r f code = .ok c → search_cache.SearchCache.crs f.db.conn.search (f.authority, code) = some c
        ∨ (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system f code = .ok c := by
  constructor
  · intro h
    show (resolve_crs.once _ crs context).1 = crs
    unfold resolve_crs.once
    simp only [h, ne_eq, not_false_eq_true, ite_true]; rfl
  · intro c h
    unfold AuthorityFactory.create_shared_crs.once at h
    dsimp only at h
    split at h
    · rename_i c' hc
      cases h; exact Or.inl hc
    · obtain ⟨c', hc, h⟩ := LotC.bind_eq_ok h
      cases h; exact Or.inr hc

/-- The CRSs of a datum that a context can go through come from the registry, under the authority of the datum or under the
one of the context; a registry that fails gives none. -/
theorem q1_candidate_geodetic_crs (r : Unit → Gen.crs.ignf_definition.Cycle α) (db : DatabaseContext α) (authority : String) (datum : String × String) (crs : Crs α) :
    ∀ x ∈ candidate_geodetic_crs.once r db authority datum crs, ∃ a l, (a = datum.1 ∨ a = authority)
      ∧ (r ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum (AuthorityFactory.create db a) datum.1 datum.2 "" = .ok l
      ∧ ∃ c ∈ l, x = Crs.from_GeodeticCRS c := by
  intro x hx
  have key : ∀ a, (a = datum.1 ∨ a = authority) → x ∈ ((((r ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum (AuthorityFactory.create db a) datum.1 datum.2 "").toOption.getD default).map Crs.from_GeodeticCRS)
      → ∃ a l, (a = datum.1 ∨ a = authority)
      ∧ (r ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum (AuthorityFactory.create db a) datum.1 datum.2 "" = .ok l
      ∧ ∃ c ∈ l, x = Crs.from_GeodeticCRS c := by
    intro a ha hx
    obtain ⟨c, hc, e⟩ := Array.mem_map.mp hx
    cases h : (r ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum (AuthorityFactory.create db a) datum.1 datum.2 "" with
    | error e => rw [h] at hc; exact absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil
    | ok l => rw [h] at hc; exact ⟨a, l, ha, h, c, hc, e.symm⟩
  unfold candidate_geodetic_crs.once at hx
  refine key _ ?_ hx
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A compound CRS found again in the registry is built, without error, for a row that names it; one that has not two components finds nothing. -/
theorem q1_create_compound_crs_from_existing (r : Unit → AuthorityFactory.create_compound_crs_from_existing.Cycle α) (f : AuthorityFactory α) (crs : CompoundCRS α) :
    (crs.components'.size ≠ 2 → AuthorityFactory.create_compound_crs_from_existing.once r f crs = #[])
      ∧ ∀ c ∈ AuthorityFactory.create_compound_crs_from_existing.once r f crs, ∃ sql params rows, f.db.text_rows sql params = .ok rows
        ∧ ∃ row ∈ rows, (f.child (Rs.idx row 0)).create_compound_crs (Rs.idx row 1) = .ok c := by
  constructor
  · intro h
    unfold AuthorityFactory.create_compound_crs_from_existing.once
    have : Int.ofNat crs.components'.size ≠ 2 := by simpa using fun k : (crs.components'.size : Int) = 2 => h (by exact_mod_cast k)
    simp only [this, ne_eq, not_false_eq_true, ite_true]; rfl
  · obtain ⟨G, eG⟩ : ∃ G : Array (CompoundCRS α) → Prop, G = fun l => ∀ c ∈ l, ∃ sql params rows, f.db.text_rows sql params = .ok rows
        ∧ ∃ row ∈ rows, (f.child (Rs.idx row 0)).create_compound_crs (Rs.idx row 1) = .ok c := ⟨_, rfl⟩
    suffices G (AuthorityFactory.create_compound_crs_from_existing.once r f crs) by rw [eG] at this; exact this
    have nil : G #[] := by rw [eG]; intro c hc; exact absurd (Array.mem_toList_iff.mpr hc) List.not_mem_nil
    have found : ∀ sql params rows, f.db.text_rows sql params = .ok rows →
        G (rows.filterMap fun row => ((f.child (Rs.idx row 0)).create_compound_crs (Rs.idx row 1)).toOption) := by
      intro sql params rows h
      rw [eG]
      intro c hc
      obtain ⟨row, hr, e⟩ := Array.mem_filterMap.mp hc
      refine ⟨sql, params, rows, h, row, hr, ?_⟩
      cases k : (f.child (Rs.idx row 0)).create_compound_crs (Rs.idx row 1) with
      | error x => rw [k] at e; cases e
      | ok c' => rw [k] at e; cases e; rfl
    clear eG
    have last : ∀ sql params, G (Id.run (match f.db.text_rows sql params with
        | .ok rows => pure (rows.filterMap fun row => ((f.child (Rs.idx row 0)).create_compound_crs (Rs.idx row 1)).toOption)
        | _ => pure #[])) := by
      intro sql params
      cases h : f.db.text_rows sql params with
      | error e => exact nil
      | ok rows => exact found _ _ rows h
    unfold AuthorityFactory.create_compound_crs_from_existing.once
    dsimp only
    repeat' first
      | exact nil
      | refine q1if (P := fun x : Id (Array (CompoundCRS α)) => G (Id.run x)) (fun _ => ?_) (fun _ => ?_)
      | exact last _ _

end ProjModel.Q1Frames
