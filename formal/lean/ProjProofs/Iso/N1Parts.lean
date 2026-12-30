import ProjProofs.LemmasC
import ProjProofs.Iso.M2Database
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the CRSs of the registry, and the CRSs they are made of -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Parts

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

/-- What is known of the value of a computation when it does not fail. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

theorem Ok.bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Ok P (k v)) : Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

theorem Ok.pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

theorem Ok.ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Ok P x) (h2 : ¬ c → Ok P y) :
    Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

/-- A loop that keeps `P` and never stops early. -/
def Stays {σ : Type} (P : σ → Prop) (t : ForInStep σ) : Prop := ∃ s, t = .yield s ∧ P s

theorem Ok.loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Ok (Stays P) (f x s)) : Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  obtain ⟨s', rfl, h⟩ := step _ (Array.getElem_mem hi) s hs t ht
  exact h

theorem Ok.next {ε σ : Type} {P : σ → Prop} {s : σ} (h : P s) : Ok (Stays P) (Pure.pure (ForInStep.yield s) : Except ε _) :=
  Ok.pure ⟨s, rfl, h⟩

variable {α : Type} [Num α]

theorem mapError_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- An identification that carries a name, and as its only identifier the authority and the code asked for when neither is empty. -/
def Wears (i : Identified α) (f : AuthorityFactory α) (code name : String) (deprecated : Cell α) : Prop :=
  i.name = name ∧ i.deprecated = deprecated.flag ∧ (f.authority ≠ "" → code ≠ "" → i.identifiers = #[Identifier.new (α := α) f.authority code])

theorem wears {f : AuthorityFactory α} {code name remarks table : String} {deprecated : Cell α} {i : Identified α}
    (h : f.properties code name deprecated remarks table = .ok i) : Wears i f code name deprecated := by
  obtain ⟨a, b, _, _, c⟩ := M2.properties_spec f code name remarks table deprecated i h
  exact ⟨a, b, c⟩

/-- The identification of a geodetic CRS, whatever its kind. -/
def ident : GeodeticCRS α → Identified α
  | .Geographic g => g.identified
  | .Geocentric g => g.identified
  | .Spherical g => g.identified

/-- A geodetic CRS that a row without a text definition says: the datum or the ensemble the row names, exactly one of the two, and a coordinate
system of the kind that the type of the row asks for. -/
def GeodeticOf (f : AuthorityFactory α) (code : String) (row : Array (Cell α)) (c : GeodeticCRS α) : Prop :=
  Wears (ident c) f code (Rs.idx row 0).text (Rs.idx row 7)
    ∧ ((∃ d, c.datum = some d ∧ c.datum_ensemble = none
        ∧ (f.child (Rs.idx row 4).text).geodetic_datum (Rs.idx row 5).text .Keep = .ok (.Datum d))
      ∨ (∃ e, c.datum = none ∧ c.datum_ensemble = some e
        ∧ (f.child (Rs.idx row 4).text).geodetic_datum (Rs.idx row 5).text .Keep = .ok (.Ensemble e)))
    ∧ match c with
      | .Geographic g => ((Rs.idx row 1).text = "geographic 2D" ∨ (Rs.idx row 1).text = "geographic 3D")
          ∧ (f.child (Rs.idx row 2).text).create_coordinate_system (Rs.idx row 3).text = .ok (.Ellipsoidal g.coordinate_system)
      | .Geocentric g => (Rs.idx row 1).text = "geocentric"
          ∧ (f.child (Rs.idx row 2).text).create_coordinate_system (Rs.idx row 3).text = .ok (.Cartesian g.coordinate_system)
      | .Spherical g => (Rs.idx row 1).text = "other"
          ∧ (f.child (Rs.idx row 2).text).create_coordinate_system (Rs.idx row 3).text = .ok (.Spherical g.coordinate_system)

theorem geodetic_crs_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : AuthorityFactory α) (code : String) (filter : GeodeticFilter) :
    Ok (fun c => ∃ sql row, f.one sql code = .ok row ∧ ((Rs.idx row 6).empty = true → GeodeticOf f code row c)
        ∧ ((Rs.idx row 6).empty = false → (r ()).part1.iso19111_factory_AuthorityFactory_geodetic_crs_from_text f code (Rs.idx row 6).text
          (Rs.idx row 0).text (Rs.idx row 7) (Rs.idx row 8).text = .ok c))
      (AuthorityFactory.geodetic_crs.once r f code filter) := by
  unfold AuthorityFactory.geodetic_crs.once
  extract_lets sql t0 t1 sql' rest
  have rest_ok : ∀ u sql, Ok (fun c => ∃ sql row, f.one sql code = .ok row ∧ ((Rs.idx row 6).empty = true → GeodeticOf f code row c)
        ∧ ((Rs.idx row 6).empty = false → (r ()).part1.iso19111_factory_AuthorityFactory_geodetic_crs_from_text f code (Rs.idx row 6).text
          (Rs.idx row 0).text (Rs.idx row 7) (Rs.idx row 8).text = .ok c)) (rest u sql) := by
    intro u sql
    dsimp only [rest]
    refine Ok.bind (fun row hr => ?_)
    have hr := mapError_ok hr
    refine Ok.ite (fun n => ?_) (fun n => ?_)
    · exact fun c hc => ⟨sql, row, hr, fun e => absurd e n, fun _ => hc⟩
    have n : (Rs.idx row 6).empty = true := by simpa using n
    refine Ok.bind (fun cs hcs => Ok.bind (fun d hd => ?_))
    have done : ∀ c, GeodeticOf f code row c → ∃ sql row, f.one sql code = .ok row ∧ ((Rs.idx row 6).empty = true → GeodeticOf f code row c)
        ∧ ((Rs.idx row 6).empty = false → (r ()).part1.iso19111_factory_AuthorityFactory_geodetic_crs_from_text f code (Rs.idx row 6).text
          (Rs.idx row 0).text (Rs.idx row 7) (Rs.idx row 8).text = .ok c) :=
      fun c g => ⟨sql, row, hr, fun _ => g, fun e => absurd n (by simp [e])⟩
    cases d with
    | Datum d =>
      refine Ok.bind (fun i hi => ?_)
      have w := wears hi
      split
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inl ⟨d, rfl, rfl, hd⟩, Or.inl e1, hcs⟩)
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inl ⟨d, rfl, rfl, hd⟩, Or.inr e1, hcs⟩)
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inl ⟨d, rfl, rfl, hd⟩, e1, hcs⟩)
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inl ⟨d, rfl, rfl, hd⟩, e1, hcs⟩)
      · intro v hv; cases hv
    | Ensemble d =>
      refine Ok.bind (fun i hi => ?_)
      have w := wears hi
      split
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inr ⟨d, rfl, rfl, hd⟩, Or.inl e1, hcs⟩)
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inr ⟨d, rfl, rfl, hd⟩, Or.inr e1, hcs⟩)
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inr ⟨d, rfl, rfl, hd⟩, e1, hcs⟩)
      · rename_i e; obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact Ok.pure (done _ ⟨w, Or.inr ⟨d, rfl, rfl, hd⟩, e1, hcs⟩)
      · intro v hv; cases hv
  exact Ok.ite (fun _ => rest_ok () _) (fun _ => rest_ok () _)

/-- A geodetic CRS of the registry is the one its row says: its name, the code asked for, the datum or the ensemble named, and a coordinate
system of the kind its type asks for (any other pair is refused). When the row has a text definition, it is the CRS read from that text. -/
theorem n1_geodetic_crs (f : AuthorityFactory α) (code : String) (filter : GeodeticFilter) :
    Ok (fun c => ∃ sql row, f.one sql code = .ok row ∧ ((Rs.idx row 6).empty = true → GeodeticOf f code row c)
        ∧ ((Rs.idx row 6).empty = false → AuthorityFactory.geodetic_crs_from_text.once (Gen.crs.ignf_definition.deep 999999) f code (Rs.idx row 6).text
          (Rs.idx row 0).text (Rs.idx row 7) (Rs.idx row 8).text = .ok c)) (f.geodetic_crs code filter) :=
  geodetic_crs_once (Gen.crs.ignf_definition.deep (999999 + 1)) f code filter

/-- A projected CRS of the registry: its name, the code asked for, a Cartesian coordinate system (any other is refused), and the base CRS and
the conversion its row names; a conversion without a name takes the one of the CRS. A row with a text definition is refused here. -/
theorem n1_create_projected_crs_from_columns (f : AuthorityFactory α) (code : String) :
    Ok (fun c : ProjectedCRS α => ∃ sql row, f.one sql code = .ok row ∧ Wears c.identified f code (Rs.idx row 0).text (Rs.idx row 8)
      ∧ (Rs.idx row 7).empty = true
      ∧ (f.child (Rs.idx row 1).text).create_coordinate_system (Rs.idx row 2).text = .ok (.Cartesian c.coordinate_system)
      ∧ AuthorityFactory.create_geodetic_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 3).text) (Rs.idx row 4).text = .ok c.base
      ∧ ∃ conversion, AuthorityFactory.create_conversion.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 5).text) (Rs.idx row 6).text = .ok conversion
        ∧ c.conversion.method = conversion.method ∧ c.conversion.parameters = conversion.parameters
        ∧ c.conversion.identified.name = if conversion.name = "unnamed" then (Rs.idx row 0).text else conversion.name)
      (f.create_projected_crs_from_columns code) := by
  change Ok _ (AuthorityFactory.create_projected_crs_from_columns.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code)
  unfold AuthorityFactory.create_projected_crs_from_columns.once
  refine Ok.bind (fun row hr => ?_)
  have hr := mapError_ok hr
  refine Ok.ite (fun n => fun v hv => by cases hv) (fun n => Ok.bind (fun cs hcs => ?_))
  dsimp only
  split
  swap
  · intro v hv; cases hv
  refine Ok.bind (fun base hb => Ok.bind (fun conversion hc => ?_))
  refine Ok.ite (fun u => ?_) (fun u => ?_)
  · exact Ok.bind (fun i hi => Ok.pure ⟨_, row, hr, wears hi, by simpa using n, hcs, hb, conversion, hc, rfl, rfl, by rw [ite_eq_left u]⟩)
  · exact Ok.bind (fun i hi => Ok.pure ⟨_, row, hr, wears hi, by simpa using n, hcs, hb, conversion, hc, rfl, rfl, by rw [ite_eq_right u]; rfl⟩)

/-- A derived projected CRS of the registry: its name, the code asked for, and the coordinate system, the base CRS and the conversion that its
row names. A row with a text definition is refused here. -/
theorem n1_create_derived_projected_crs_from_columns (f : AuthorityFactory α) (code : String) :
    Ok (fun c : DerivedProjectedCRS α => ∃ sql row, f.one sql code = .ok row ∧ Wears c.identified f code (Rs.idx row 0).text (Rs.idx row 8)
      ∧ (Rs.idx row 7).empty = true
      ∧ (f.child (Rs.idx row 1).text).create_coordinate_system (Rs.idx row 2).text = .ok c.coordinate_system
      ∧ AuthorityFactory.create_projected_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 3).text) (Rs.idx row 4).text = .ok c.base
      ∧ AuthorityFactory.create_conversion.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 5).text) (Rs.idx row 6).text = .ok c.conversion)
      (f.create_derived_projected_crs_from_columns code) := by
  change Ok _ (AuthorityFactory.create_derived_projected_crs_from_columns.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code)
  unfold AuthorityFactory.create_derived_projected_crs_from_columns.once
  refine Ok.bind (fun row hr => ?_)
  have hr := mapError_ok hr
  refine Ok.ite (fun n => fun v hv => by cases hv) (fun n => Ok.bind (fun cs hcs => ?_))
  exact Ok.bind (fun base hb => Ok.bind (fun conversion hc => Ok.bind (fun i hi =>
    Ok.pure ⟨_, row, hr, wears hi, by simpa using n, hcs, hb, hc⟩)))

theorem components_of {name : String} {l : Array (Crs α)} {c : CompoundCRS α} (h : CompoundCRS.create name l = .ok c) : c.components = l := by
  unfold CompoundCRS.create at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · cases h; rfl

/-- A compound CRS of the registry: its name, the code asked for, and two components, the CRS its row names as horizontal, then the vertical
one, in that order. -/
theorem n1_create_compound_crs (f : AuthorityFactory α) (code : String) :
    Ok (fun c : CompoundCRS α => ∃ sql row horizontal vertical, f.one sql code = .ok row ∧ Wears c.identified f code (Rs.idx row 0).text (Rs.idx row 5)
      ∧ AuthorityFactory.create_coordinate_reference_system.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 1).text) (Rs.idx row 2).text = .ok horizontal
      ∧ (f.child (Rs.idx row 3).text).create_vertical_crs (Rs.idx row 4).text = .ok vertical
      ∧ c.components = #[horizontal, .Vertical vertical])
      (f.create_compound_crs code) := by
  change Ok _ (AuthorityFactory.create_compound_crs.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code)
  unfold AuthorityFactory.create_compound_crs.once
  refine Ok.bind (fun row hr => ?_)
  have hr := mapError_ok hr
  exact Ok.bind (fun h hh => Ok.bind (fun v hv => Ok.bind (fun made hm => Ok.bind (fun i hi =>
    Ok.pure ⟨_, row, h, v, hr, wears hi, hh, hv, (show made.components = _ from components_of hm)⟩))))

/-- What `create_coordinate_reference_system` answers under a code is of the kind that the registry gives to it. -/
def KindOf (kind : String) (c : Crs α) : Prop :=
  match c with
  | .Vertical _ => kind = "vertical"
  | .Projected _ => kind = "projected"
  | .DerivedProjected _ => kind = "derived projected"
  | .Engineering _ => kind = "engineering"
  | .Compound _ => kind = "compound"
  | .Geographic _ | .Geodetic _ => kind = "geographic 2D" ∨ kind = "geographic 3D" ∨ kind = "geocentric" ∨ kind = "other"
  | _ => False

/-- A CRS of an authority other than OGC is of the kind that the registry gives to its code: a code of a vertical CRS never gives a projected
one, and a kind the crate does not know is refused. -/
theorem n1_create_coordinate_reference_system (f : AuthorityFactory α) (code : String) (h : f.authority ≠ "OGC") :
    Ok (fun c => ∃ sql row, f.one sql code = .ok row ∧ KindOf (Rs.idx row 0).text c) (f.create_coordinate_reference_system code) := by
  unfold AuthorityFactory.create_coordinate_reference_system AuthorityFactory.create_coordinate_reference_system.once
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  dsimp only
  refine Ok.ite (fun e => absurd e.1 h) (fun _ => Ok.ite (fun e => absurd e h) (fun _ => ?_))
  refine Ok.bind (fun row hr => ?_)
  have hr := mapError_ok hr
  have geo : ∀ g : GeodeticCRS α, ((Rs.idx row 0).text = "geographic 2D" ∨ (Rs.idx row 0).text = "geographic 3D" ∨ (Rs.idx row 0).text = "geocentric"
      ∨ (Rs.idx row 0).text = "other") → KindOf (Rs.idx row 0).text (Crs.from_GeodeticCRS g) := by
    intro g k
    cases g <;> exact k
  split
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, geo g (Or.inl e)⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, geo g (Or.inr (Or.inl e))⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, geo g (Or.inr (Or.inr (Or.inl e)))⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, geo g (Or.inr (Or.inr (Or.inr e)))⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, e⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, e⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, e⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, e⟩)
  · rename_i e; exact Ok.bind (fun g _ => Ok.pure ⟨_, row, hr, e⟩)
  · intro v hv; cases hv

/-- A geographic CRS by its code is one: a geocentric or a spherical CRS under that code is an error that names the code. -/
theorem n1_create_geographic_crs (f : AuthorityFactory α) (code : String) (c : GeographicCRS α) (h : f.create_geographic_crs code = .ok c) :
    AuthorityFactory.geodetic_crs.once (Gen.crs.ignf_definition.deep 999999) f code .GeographicOnly = .ok (.Geographic c) := by
  change AuthorityFactory.create_geographic_crs.once (Gen.crs.ignf_definition.deep (999999 + 1)) f code = .ok c at h
  unfold AuthorityFactory.create_geographic_crs.once at h
  obtain ⟨g, hg, h⟩ := LotC.bind_eq_ok h
  cases g with
  | Geographic d => cases h; exact hg
  | Geocentric d => cases h
  | Spherical d => cases h

/-- What a search of geodetic CRSs gives back: the CRSs its rows name, in order; one that cannot be built is left out, and nothing else is. -/
theorem n1_collect_geodetic_crs (f : AuthorityFactory α) (sql : String) (params : Array String) :
    Ok (fun l : Array (GeodeticCRS α) => ∃ rows, f.db.query sql params = .ok rows
      ∧ l = rows.filterMap fun row => (AuthorityFactory.create_geodetic_crs.once (Gen.crs.ignf_definition.deep 999999)
          (f.child (Rs.idx row 0).text) (Rs.idx row 1).text).toOption) (f.collect_geodetic_crs sql params) := by
  change Ok _ (AuthorityFactory.collect_geodetic_crs.once (Gen.crs.ignf_definition.deep (999999 + 1)) f sql params)
  unfold AuthorityFactory.collect_geodetic_crs.once
  refine Ok.bind (fun rows hq => Ok.bind (fun l hl => Ok.pure ⟨rows, hq, ?_⟩))
  apply Array.toList_inj.mp
  rw [Array.toList_filterMap]
  refine LotC.array_inv_e _ _ _ _ (fun k (s : Array (GeodeticCRS α)) => s.toList = (rows.toList.take k).filterMap
      fun row => (AuthorityFactory.create_geodetic_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 0).text) (Rs.idx row 1).text).toOption)
    (fun s => s.toList = rows.toList.filterMap
      fun row => (AuthorityFactory.create_geodetic_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 0).text) (Rs.idx row 1).text).toOption)
    rfl (fun s h => ?_) ?_ hl
  · rwa [List.take_of_length_le (by simp)] at h
  · intro i hi s t hs ht
    have tk : rows.toList.take (i + 1) = rows.toList.take i ++ [rows[i]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
    generalize rows[i] = row at ht tk
    change (match AuthorityFactory.create_geodetic_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 0).text) (Rs.idx row 1).text with
      | .ok crs => _ | _ => _) = _ at ht
    split at ht
    · rename_i c e
      cases ht
      dsimp only
      rw [tk, List.filterMap_append, Array.toList_push, hs]
      simp [e, Except.toOption]
    · rename_i n
      cases ht
      dsimp only
      rw [tk, List.filterMap_append, hs]
      cases e : AuthorityFactory.create_geodetic_crs.once (Gen.crs.ignf_definition.deep 999999) (f.child (Rs.idx row 0).text) (Rs.idx row 1).text with
      | ok c => exact absurd e (n c)
      | error m => simp [e, Except.toOption]

end ProjModel.N1Parts
