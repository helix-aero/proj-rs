import ProjProofs.LemmasC
import ProjProofs.Iso.ChoiceBound
import ProjProofs.Iso.M5Bound
import ProjModel.Gen.crs.s15

/-! # `iso19111::bound`: where the transformation of a bound CRS comes from, and what the CRS keeps -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.bound

open LotC ProjModel.Gen.iso19111.model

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

/-- `b` is `crs` with a hub and the only candidate from `src` to that hub that can be written as `+towgs84`. -/
def Hubbed (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α) (authority : String)
    (src hub b : Crs α) : Prop :=
  ∃ ops t, (r ()).part0.iso19111_bound_candidate_operations db src hub authority
      ((r ()).part0.iso19111_bound_geodetic_extent crs db) = .ok ops ∧
    ops.toList.filterMap (usable crs) = [t] ∧ b = bind' crs hub t

theorem hubbed {r : Unit → Gen.crs.ignf_definition.Cycle α} {crs : Crs α} {db : factory.DatabaseContext α} {authority : String}
    {src hub : Crs α} {P : Option (Crs α) → Prop} (n : P none) (h : ∀ b, Hubbed r crs db authority src hub b → P (some b)) :
    Post P ((r ()).part0.iso19111_bound_candidate_operations db src hub authority
      ((r ()).part0.iso19111_bound_geodetic_extent crs db) >>= fun ops =>
        pure (Option.map (fun t => bind' (α := α) crs hub t) (single_towgs84_candidate (α := α) crs ops))) := by
  refine post_bind fun ops e => post_pure ?_
  have s := single_towgs84_spec crs ops
  cases q : single_towgs84_candidate crs ops with
  | none => exact n
  | some t =>
    refine h _ ⟨ops, t, e, ?_, rfl⟩
    rw [q] at s
    split at s
    · rename_i t' e'; cases s; exact e'
    · cases s

/-- The two ways to bind a horizontal CRS: from a geocentric CRS to EPSG:4978, or from the geographic CRS under it to EPSG:4326. -/
def Horizontal (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α) (authority : String)
    (b : Crs α) : Prop :=
  ((∃ g, crs = .Geodetic (.Geocentric g)) ∧ Hubbed r crs db authority crs (.Geodetic GeodeticCRS.epsg_4978) b) ∨
    ∃ g, extract_geographic crs = some g ∧ Hubbed r crs db authority (.Geographic g) (.Geographic GeographicCRS.epsg_4326) b

/-- **A horizontal CRS is bound to WGS 84 only by the one transformation that leaves no choice.** The answer keeps the CRS as its
base; the hub is EPSG:4978 for a geocentric CRS, and EPSG:4326 otherwise, reached from the geographic CRS under the given one; the
transformation is the only candidate between them, in the area of the CRS, that can be written as `+towgs84`. -/
theorem n2_horizontal_bound (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α)
    (authority : String) (b : Crs α) (h : horizontal_bound.once r crs db authority = .ok (some b)) :
    Horizontal r crs db authority b := by
  refine (?_ : Post (fun o => ∀ b, o = some b → Horizontal r crs db authority b) _) _ h b rfl
  unfold horizontal_bound.once
  split
  · refine post_ite (fun _ => post_pure fun _ e => by cases e) (fun _ => ?_)
    exact hubbed (fun _ e => by cases e) (fun b hb b' e => Or.inl ⟨⟨_, rfl⟩, Option.some.inj e ▸ hb⟩)
  · dsimp only
    cases q : extract_geographic crs with
    | none => exact post_pure fun _ e => by cases e
    | some g =>
      refine post_ite (fun _ => post_pure fun _ e => by cases e) (fun _ => ?_)
      exact hubbed (fun _ e => by cases e) (fun b hb b' e => Or.inr ⟨g, q, Option.some.inj e ▸ hb⟩)

/-- The transformation a candidate gives, its grids under the names of PROJ, when it is one and the registry knows them all. -/
def known (db : factory.DatabaseContext α) (o : CoordinateOperation α) : Option (Transformation α) :=
  match o with
  | .Transformation t => (Transformation.with_proj_grid_names t db).toOption.filter fun t' => (Transformation.grids_known t' db).toOption.getD false
  | _ => none

/-- A vertical CRS is bound to WGS 84 only by the one transformation, among the candidates from EPSG:4979, whose grids the registry
knows; that transformation has the PROJ names of its grids, and the CRS is kept as the base. -/
theorem n2_vertical_bound (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α)
    (authority : String) (b : Crs α) (h : vertical_bound.once r crs db authority = .ok (some b)) :
    ∃ ops t, (r ()).part0.iso19111_bound_candidate_operations db (.Geographic GeographicCRS.epsg_4979) crs authority
        (bound_extent crs) = .ok ops ∧ ops.toList.filterMap (known db) = [t] ∧ b = bind' crs (.Geographic GeographicCRS.epsg_4979) t := by
  unfold vertical_bound.once at h
  extract_lets hub start at h
  obtain ⟨ops, e, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, c⟩, hs, h⟩ := bind_eq_ok h
  rw [← Array.forIn_toList] at hs
  have q : (o = some none) ∨ (o = none ∧ c.toList = ops.toList.filterMap (known db)) := by
    refine list_inv_e ops.toList _ (o, c) _ (fun i s => s.1 = none ∧ s.2.toList = (ops.toList.take i).filterMap (known db))
      (fun s => s.1 = some none ∨ (s.1 = none ∧ s.2.toList = ops.toList.filterMap (known db))) ⟨rfl, rfl⟩ ?_ ?_ hs
    · rintro ⟨o, c⟩ ⟨h1, h2⟩
      rw [List.take_length] at h2; exact Or.inr ⟨h1, h2⟩
    · rintro i hi ⟨o, c⟩ t ⟨h1, h2⟩ e
      dsimp only at h1 h2
      have grow : ∀ x : Option (Transformation α), known db ops.toList[i] = x →
          (ops.toList.take (i + 1)).filterMap (known db) = c.toList ++ x.toList := by
        intro x hx
        rw [List.take_succ_eq_append_getElem hi, List.filterMap_append, h2]
        congr 1
        simp only [List.filterMap_cons, List.filterMap_nil, hx]
        cases x <;> rfl
      cases k : ops.toList[i] with
      | Transformation t0 =>
        rw [k] at e grow
        obtain ⟨t1, e1, e⟩ := bind_eq_ok e
        obtain ⟨g, e2, e⟩ := bind_eq_ok e
        have kn : known db (.Transformation t0) = if g = true then some t1 else none := by
          unfold known
          simp only [e1, Except.toOption, Option.filter, e2, Option.getD]
        by_cases hg : g = true
        · rw [ite_eq_right (not_not.mpr hg)] at e
          rw [ite_eq_left hg] at kn
          cases c with
          | some c => cases e; exact Or.inl rfl
          | none => cases e; exact ⟨rfl, (grow _ kn).symm⟩
        · rw [ite_eq_left hg] at e
          rw [ite_eq_right hg] at kn
          cases e; exact ⟨rfl, by rw [grow _ kn]; simp⟩
      | _ => 
        rw [k] at e grow
        cases e; exact ⟨rfl, by rw [grow none rfl]; simp⟩
  rcases q with rfl | ⟨rfl, q⟩
  · cases h
  · cases c with
    | none => cases h
    | some t => cases h; exact ⟨ops, t, e, q.symm, rfl⟩

/-- The area the search uses is one that the CRS declares, or, when it declares none, the first one the registry gives for its
identifier. -/
theorem n2_geodetic_extent (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α)
    (d : ObjectDomain α) (h : geodetic_extent.once r crs db = some d) :
    d ∈ crs.domains ∨ (crs.domains.isEmpty = true ∧ ∃ l, (r ()).part0.iso19111_bound_resolved_domains crs db = some l ∧ l[0]? = some d) := by
  unfold geodetic_extent.once at h
  by_cases e : crs.domains.isEmpty = true
  · rw [ite_eq_left e] at h
    obtain ⟨l, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Or.inr ⟨e, l, h1, h2⟩
  · rw [ite_eq_right e] at h
    exact Or.inl (m5_bound_extent_mem crs d h)

/-- `resolved_domains`: the areas of the CRS that the registry of its first identifier has under that code. -/
theorem n2_resolved_domains (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α)
    (l : Array (ObjectDomain α)) (h : resolved_domains.once r crs db = some l) :
    ∃ i c, crs.identifiers[0]? = some i ∧ (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system
        (factory.AuthorityFactory.create (α := α) db i.code_space) i.code = .ok c ∧ l = c.domains := by
  unfold resolved_domains.once at h
  obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c, h2, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨i, c, h1, ?_, rfl⟩
  revert h2
  cases e : (r ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system
      (factory.AuthorityFactory.create (α := α) db i.code_space) i.code with
  | error x => intro h2; have h2 := (congrArg Except.toOption e).symm.trans h2; cases h2
  | ok y => intro h2; have h2 := (congrArg Except.toOption e).symm.trans h2; cases h2; rfl

theorem create_components (n : String) (l : Array (Crs α)) (k : CompoundCRS α) (h : CompoundCRS.create n l = .ok k) : k.components = l := by
  refine (?_ : Post (fun k => k.components = l) _) k h
  unfold CompoundCRS.create
  refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
  refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
  refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
  exact post_pure rfl

/-- `compound_bound`: an answer is a compound of two components again, each one the bound form of the component at its place, with the
identifiers and the deprecation of the CRS given; it is made only when one of the two changed. -/
theorem n2_compound_bound (r : Unit → Gen.crs.ignf_definition.Cycle α) (c : CompoundCRS α) (db : factory.DatabaseContext α) (b : Crs α)
    (h : compound_bound.once r c db = .ok (some b)) :
    ∃ c0 c1 k, c.components' = #[c0, c1] ∧ b = .Compound k ∧
      k.components' = #[(r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c0 db,
        (r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c1 db] ∧
      k.identified.identifiers = c.identified.identifiers ∧ k.identified.deprecated = c.identified.deprecated ∧
      ¬ (((r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c0 db).is_equivalent_to c0 = true ∧
        ((r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c1 db).is_equivalent_to c1 = true) := by
  unfold compound_bound.once at h
  dsimp only at h
  generalize c.components' = l at h ⊢
  by_cases n : Int.ofNat l.size ≠ 2
  · rw [ite_eq_left n] at h; cases h
  rw [ite_eq_right n] at h
  obtain ⟨l⟩ := l
  obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, l = [c0, c1] := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at n
    · exact ⟨a, b, rfl⟩
    · omega
  change (if ((r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c0 db).is_equivalent_to c0 = true ∧
      ((r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c1 db).is_equivalent_to c1 = true then
      (pure none : Except FactoryError (Option (Crs α))) else _) = _ at h
  by_cases ne : ((r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c0 db).is_equivalent_to c0 = true ∧
      ((r ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible c1 db).is_equivalent_to c1 = true
  · rw [ite_eq_left ne] at h; cases h
  rw [ite_eq_right ne] at h
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  cases h
  exact ⟨c0, c1, _, rfl, rfl, create_components c.name _ k hk, rfl, rfl, ne⟩

/-- What `bound_to_wgs84` may make of a CRS: nothing of a CRS already bound, or with several areas that have no link; else a compound of
bound components, a vertical CRS bound to EPSG:4979 or a horizontal CRS bound to EPSG:4326 or EPSG:4978, with the candidates of one of the
authorities that the database allows from the authority of the CRS to EPSG. -/
theorem n2_bound_to_wgs84 (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α) (o : Option (Crs α))
    (h : Crs.bound_to_wgs84.once r crs db = .ok o) :
    (∀ c, crs = .Bound c → o = none) ∧
      (∀ b, o = some b →
        (∃ c, crs = .Compound c ∧ (r ()).part0.iso19111_bound_compound_bound c db = .ok (some b)) ∨
        (several_unrelated_domains crs = false ∧ ∃ l authority,
          factory.candidate_authorities db "" (((crs.identifiers[0]?).map fun i => i.code_space).getD "") "EPSG" = .ok l ∧ authority ∈ l ∧
          ((∃ v, crs = .Vertical v ∧ (r ()).part0.iso19111_bound_vertical_bound crs db authority = .ok (some b)) ∨
            ((∀ v, crs ≠ .Vertical v) ∧ (r ()).part0.iso19111_bound_horizontal_bound crs db authority = .ok (some b))))) := by
  unfold Crs.bound_to_wgs84.once at h
  have loop : ∀ (l : List String) (g : String → Except FactoryError (Option (Crs α))) (b : Crs α),
      ((forIn l ((none : Option (Option (Crs α))), ()) fun allowed _ =>
          match g allowed with
          | .ok (some v) => (pure (ForInStep.done (some (some v), ())) : Except FactoryError _)
          | _ => pure (ForInStep.yield (none, ()))) >>= fun s => match s.1 with
        | some r => pure r
        | none => pure none) = Except.ok (some b) → ∃ a ∈ l, g a = .ok (some b) := by
    intro l g b
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      intro h
      rw [List.forIn_cons] at h
      rcases k : g a with e | _ | v
      · rw [k] at h; obtain ⟨x, hx, e⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
      · rw [k] at h; obtain ⟨x, hx, e⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
      · rw [k] at h; cases h; exact ⟨a, List.mem_cons_self .., k⟩
  have fin : ∀ (g : String → Except FactoryError (Option (Crs α))) (b : Crs α), o = some b →
      (if several_unrelated_domains crs = true then pure none else
        factory.candidate_authorities db "" (((crs.identifiers[0]?).map fun i => i.code_space).getD "") "EPSG" >>= fun t =>
          (forIn t ((none : Option (Option (Crs α))), ()) fun allowed _ =>
            match g allowed with
            | .ok (some v) => (pure (ForInStep.done (some (some v), ())) : Except FactoryError _)
            | _ => pure (ForInStep.yield (none, ()))) >>= fun s => match s.1 with
          | some r => pure r
          | none => pure none) = Except.ok o →
      several_unrelated_domains crs = false ∧ ∃ l a,
        factory.candidate_authorities db "" (((crs.identifiers[0]?).map fun i => i.code_space).getD "") "EPSG" = .ok l ∧ a ∈ l ∧ g a = .ok (some b) := by
    intro g b e h
    subst e
    by_cases s : several_unrelated_domains crs = true
    · rw [ite_eq_left s] at h; cases h
    · rw [ite_eq_right s] at h
      refine ⟨by simpa using s, ?_⟩
      rcases k : factory.candidate_authorities db "" (((crs.identifiers[0]?).map fun i => i.code_space).getD "") "EPSG" with x | l
      · rw [k] at h; cases h
      · rw [k] at h
        obtain ⟨a, ha, e⟩ := loop l.toList g b (by rw [Array.forIn_toList]; exact h)
        exact ⟨l, a, k, Array.mem_toList_iff.mp ha, e⟩
  cases crs with
  | Compound c =>
    have h : (r ()).part0.iso19111_bound_compound_bound c db = .ok o := h
    exact ⟨fun _ e => (by cases e), fun b e => Or.inl ⟨c, rfl, by rw [h, e]⟩⟩
  | Bound c => cases h; exact ⟨fun _ _ => rfl, fun _ e => (by cases e)⟩
  | Vertical v =>
    refine ⟨fun _ e => (by cases e), fun b e => Or.inr ?_⟩
    dsimp only at h
    rw [ite_eq_right (by decide)] at h
    obtain ⟨s, l, a, hl, ha, k⟩ := fin (fun a => (r ()).part0.iso19111_bound_vertical_bound (.Vertical v) db a) b e (by
      refine Eq.trans ?_ h
      split
      · rfl
      · refine congrArg₂ _ rfl (funext fun t => ?_)
        refine congrArg₂ _ (congrArg _ (funext fun a => funext fun s => ?_))
          (funext fun s => by rcases s with ⟨_ | _, _⟩ <;> rfl)
        split
        · next k => rw [k]
        · next k => split
                    · next m => exact absurd m (k _)
                    · rfl)
    exact ⟨s, l, a, hl, ha, Or.inl ⟨v, rfl, k⟩⟩
  | _ =>
    refine ⟨fun _ e => (by cases e), fun b e => Or.inr ?_⟩
    dsimp only at h
    rw [ite_eq_right (by decide)] at h
    obtain ⟨s, l, a, hl, ha, k⟩ := fin (fun a => (r ()).part0.iso19111_bound_horizontal_bound _ db a) b e (by
      refine Eq.trans ?_ h
      split
      · rfl
      · refine congrArg₂ _ rfl (funext fun t => ?_)
        refine congrArg₂ _ (congrArg _ (funext fun a => funext fun s => ?_))
          (funext fun s => by rcases s with ⟨_ | _, _⟩ <;> rfl)
        split
        · next k => rw [k]
        · next k => split
                    · next m => exact absurd m (k _)
                    · rfl)
    exact ⟨s, l, a, hl, ha, Or.inr ⟨fun _ e => (by cases e), k⟩⟩

/-- `create_bound_crs_to_wgs84_if_possible` gives the bound CRS when there is one, and the CRS as it was otherwise, a failure included. -/
theorem n2_create_bound_if_possible (r : Unit → Gen.crs.ignf_definition.Cycle α) (crs : Crs α) (db : factory.DatabaseContext α) :
    (∀ b, (r ()).part2.iso19111_model_Crs_bound_to_wgs84 crs db = .ok (some b) → Crs.create_bound_crs_to_wgs84_if_possible.once r crs db = b) ∧
      ((∀ b, (r ()).part2.iso19111_model_Crs_bound_to_wgs84 crs db ≠ .ok (some b)) → Crs.create_bound_crs_to_wgs84_if_possible.once r crs db = crs) := by
  unfold Crs.create_bound_crs_to_wgs84_if_possible.once
  generalize (r ()).part2.iso19111_model_Crs_bound_to_wgs84 crs db = q
  rcases q with e | _ | b
  · exact ⟨fun _ h => (by cases h), fun _ => rfl⟩
  · exact ⟨fun _ h => (by cases h), fun _ => rfl⟩
  · exact ⟨fun _ h => (by cases h; rfl), fun h => absurd rfl (h b)⟩

end ProjModel.Gen.iso19111.bound
