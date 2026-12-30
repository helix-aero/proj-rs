import ProjProofs.Iso.M2Writer
import ProjModel.Gen.iso19111.json.s16

/-! # What a user text names: each part of the answer is the one the text asks the database for -/

namespace ProjModel.N5JsonUser

open ProjModel Gen.iso19111 Gen.iso19111.json Gen.iso19111.model Gen.iso19111.insert.M2

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α
local notation "Obj" => Gen.iso19111.factory.AuthorityObject α
/-- The functions of the same recursive group, one level down. -/
local notation "sub" => Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()
set_option quotPrecheck false in
/-- The CRS of a code of an authority, as the database gives it. -/
local notation "crsOf" => (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system
set_option quotPrecheck false in
local notation "opOf" => (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation
local notation "at'" => factory.AuthorityFactory.create

theorem ens_self {ε β : Type} (x : Except ε β) : Ens x (fun r => x = .ok r) := fun _ e => e

theorem throw_bind {ε β γ : Type} {e : ε} {k : β → Except ε γ} {Q : γ → Prop} :
    Ens ((throw e : Except ε β) >>= k) Q := by
  intro r h; cases h

theorem ens_map {ε β γ : Type} {x : Except ε β} {f : β → γ} {Q : γ → Prop} (h : Ens x fun r => Q (f r)) :
    Ens (Except.map f x) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => cases e; exact h _ rfl

theorem idx_mem {β : Type} [Inhabited β] {l : Array β} {i : ℕ} (h : i < l.size) : Rs.idx l (Int.ofNat i) ∈ l := by
  have : Rs.idx l (Int.ofNat i) = l[i] := by simp [Rs.idx, h]
  rw [this]; exact Array.getElem_mem h

theorem ens_early {ε ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I Q : σ → Prop) (s : σ) (h0 : I s)
    (hQ : ∀ s, I s → Q s) (step : ∀ i s, I s → Ens (f i s) fun r => match r with | .yield t => I t | .done t => Q t) :
    Ens (forIn l s f) Q := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing s with
  | nil => exact Ens.pure (hQ s h0)
  | cons i l ih =>
    rw [List.forIn_cons]
    refine Ens.bind (step i s h0) ?_
    rintro (b | b) hb
    · exact Ens.pure hb
    · exact ih b hb

/-- The index kept of a filtered numbered list is one of the list. -/
theorem only_mem {β : Type} [Inhabited β] (l : Array β) (p : ℤ × β → Bool)
    (h : (Array.map (fun x : ℤ × β => x.1) (Array.filter p (Array.mapIdx (fun k x => ((k : ℤ), x)) l))).size = 1) :
    Rs.idx l (Rs.idx (Array.map (fun x : ℤ × β => x.1) (Array.filter p (Array.mapIdx (fun k x => ((k : ℤ), x)) l))) 0) ∈ l := by
  have m : ∀ i ∈ Array.map (fun x : ℤ × β => x.1) (Array.filter p (Array.mapIdx (fun k x => ((k : ℤ), x)) l)),
      ∃ k : ℕ, k < l.size ∧ i = Int.ofNat k := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hi
    obtain ⟨k, hk, e⟩ := Array.mem_iff_getElem.1 (Array.mem_filter.1 hx).1
    refine ⟨k, by simpa using hk, ?_⟩
    rw [← e]; simp
  generalize Array.map (fun x : ℤ × β => x.1) (Array.filter p (Array.mapIdx (fun k x => ((k : ℤ), x)) l)) = a at h m
  have h0 : Rs.idx a (Int.ofNat 0) ∈ a := idx_mem (by omega)
  obtain ⟨k, hk, e⟩ := m _ h0
  change Rs.idx l (Rs.idx a (Int.ofNat 0)) ∈ l
  rw [e]; exact idx_mem hk

/-- The object of a name is one of those the database finds for this name, this mode and these types. -/
theorem n5_search_object (db : Db) (name : String) (mode : factory.NameMatch) (types : Array factory.ObjectType) :
    Ens (search_object db name mode types) fun r => ∀ o, r = some o → ∃ l,
      (sub).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (at' db "") name types mode 10 = .ok l ∧ o ∈ l := by
  unfold search_object search_object.once
  refine Ens.bind (ens_self _) ?_
  intro l hl
  dsimp only
  split
  · refine Ens.pure ?_
    intro o ho
    exact ⟨l, hl, Array.mem_of_back? ho⟩
  have second : Ens (forIn #[equiv.NameComparison.Exact, equiv.NameComparison.BiggerDifferences]
      ((none, l) : Option (Option Obj) × Array Obj) fun comparison s =>
        if (Array.map (fun x : ℤ × Obj => x.1) (Array.filter (fun x => equiv.equivalent_name_with (α := α)
            (authority_object_name x.2) name comparison) (Array.mapIdx (fun k x => ((k : ℤ), x)) s.2))).size = 1 then
          (pure (ForInStep.done (some (some (Rs.idx s.2 (Rs.idx (Array.map (fun x : ℤ × Obj => x.1) (Array.filter
            (fun x => equiv.equivalent_name_with (α := α) (authority_object_name x.2) name comparison)
            (Array.mapIdx (fun k x => ((k : ℤ), x)) s.2))) 0))), (Rs.setIdx s.2 (Rs.idx (Array.map (fun x : ℤ × Obj => x.1)
            (Array.filter (fun x => equiv.equivalent_name_with (α := α) (authority_object_name x.2) name comparison)
            (Array.mapIdx (fun k x => ((k : ℤ), x)) s.2))) 0) (Rs.idx s.2 (Int.ofNat s.2.size - 1))).pop)) :
            Except FactoryError (ForInStep (Option (Option Obj) × Array Obj)))
        else pure (ForInStep.yield (none, s.2)))
      fun s => s.1 = none ∨ ∃ o ∈ l, s.1 = some (some o) := by
    refine ens_early _ _ (fun s => s = (none, l)) _ _ rfl (by rintro _ rfl; exact .inl rfl) ?_
    rintro c _ rfl
    split
    · next k => exact Ens.pure (.inr ⟨_, only_mem l _ k, rfl⟩)
    · exact Ens.pure rfl
  split
  · refine Ens.bind (P := fun s : Option (Option Obj) × Array Obj => s = (none, l) ∨ ∃ o ∈ l, s.1 = some (some o)) ?_ ?_
    · refine ens_early _ _ (fun s => s = (none, l)) _ _ rfl (fun _ h => .inl h) ?_
      rintro d _ rfl
      dsimp only
      split
      · next i hi =>
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hi
        exact Ens.pure (.inr ⟨_, idx_mem (Array.findIdx?_eq_some_iff_getElem.1 hk).1, rfl⟩)
      · exact Ens.pure rfl
    · rintro s (rfl | ⟨o, ho, hs⟩)
      · dsimp only
        refine Ens.bind second ?_
        rintro ⟨_ | x, _⟩ hx
        · exact Ens.throw
        · rcases hx with hx | ⟨o, ho, hx⟩
          · cases hx
          · cases hx
            exact Ens.pure (by rintro _ ⟨⟩; exact ⟨l, hl, ho⟩)
      · rw [hs]; exact Ens.pure (by rintro _ ⟨⟩; exact ⟨l, hl, ho⟩)
  · refine Ens.bind second ?_
    rintro ⟨_ | x, _⟩ hx
    · exact Ens.throw
    · rcases hx with hx | ⟨o, ho, hx⟩
      · cases hx
      · cases hx
        exact Ens.pure (by rintro _ ⟨⟩; exact ⟨l, hl, ho⟩)

/-- A name in a compound name is that of a CRS the search gives, never of another kind of object. -/
theorem n5_crs_of_compound_name (db : Db) (name : String) :
    Ens (crs_of_compound_name name db) fun r => ∀ c, r = some c → ∃ mode,
      (sub).part2.iso19111_json_search_object db name mode #[.Crs] = .ok (some (.Crs c)) := by
  unfold crs_of_compound_name crs_of_compound_name.once
  refine Ens.bind (P := fun r : Option (Option (Crs α)) × Unit => ∀ x, r.1 = some x → ∀ c, x = some c → ∃ mode,
      (sub).part2.iso19111_json_search_object db name mode #[.Crs] = .ok (some (.Crs c))) ?_ ?_
  · refine Ens.array _ _ _ _ (by simp) ?_
    intro mode s hs
    refine Ens.bind (ens_self _) ?_
    intro r hr
    split
    · refine Ens.pure ?_
      rintro x ⟨⟩ c ⟨⟩
      exact ⟨mode, hr⟩
    · exact Ens.pure (by simp [ForInStep.value])
  · rintro ⟨_ | x, _⟩ hr
    · exact Ens.pure (by simp)
    · exact Ens.pure (hr x rfl)

/-- The CRS of `AUTHORITY:VERSION:CODE` has the code asked for, in the authority asked for or in one of its versions. -/
theorem n5_authority_crs (db : Db) (authority version code : String) :
    Ens (authority_crs db authority version code) fun c =>
      crsOf (at' db authority) code = .ok c ∨
      (∃ a ∈ db.versioned_authorities_from_name authority, crsOf (at' db a) code = .ok c) ∨
      (∃ a, db.versioned_authority authority version = some a ∧ crsOf (at' db a) code = .ok c) := by
  unfold authority_crs authority_crs.once
  split
  · exact Ens.pure (.inl (by assumption))
  · dsimp only
    split
    · refine Ens.bind (P := fun r : Option (Crs α) × Unit => ∀ c, r.1 = some c →
          ∃ a ∈ db.versioned_authorities_from_name authority, crsOf (at' db a) code = .ok c) ?_ ?_
      · rw [← Array.forIn_toList]
        have mem : ∀ a ∈ (db.versioned_authorities_from_name authority).toList, a ∈ db.versioned_authorities_from_name authority :=
          fun a ha => Array.mem_toList_iff.1 ha
        generalize (db.versioned_authorities_from_name authority).toList = l at mem
        induction l with
        | nil => exact Ens.pure (by simp)
        | cons a l ih =>
          rw [List.forIn_cons]
          split
          · next c hc =>
            refine Ens.pure ?_
            rintro _ ⟨⟩
            exact ⟨a, mem a List.mem_cons_self, hc⟩
          · exact ih (fun b hb => mem b (List.mem_cons_of_mem _ hb))
      · rintro ⟨_ | c, _⟩ hr
        · exact throw_bind
        · exact Ens.pure (.inr (.inl (hr c rfl)))
    · split
      · next a ha => exact Ens.mono (ens_self _) (fun c hc => .inr (.inr ⟨a, ha, hc⟩))
      · exact Ens.throw

/-- `AUTHORITY:horizontal+vertical` is the compound CRS of the two codes, in this order, and none of the two is itself
compound. -/
theorem n5_implicit_compound (db : Db) (f g : factory.AuthorityFactory α) (a b : String) :
    Ens (implicit_compound db f a g b) fun r => ∃ h v, crsOf f a = .ok h ∧ crsOf g b = .ok v ∧
      (∀ c, h ≠ .Compound c) ∧ (∀ c, v ≠ .Compound c) ∧
      (sub).part2.iso19111_model_CompoundCRS_create_lax_with_database (h.name ++ " + " ++ v.name) #[h, v] (some db) = .ok r := by
  unfold implicit_compound implicit_compound.once
  have part : ∀ (f : factory.AuthorityFactory α) (a : String), Ens (do
      let t'1 ← crsOf f a
      if (match t'1 with | .Compound _ => true | _ => false) = true then
        throw (model.FactoryError.Format "unhandled CRS type: compound")
      return t'1) fun c => crsOf f a = .ok c ∧ ∀ q, c ≠ .Compound q := by
    intro f a
    refine Ens.bind (ens_self _) ?_
    intro c hc
    split
    · exact throw_bind
    · next k => exact Ens.pure ⟨hc, by rintro q rfl; exact k _ rfl⟩
  refine Ens.bind (part f a) ?_
  intro h hh
  refine Ens.bind (part g b) ?_
  intro v hv
  refine Ens.bind (ens_self _) ?_
  intro r hr
  dsimp only
  repeat' split
  all_goals first
    | exact Ens.throw
    | exact Ens.pure ⟨h, v, hh.1, hv.1, hh.2, hv.2, hr⟩

/-- The datum of a name is one the exact search gives. -/
theorem n5_datum_by_name (db : Db) (name : String) :
    Ens (datum_by_name db name) fun r => ∀ d, r = some d → ∃ l,
      (sub).part1.iso19111_factory_AuthorityFactory_create_objects_from_name (at' db "") name #[.Datum] .Exact 1 = .ok l ∧
        (.Datum d : Obj) ∈ l := by
  unfold datum_by_name datum_by_name.once
  refine Ens.bind (ens_self _) ?_
  intro l hl
  refine Ens.pure ?_
  intro d hd
  rw [Array.findSome?_eq_some_iff] at hd
  obtain ⟨p, o, q, e, h, -⟩ := hd
  refine ⟨l, hl, ?_⟩
  rw [e]
  split at h
  · cases h; simp
  · cases h

/-- `+init=epsg:` texts are always refused when the user asked for the ISO 19111 rules. -/
theorem n5_crs_from_init_text (text : String) (db : Option Db) (c : Crs α) :
    crs_from_init_text text db .Iso19111 ≠ .ok c := by
  intro h
  have : Ens (crs_from_init_text text db .Iso19111) fun _ => False := by
    unfold crs_from_init_text crs_from_init_text.once
    dsimp only
    refine Ens.any ?_; intro _
    refine Ens.any ?_; intro _
    refine Ens.any ?_; intro _
    repeat' first
      | with_reducible exact throw_bind
      | exact absurd rfl (by assumption)
      | split
  exact this _ h

/-- `urn:ogc:def:crs,crs:…,cs:…,coordinateOperation:…`: the base, the system and the conversion of the answer are those of
the three codes, and an operation that is not a conversion is refused. -/
theorem n5_crs_from_urn_derived (parts : Array String) (db : Db) :
    Ens (crs_from_urn_derived parts db) fun r =>
      let c := Rs.split (Rs.idx parts 1) (Rs.pChar ':')
      let s := Rs.split (Rs.idx parts 2) (Rs.pChar ':')
      let o := Rs.split (Rs.idx parts 3) (Rs.pChar ':')
      c.size = 4 ∧ s.size = 4 ∧ o.size = 4 ∧ ∃ base cs conversion name,
        crsOf (at' db (Rs.idx c 1)) (Rs.idx c 3) = .ok base ∧
        (at' db (Rs.idx s 1)).create_coordinate_system (Rs.idx s 3) = .ok cs ∧
        opOf (at' db (Rs.idx o 1)) (Rs.idx o 3) .Proj = .ok (.Conversion conversion) ∧
        ((∃ g k, cs = .Cartesian k ∧ (base = .Geographic g ∨ base = .Geodetic (.Geographic g)) ∧
            r = .Projected (ProjectedCRS.create name (.Geographic g) conversion k)) ∨
          (∃ d, niche.DerivedCRS.create name base conversion cs = .ok d ∧ r = .Derived d) ∨
          (∃ p, base = .Projected p ∧ r = .DerivedProjected (DerivedProjectedCRS.create name p conversion cs))) := by
  unfold crs_from_urn_derived crs_from_urn_derived.once
  extract_lets c s o un j1 j2 j3
  split
  · exact throw_bind
  next h1 =>
  dsimp only [j3]
  split
  · exact throw_bind
  next h2 =>
  dsimp only [j2]
  split
  · exact throw_bind
  next h3 =>
  refine Ens.bind (ens_self _) ?_
  intro base hb
  refine Ens.bind (ens_self _) ?_
  intro cs hc
  refine Ens.bind (ens_self _) ?_
  intro op ho
  have sizes : (Rs.split (Rs.idx parts 1) (Rs.pChar ':')).size = 4 ∧ (Rs.split (Rs.idx parts 2) (Rs.pChar ':')).size = 4 ∧
      (Rs.split (Rs.idx parts 3) (Rs.pChar ':')).size = 4 := by
    have key : ∀ n : ℕ, ¬ Int.ofNat n ≠ (4 : Int) → n = 4 := by
      intro n h; simp only [ne_eq, not_not, Int.ofNat_eq_natCast] at h; omega
    exact ⟨key _ h1, key _ h2, key _ h3⟩
  refine Ens.mono (P := fun r => ∃ conversion name, op = .Conversion conversion ∧
        ((∃ g k, cs = .Cartesian k ∧ (base = .Geographic g ∨ base = .Geodetic (.Geographic g)) ∧
            r = .Projected (ProjectedCRS.create name (.Geographic g) conversion k)) ∨
          (∃ d, niche.DerivedCRS.create name base conversion cs = .ok d ∧ r = .Derived d) ∨
          (∃ p, base = .Projected p ∧ r = .DerivedProjected (DerivedProjectedCRS.create name p conversion cs)))) ?_ ?_
  rotate_left
  · rintro r ⟨conversion, name, rfl, h⟩
    exact ⟨sizes.1, sizes.2.1, sizes.2.2, base, cs, conversion, name, hb, hc, ho, h⟩
  clear hb hc ho h1 h2 h3 sizes
  cases op with
  | Conversion conversion =>
    have derived : ∀ name, Ens (niche.DerivedCRS.create name base conversion cs >>= fun d => pure (Crs.Derived d)) fun r =>
        ∃ c name, CoordinateOperation.Conversion conversion = .Conversion c ∧
        ((∃ g k, cs = .Cartesian k ∧ (base = .Geographic g ∨ base = .Geodetic (.Geographic g)) ∧
            r = .Projected (ProjectedCRS.create name (.Geographic g) c k)) ∨
          (∃ d, niche.DerivedCRS.create name base c cs = .ok d ∧ r = .Derived d) ∨
          (∃ p, base = .Projected p ∧ r = .DerivedProjected (DerivedProjectedCRS.create name p c cs))) := by
      intro name
      refine Ens.bind (ens_self _) ?_
      intro d hd
      exact Ens.pure ⟨conversion, name, rfl, .inr (.inl ⟨d, hd, rfl⟩)⟩
    cases base <;> try (rename_i g; cases g)
    all_goals dsimp only
    all_goals cases cs
    all_goals dsimp only
    all_goals repeat' first
      | with_reducible exact Ens.throw
      | with_reducible exact throw_bind
      | exact derived _
      | exact Ens.pure ⟨_, _, rfl, .inl ⟨_, _, rfl, .inl rfl, rfl⟩⟩
      | exact Ens.pure ⟨_, _, rfl, .inl ⟨_, _, rfl, .inr rfl, rfl⟩⟩
      | exact Ens.pure ⟨_, _, rfl, .inr (.inr ⟨_, rfl, rfl⟩)⟩
      | split
  | _ => exact Ens.throw

/-- Two steps in a row meet: the second starts, as far as both are known, at the CRS where the first ends. -/
def n5_meet (a b : CoordinateOperation α) : Prop :=
  ∀ reached left, CoordinateOperation.target_crs a = some reached → CoordinateOperation.source_crs b = some left →
    Gen.iso19111.wkt_import.are_more_or_less_equivalent left reached = true

private theorem each_checked {β : Type} (Q : β → Prop) (l : List β) (f : β → PUnit → Except FactoryError (ForInStep PUnit))
    (hf : ∀ i s, Ens (f i s) fun r => r = .yield ⟨⟩ ∧ Q i) : Ens (forIn l ⟨⟩ f) fun _ => ∀ i ∈ l, Q i := by
  induction l with
  | nil => exact Ens.pure fun _ h => absurd h List.not_mem_nil
  | cons i l ih =>
    rw [List.forIn_cons]
    refine Ens.bind (hf i _) ?_
    rintro _ ⟨rfl, h⟩
    refine Ens.mono ih fun _ rest j hj => ?_
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h
    · exact rest j hj

/-- `urn:ogc:def:coordinateOperation,…` gives the concatenation of as many steps as the text has items, none dropped, where each step
starts at the CRS where the one before ends. -/
theorem n5_concatenated_operation_from_urn (text : String) (db : Db) :
    Ens (concatenated_operation_from_urn text db) fun r => ∃ steps : Array (CoordinateOperation α),
      steps.size = (Rs.split ((Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateOperation,")).getD "") (Rs.pChar ',')).size ∧
      (∀ k, k + 1 < steps.size → n5_meet (Rs.idx steps (k : ℕ)) (Rs.idx steps ((k + 1 : ℕ) : ℤ))) ∧
      (sub).part0.iso19111_compound_compute_metadata steps (factory.CoordinateOperationContext.create db "") = some r := by
  unfold concatenated_operation_from_urn concatenated_operation_from_urn.once
  dsimp only
  change Ens (forIn (Rs.split ((Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateOperation,")).getD "") (Rs.pChar ',')) _ _ >>= _) _
  generalize Rs.split ((Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateOperation,")).getD "") (Rs.pChar ',') = items
  refine Ens.bind (P := fun s : Array (CoordinateOperation α) => s.size = items.size) ?_ ?_
  · rw [← Array.forIn_toList, ← Array.length_toList]
    have key : ∀ (l : List String) (s : Array (CoordinateOperation α))
        (f : String → Array (CoordinateOperation α) → Except FactoryError (ForInStep (Array (CoordinateOperation α)))),
        (∀ i s, Ens (f i s) fun r => ∃ o, r = .yield (s.push o)) → Ens (forIn l s f) fun r => r.size = s.size + l.length := by
      intro l
      induction l with
      | nil => intro s f _; exact Ens.pure rfl
      | cons i l ih =>
        intro s f hf
        rw [List.forIn_cons]
        refine Ens.bind (hf i s) ?_
        rintro _ ⟨o, rfl⟩
        refine Ens.mono (ih _ f hf) ?_
        intro r hr
        rw [hr, Array.size_push, List.length_cons]; omega
    refine Ens.mono (key items.toList #[] _ ?_) (by intro r hr; simpa using hr)
    intro i s
    split
    · exact throw_bind
    split
    · exact throw_bind
    refine Ens.any ?_
    intro o
    exact Ens.pure ⟨o, rfl⟩
  · intro steps hs
    refine Ens.bind (P := fun _ => ∀ p ∈ (Rs.windowsA steps 2).toList, n5_meet (Rs.idx p 0) (Rs.idx p 1)) ?_ ?_
    · rw [← Array.forIn_toList]
      refine each_checked _ _ _ fun p s => ?_
      split
      · next reached left e =>
        rw [Prod.mk.injEq] at e
        split
        · exact throw_bind
        next h =>
        refine Ens.pure ⟨rfl, fun c d ec ed => ?_⟩
        rw [e.1, Option.some.injEq] at ec
        rw [e.2, Option.some.injEq] at ed
        rw [← ec, ← ed]
        simpa using h
      · next no =>
        exact Ens.pure ⟨rfl, fun c d ec ed => absurd (Prod.ext ec ed) (no c d)⟩
    intro _ meet r hr
    refine ⟨steps, hs, fun k hk => ?_, ?_⟩
    · have m := meet (steps.extract k (k + 2)) (by
        unfold Rs.windowsA
        rw [Array.mem_toList_iff, Array.mem_map]
        exact ⟨k, Array.mem_range.mpr (by simp; omega), rfl⟩)
      have a0 : Rs.idx (steps.extract k (k + 2)) 0 = Rs.idx steps (k : ℕ) := by
        simp only [Rs.idx, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Int.toNat_natCast, Int.toNat_zero, Nat.add_zero]
        rw [if_pos (by omega)]
      have a1 : Rs.idx (steps.extract k (k + 2)) 1 = Rs.idx steps ((k + 1 : ℕ) : ℤ) := by
        simp only [Rs.idx, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Int.toNat_natCast, Int.toNat_one]
        rw [if_pos (by omega)]
      rwa [a0, a1] at m
    revert hr
    generalize (sub).part0.iso19111_compound_compute_metadata steps (factory.CoordinateOperationContext.create db "") = q
    cases q <;> intro hr <;> cases hr
    rfl

end ProjModel.N5JsonUser
