import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: the queries by kind of object, the class of an object, the ellipsoid and the extent of a CRS -/

namespace ProjModel.R1Kinds

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private def R1all : List ObjectType := [.PrimeMeridian, .Ellipsoid, .Datum, .GeodeticReferenceFrame, .DynamicGeodeticReferenceFrame, .VerticalReferenceFrame,
  .DynamicVerticalReferenceFrame, .EngineeringDatum, .Crs, .GeodeticCrs, .GeocentricCrs, .GeographicCrs, .Geographic2dCrs, .Geographic3dCrs,
  .ProjectedCrs, .VerticalCrs, .CompoundCrs, .EngineeringCrs, .DerivedProjectedCrs, .CoordinateOperation, .Conversion, .Transformation,
  .ConcatenatedOperation, .DatumEnsemble]

private theorem r1all (k : ObjectType) : k ∈ R1all := by cases k <;> decide

private theorem r1float {α : Type} [Num α] (k : ObjectType) : k.sql (α := α) = k.sql (α := Float) := by cases k <;> rfl

private theorem r1pairs : ∀ k ∈ R1all, ∀ k' ∈ R1all, k.sql (α := Float) = k'.sql (α := Float) → k = k' := by decide +kernel

private theorem r1shape : ∀ k ∈ R1all, "SELECT code FROM ".toList <+: (k.sql (α := Float)).toList ∧ '?' ∉ (k.sql (α := Float)).toList
    ∧ (" WHERE ".toList <:+ (k.sql (α := Float)).toList ∨ " AND ".toList <:+ (k.sql (α := Float)).toList) := by decide +kernel

/-- Two kinds of objects never share a query, and every query is left open for one more condition: it selects the code only, has no parameter
of its own, and ends with `WHERE` or `AND`. -/
theorem r1_object_type_sql {α : Type} [Num α] (k : ObjectType) :
    (∀ k' : ObjectType, k.sql (α := α) = k'.sql (α := α) → k = k')
      ∧ "SELECT code FROM ".toList <+: (k.sql (α := α)).toList ∧ '?' ∉ (k.sql (α := α)).toList
      ∧ (" WHERE ".toList <:+ (k.sql (α := α)).toList ∨ " AND ".toList <:+ (k.sql (α := α)).toList) := by
  rw [r1float k]
  refine ⟨fun k' h => ?_, r1shape k (r1all k)⟩
  rw [r1float k'] at h
  exact r1pairs k (r1all k) k' (r1all k') h

variable {α : Type} [Num α]

/-- What an object of a search is, whatever its content: its place among the eight kinds of results. -/
private def R1kind : AuthorityObject α → ℕ
  | .Extent _ => 0 | .Unit _ => 1 | .PrimeMeridian _ => 2 | .Ellipsoid _ => 3 | .Datum _ => 4 | .DatumEnsemble _ => 5 | .Crs _ => 6 | .Operation _ => 7

/-- Two results of a search with the same class are of the same kind, and the class does not depend on the way the object is held: a geographic CRS
has the same class, the same identifiers and the same mark of deprecation alone or as a geodetic CRS, and the class the search by
kind gives to a frame or a CRS is the one the search on all kinds gives to it. -/
theorem r1_class :
    (∀ a b : AuthorityObject α, a.class' = b.class' → R1kind a = R1kind b)
      ∧ (∀ g : GeographicCRS α, let a := AuthorityObject.Crs (.Geographic g); let b := AuthorityObject.Crs (.Geodetic (.Geographic g));
        a.class' = b.class' ∧ a.identifiers = b.identifiers ∧ a.is_deprecated = b.is_deprecated)
      ∧ (∀ f : GeodeticReferenceFrame α, f.class' = (AuthorityObject.Datum (.Geodetic f)).class')
      ∧ (∀ c : GeodeticCRS α, c.class' = (AuthorityObject.Crs (.Geodetic c)).class')
      ∧ (∀ c : ProjectedCRS α, c.class' = (AuthorityObject.Crs (.Projected c)).class')
      ∧ (∀ c : VerticalCRS α, c.class' = (AuthorityObject.Crs (.Vertical c)).class')
      ∧ (∀ c : CompoundCRS α, c.class' = (AuthorityObject.Crs (.Compound c)).class') := by
  refine ⟨?_, fun g => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have range : ∀ a : AuthorityObject α, (R1kind a = 0 ∧ a.class' = 30) ∨ (R1kind a = 1 ∧ a.class' = 31) ∨ (R1kind a = 2 ∧ a.class' = 6)
      ∨ (R1kind a = 3 ∧ a.class' = 1) ∨ (R1kind a = 4 ∧ 2 ≤ a.class' ∧ a.class' ≤ 4) ∨ (R1kind a = 5 ∧ a.class' = 5)
      ∨ (R1kind a = 6 ∧ (10 ≤ a.class' ∧ a.class' ≤ 19 ∨ 23 ≤ a.class' ∧ a.class' ≤ 24)) ∨ (R1kind a = 7 ∧ 20 ≤ a.class' ∧ a.class' ≤ 22) := by
    intro a
    rcases a with _ | _ | _ | _ | d | _ | c | o
    · simp [R1kind, AuthorityObject.class']
    · simp [R1kind, AuthorityObject.class']
    · simp [R1kind, AuthorityObject.class']
    · simp [R1kind, AuthorityObject.class']
    · cases d <;> simp [R1kind, AuthorityObject.class']
    · simp [R1kind, AuthorityObject.class']
    · cases c with
      | Geodetic c => cases c <;> simp [R1kind, AuthorityObject.class', geodetic_class]
      | _ => simp [R1kind, AuthorityObject.class']
    · cases o <;> simp [R1kind, AuthorityObject.class']
  intro a b h
  have ha := range a
  have hb := range b
  omega

/-- The geodetic CRS under a CRS, found by going down `n` bound CRSs: the CRS itself, or the base of a projection. -/
inductive R1Base : ℕ → Crs α → GeodeticCRS α → Prop
  | geographic (g : GeographicCRS α) : R1Base 0 (.Geographic g) (.Geographic g)
  | geodetic (g : GeodeticCRS α) : R1Base 0 (.Geodetic g) g
  | projected (p : ProjectedCRS α) : R1Base 0 (.Projected p) p.base_crs
  | derived (p : DerivedProjectedCRS α) : R1Base 0 (.DerivedProjected p) p.base_crs.base_crs
  | bound (n : ℕ) (b : BoundCRS α) (g : GeodeticCRS α) : R1Base n b.source_crs g → R1Base (n + 1) (.Bound b) g

private theorem r1base_deep (e : Ellipsoid α) : ∀ (n : ℕ) (c : Crs α), base_ellipsoid.deep n c = some e ↔ ∃ k < n, ∃ g, R1Base k c g ∧ g.ellipsoid = some e := by
  intro n
  induction n with
  | zero => intro c; exact ⟨fun h => (by cases h), fun ⟨k, hk, _⟩ => absurd hk (by omega)⟩
  | succ n ih =>
    intro c
    show base_ellipsoid.once (base_ellipsoid.deep n) c = some e ↔ _
    cases c with
    | Bound b =>
      show base_ellipsoid.deep n b.source_crs = some e ↔ _
      rw [ih]
      constructor
      · rintro ⟨k, hk, g, hg, he⟩; exact ⟨k + 1, by omega, g, .bound k b g hg, he⟩
      · rintro ⟨k, hk, g, hg, he⟩
        cases hg with
        | bound k _ _ hg => exact ⟨k, by omega, g, hg, he⟩
    | Geographic g => exact ⟨fun h => ⟨0, by omega, _, .geographic g, h⟩, fun ⟨k, hk, _, hg, he⟩ => by cases hg; exact he⟩
    | Geodetic g => exact ⟨fun h => ⟨0, by omega, _, .geodetic g, h⟩, fun ⟨k, hk, _, hg, he⟩ => by cases hg; exact he⟩
    | Projected p => exact ⟨fun h => ⟨0, by omega, _, .projected p, h⟩, fun ⟨k, hk, _, hg, he⟩ => by cases hg; exact he⟩
    | DerivedProjected p => exact ⟨fun h => ⟨0, by omega, _, .derived p, h⟩, fun ⟨k, hk, _, hg, he⟩ => by cases hg; exact he⟩
    | _ => exact ⟨fun h => (by cases h), fun ⟨k, hk, _, hg, he⟩ => by cases hg⟩

/-- The ellipsoid of a CRS is the one of the geodetic CRS under it, through any number of bound CRSs up to the cap on recursion, and a CRS with
nothing geodetic under it (vertical, compound, engineering, derived) has none. -/
theorem r1_base_ellipsoid (c : Crs α) (e : Ellipsoid α) :
    base_ellipsoid c = some e ↔ ∃ k ≤ Rs.loopFuel, ∃ g, R1Base k c g ∧ g.ellipsoid = some e := by
  show base_ellipsoid.deep (Rs.loopFuel + 1) c = some e ↔ _
  rw [r1base_deep]
  simp only [Nat.lt_succ_iff]

/-- Over the reals, the world contains an extent exactly when the extent has no box, or a box whose latitudes are between the poles and whose west
and east are not the same meridian: a box without a width is not in the world, whatever its longitudes. -/
theorem r1_world_extent (d : ObjectDomain ℝ) :
    extent_contains world_extent d = true ↔ ∀ b, d.bounding_box = some b → -90 ≤ b.south ∧ b.north ≤ 90 ∧ b.west ≠ b.east := by
  have w : (world_extent : ObjectDomain ℝ).bounding_box = some { west := (-180.0 : ℝ), south := (-90.0 : ℝ), east := (180.0 : ℝ), north := (90.0 : ℝ) } := rfl
  unfold extent_contains
  rw [w]
  cases h : d.bounding_box with
  | none => simp
  | some b =>
    simp only [Option.some.injEq, forall_eq']
    unfold BoundingBox.contains
    have e1 : ((-180.0 : ℝ)) = -180 := by norm_num
    have e2 : ((180.0 : ℝ)) = 180 := by norm_num
    have e3 : ((-90.0 : ℝ)) = -90 := by norm_num
    have e4 : ((90.0 : ℝ)) = 90 := by norm_num
    simp only [e1, e2, e3, e4, Num.eq, LotC.num_le, LotC.num_ge]
    by_cases k : -90 ≤ b.south ∧ b.north ≤ 90
    · simp [k, Id.run]
    · simp only [k, not_false_eq_true, if_true]
      constructor
      · intro h; cases h
      · intro h; exact absurd ⟨h.1, h.2.1⟩ k

/-- Over the reals, when the operations are sorted the area of interest decides whenever there is one. Without it and with the smallest extent asked
for, the area is the extent of one of the two CRSs, no larger than the other, and it is missing only when both are; with the extents ignored
there is no area at all. -/
theorem r1_sort_extents (context : CoordinateOperationContext ℝ) (source target : Crs ℝ) :
    let x := sort_extents context source target
    (x.source, x.target) = crs_extents_of context source target
      ∧ (∀ a, context.area_of_interest = some a → x.area = some a)
      ∧ (context.area_of_interest = none → context.crs_extent_use = .Ignore → x.area = none ∧ x.source = none ∧ x.target = none)
      ∧ (context.area_of_interest = none → context.crs_extent_use = .Smallest →
        (x.area = none ↔ x.source = none ∧ x.target = none)
          ∧ ∀ a, x.area = some a → (x.source = some a ∨ x.target = some a)
            ∧ ∀ e, x.source = some e ∨ x.target = some e → extent_pseudo_area a ≤ extent_pseudo_area e) := by
  have ig : context.crs_extent_use = .Ignore → crs_extents_of context source target = (none, none) := by
    intro h; unfold crs_extents_of; rw [h]
  unfold sort_extents
  generalize crs_extents_of context source target = p at ig ⊢
  obtain ⟨a, b⟩ := p
  refine ⟨rfl, fun e h => ?_, fun h k => ?_, fun h k => ?_⟩
  · simp only [SortExtents.new, h]
  · cases ig k
    simp only [SortExtents.new, h, k, and_self]
  · simp only [SortExtents.new, h, k]
    cases a with
    | none => cases b <;> simp
    | some a =>
      cases b with
      | none => simp
      | some b =>
        dsimp only
        split
        · rename_i lt
          have lt : extent_pseudo_area a < extent_pseudo_area b := lt
          refine ⟨by simp, ?_⟩
          rintro _ ⟨⟩
          refine ⟨Or.inl rfl, ?_⟩
          rintro e (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
          · exact le_refl _
          · exact lt.le
        · rename_i lt
          have lt : ¬ extent_pseudo_area a < extent_pseudo_area b := lt
          refine ⟨by simp, ?_⟩
          rintro _ ⟨⟩
          refine ⟨Or.inr rfl, ?_⟩
          rintro e (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
          · exact not_lt.mp lt
          · exact le_refl _

/-- While no search runs, the cache gives nothing back and lets nothing in: no ticket, no rows, no CRS. While one runs, and only then, a ticket is given and it
carries the generation of the cache. -/
theorem r1_search_cache (c : search_cache.SearchCache α) :
    (c.searching ≤ 0 → c.ticket.f0 = none ∧ (∀ sql params, c.rows sql params = none) ∧ ∀ key, c.crs key = none)
      ∧ (0 < c.searching → c.ticket.f0 = some c.generation)
      ∧ ∀ g, c.ticket.f0 = some g ↔ 0 < c.searching ∧ g = c.generation := by
  have act : c.active = decide (0 < c.searching) := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun g => ?_⟩
  · have no : c.active = false := by rw [act]; exact decide_eq_false (by omega)
    refine ⟨?_, fun sql params => ?_, fun key => ?_⟩
    · simp [search_cache.SearchCache.ticket, no]
    · simp [search_cache.SearchCache.rows, no]
    · simp [search_cache.SearchCache.crs, no, Id.run]
  · simp [search_cache.SearchCache.ticket, act, h]
  · by_cases h : 0 < c.searching
    · simp [search_cache.SearchCache.ticket, act, h, eq_comm]
    · simp [search_cache.SearchCache.ticket, act, h]

end ProjModel.R1Kinds
