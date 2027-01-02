import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.identify.s06
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s04

/-! # Order of the answers, TOWGS84, equivalence with the database -/

namespace ProjModel.M8Last

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

theorem prefer_not (a b : Bool) : identify.prefer (α := α) a b = compare (!a) (!b) := by cases a <;> cases b <;> rfl

theorem ordered {β : Type} (f g : β → β → Ordering) (c : β → ℤ) [Std.TransCmp g]
    (q : f = compareLex (fun x y => compare (c y) (c x)) g) (a : Array β) :
    (Rs.sortBy f a).toList.Perm a.toList ∧ (Rs.sortBy f a).toList.Pairwise fun x y => c y ≤ c x := by
  have t1 : Std.TransCmp (fun x y : β => compare (c y) (c x)) :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := (compare : ℤ → ℤ → Ordering))
      isLE_trans := fun {a b d} h k => Std.TransCmp.isLE_trans (cmp := (compare : ℤ → ℤ → Ordering)) k h }
  have t2 : Std.TransCmp f := by rw [q]; infer_instance
  have e (o : Ordering) : (o != .gt) = o.isLE := by cases o <;> rfl
  unfold Rs.sortBy
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have s := List.pairwise_mergeSort (le := fun x y => f x y != .gt)
    (fun a b d h k => by simp only [e] at *; exact Std.TransCmp.isLE_trans h k)
    (fun a b => by
      simp only [e]
      rw [Std.OrientedCmp.eq_swap (cmp := f) (a := b) (b := a)]
      cases f a b <;> simp) a.toList
  refine s.imp fun {x y} h => ?_
  by_contra g
  have : compare (c y) (c x) = .gt := by rw [Int.compare_eq_gt]; omega
  simp [q, compareLex, this] at h

/-- Geodetic CRS found: nothing is lost or repeated, and the confidence never goes up along the list. -/
theorem m8_sort_hits (c : GeodeticCRS α) (db : factory.DatabaseContext α) (a : Array (identify.Hit α)) :
    (identify.sort_hits c db a).toList.Perm a.toList
      ∧ (identify.sort_hits c db a).toList.Pairwise fun x y => y.confidence ≤ x.confidence := by
  change (Rs.sortBy _ a).toList.Perm _ ∧ (Rs.sortBy _ a).toList.Pairwise _
  let k (p : identify.Hit α → Bool) := compareOn fun x => !p x
  refine ordered _
    (compareLex (k fun x => decide (x.crs.name = c.name))
      (compareLex (k fun x => identify.frame_matches (identify.owning_frame c) x.crs db)
        (compareLex (k fun x => equiv.directions_and_units (identify.axis_list c) (identify.axis_list x.crs))
          (compareLex (k fun x => decide (Int.ofNat (identify.axis_list x.crs).size = Int.ofNat (identify.axis_list c).size))
            (compareLex (k fun x => identify.ellipsoid_name_is_crs_name x.crs) (compareOn fun x => x.crs.name))))))
    (fun x => x.confidence) ?_ a
  funext x y
  simp only [compareLex, compareOn, prefer_not, Rs.cmpI, Rs.cmpS, Ordering.then_assoc, k]

/-- `from_towgs84` takes 3 or 7 values, nothing else. -/
theorem m8_from_towgs84_count (c : Crs α) (v : Array α) (h : v.size ≠ 3) (k : v.size ≠ 7) :
    BoundCRS.from_towgs84 c v = .error (.Invalid "Invalid number of elements in TOWGS84Parameters") := by
  have e : (Int.ofNat v.size ≠ 3) ∧ (Int.ofNat v.size ≠ 7) := by
    constructor <;> simp only [Int.ofNat_eq_natCast, ne_eq] <;> omega
  unfold BoundCRS.from_towgs84 bound_import.bind_towgs84
  rw [ite_eq_left e]; rfl

/-- A geographic CRS with 3 or 7 values becomes a bound CRS that keeps it whole, with WGS 84 (EPSG:4326) as its hub. -/
theorem m8_from_towgs84 (g : GeographicCRS α) (v : Array α) (h : v.size = 3 ∨ v.size = 7) :
    ∃ b, BoundCRS.from_towgs84 (.Geographic g) v = .ok b ∧ b.source = .Geographic g ∧ b.target = .Geographic .epsg_4326
      ∧ ∃ t, b.transformation = .Transformation t ∧ t.parameters = wkt_import.helmert_parameters v := by
  have e : ¬ ((Int.ofNat v.size ≠ 3) ∧ (Int.ofNat v.size ≠ 7)) := by
    simp only [Int.ofNat_eq_natCast, ne_eq]; omega
  unfold BoundCRS.from_towgs84 bound_import.bind_towgs84
  rw [ite_eq_right e]
  exact ⟨_, rfl, rfl, rfl, _, rfl, rfl⟩

/-- The conversion between geographic and geocentric coordinates links the two CRS given. -/
theorem m8_geographic_geocentric (s t : Crs α) (c : Conversion α) (h : geodetic_ops.geographic_geocentric_conversion s t = .ok c) :
    c.source = some s ∧ c.target = some t := by
  unfold geodetic_ops.geographic_geocentric_conversion Conversion.create_geographic_geocentric at h
  cases hk : Conversion.from_code (α := α) _ 9602 #[] with
  | error e => rw [hk] at h; cases h
  | ok k =>
    rw [hk] at h; cases h
    exact ⟨rfl, rfl⟩

/-- `is_equivalent_to_db`: compound CRS with other numbers of components are different; a projected CRS and a vertical CRS are
compared as without the database. -/
theorem m8_equivalent_db (a b : CompoundCRS α) (p : ProjectedCRS α) (v : VerticalCRS α) (db : factory.DatabaseContext α)
    (h : a.components.size ≠ b.components.size) :
    Crs.is_equivalent_to_db (.Compound a) (.Compound b) db = false
      ∧ Crs.is_equivalent_to_db (.Projected p) (.Vertical v) db = Crs.is_equivalent_to_with (.Projected p) (.Vertical v) .Equivalent := by
  unfold Crs.is_equivalent_to_db
  generalize Crs.is_equivalent_to_db.deep (α := α) Rs.loopFuel = r
  refine ⟨?_, rfl⟩
  unfold Crs.is_equivalent_to_db.once
  have k : ¬ (Int.ofNat (CompoundCRS.components' a).size = Int.ofNat (CompoundCRS.components' b).size) :=
    fun g => h (Int.ofNat.inj g)
  simp only [decide_eq_false k, Bool.false_and]

/-- `horiz_vertical_horiz_checked` refuses the three operations when they have no common extent and the context asks for one. -/
theorem m8_horiz_checked (s t i : Crs α) (f v l : CoordinateOperation α) (x : factory.CoordinateOperationContext α)
    (h : x.disallows_empty_intersection = true) (a : compound.is_null_offset f = false) (b : compound.is_null_offset l = false)
    (e : derived.joint_extent #[f, v, l] = none) : compound.horiz_vertical_horiz_checked s t f v l i x = none := by
  unfold compound.horiz_vertical_horiz_checked
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold compound.horiz_vertical_horiz_checked.once
  simp only [a, b, Bool.false_eq_true, not_false_eq_true, ite_true]
  rw [ite_eq_left ⟨h, by change (derived.joint_extent #[f, v, l]).isNone = true; rw [e]; rfl⟩]
  rfl

end ProjModel.M8Last
