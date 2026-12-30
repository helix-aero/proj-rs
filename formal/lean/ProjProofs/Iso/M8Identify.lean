import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.identify.s00
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.identify.s03
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.identify.s06
import ProjModel.Gen.iso19111.identify.s09
import ProjModel.Gen.iso19111.identify.s16
import ProjModel.Gen.iso19111.identify.s17

/-! # Identification: promotion, owning frame, order of the answers -/

namespace ProjModel.M8Identify

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.identify

/-- `as_geodetic` reads back what `to_crs` wrote, and only a geodetic CRS is read. -/
theorem m8_as_geodetic (g : GeodeticCRS α) :
    as_geodetic (to_crs g) = some g ∧ (∀ c, as_geodetic c = some g → c = to_crs g ∨ c = .Geodetic g) := by
  constructor
  · cases g <;> rfl
  · intro c h
    cases c <;> try cases h
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The order of the axes is taken as unknown exactly for a geographic CRS whose coordinate system was not written. -/
theorem m8_axis_order (g : GeodeticCRS α) :
    (axis_order g = .Implicit ↔ ∃ c, g = .Geographic c ∧ c.implicit_cs = true)
      ∧ (has_implicit_cs (to_crs g) = true ↔ axis_order g = .Implicit) := by
  cases g with
  | Geographic c =>
    have e : axis_order (.Geographic c) = if c.implicit_cs = true then .Implicit else .Exact := rfl
    have f : has_implicit_cs (to_crs (.Geographic c)) = c.implicit_cs := rfl
    rw [e, f]
    cases h : c.implicit_cs
    · exact ⟨⟨fun g => (by cases g), fun ⟨d, a, b⟩ => (by cases a; rw [h] at b; cases b)⟩, ⟨fun g => (by cases g), fun g => (by cases g)⟩⟩
    · exact ⟨⟨fun _ => ⟨c, rfl, h⟩, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | Geocentric c => exact ⟨⟨fun g => (by cases g), fun ⟨d, a, _⟩ => (by cases a)⟩, ⟨fun g => (by cases g), fun g => (by cases g)⟩⟩
  | Spherical c => exact ⟨⟨fun g => (by cases g), fun ⟨d, a, _⟩ => (by cases a)⟩, ⟨fun g => (by cases g), fun g => (by cases g)⟩⟩

/-- The type given to the registry: two axes is `geographic 2D`, any other number `geographic 3D`; a spherical CRS has no
type of its own. -/
theorem m8_geodetic_type (c : GeographicCRS α) (d : GeocentricCRS α) (s : SphericalGeodeticCRS α) :
    geodetic_type (.Geographic c) = (if c.coordinate_system.axes.size = 2 then "geographic 2D" else "geographic 3D")
      ∧ geodetic_type (.Geocentric d) = "geocentric" ∧ geodetic_type (.Spherical s) = "" := by
  refine ⟨?_, rfl, rfl⟩
  have e : geodetic_type (.Geographic c) = if Int.ofNat c.coordinate_system.axes.size = 2 then "geographic 2D" else "geographic 3D" := rfl
  rw [e]
  by_cases h : c.coordinate_system.axes.size = 2
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; rfl)]
  · rw [ite_eq_right h, ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)]

/-- The datum comes before the ensemble. Without either there is no frame, and the name of the frame is empty. -/
theorem m8_owning_frame (g : GeodeticCRS α) :
    (∀ d, g.datum = some d → owning_frame g = some d ∧ frame_name g = d.name)
      ∧ (g.datum = none → g.datum_ensemble = none → owning_frame g = none ∧ frame_name g = "") := by
  refine ⟨fun d h => ?_, fun h k => ?_⟩
  · have e : owning_frame g = some d := by unfold owning_frame; rw [h]; rfl
    exact ⟨e, by unfold frame_name; rw [e]; rfl⟩
  · have e : owning_frame g = none := by unfold owning_frame; rw [h, k]; rfl
    exact ⟨e, by unfold frame_name; rw [e]; rfl⟩

/-- Two projected CRS of which one has no frame are never the same, even loosely. -/
theorem m8_datum_equivalent_loose (a b : ProjectedCRS α) (h : datum_equivalent_loose a b = true) :
    (∃ x, owning_frame a.base = some x) ∧ ∃ y, owning_frame b.base = some y := by
  unfold datum_equivalent_loose at h
  cases e : owning_frame a.base_crs with
  | none => rw [e] at h; cases h
  | some x =>
    cases f : owning_frame b.base_crs with
    | none => rw [e, f] at h; cases h
    | some y => exact ⟨⟨x, e⟩, ⟨y, f⟩⟩

/-- `latitude_longitude_base` answers only for two axes, east then north, and swaps them: latitude first, longitude second,
both in the unit of the first axis, on the same datum and under the same name. -/
theorem m8_latitude_longitude_base (c d : GeographicCRS α) (h : latitude_longitude_base c = some d) :
    c.coordinate_system.axes.size = 2
      ∧ (Rs.idx c.coordinate_system.axes 0).direction = "east" ∧ (Rs.idx c.coordinate_system.axes 1).direction = "north"
      ∧ d.identified.name = c.name ∧ d.datum = c.datum ∧ d.ensemble = c.ensemble ∧ d.identified.identifiers = #[]
      ∧ d.coordinate_system = .create_latitude_longitude (Rs.idx c.coordinate_system.axes 0).unit := by
  unfold latitude_longitude_base at h
  simp only [] at h
  split at h
  · rename_i g
    obtain ⟨⟨g1, g2⟩, g3⟩ := g
    cases h
    refine ⟨?_, g2, g3, rfl, rfl, rfl, rfl, rfl⟩
    have : Int.ofNat c.coordinate_system.axes.size = 2 := g1
    simp only [Int.ofNat_eq_natCast] at this; omega
  · cases h

/-- Promotion to 3D keeps the name, drops the identifiers and the scopes, and writes in the remarks where the CRS comes
from when it had one identifier. -/
theorem m8_promoted_properties (s : Identified α) :
    (promoted_properties s).name = s.name ∧ (promoted_properties s).identifiers = #[]
      ∧ (∀ d ∈ (promoted_properties s).domains, d.scope = none)
      ∧ (s.identifiers.size ≠ 1 → (promoted_properties s).remarks = s.remarks)
      ∧ (∀ i, s.identifiers = #[i] → s.remarks = "" →
          (promoted_properties s).remarks = "Promoted to 3D from " ++ i.code_space ++ ":" ++ i.code)
      ∧ (∀ i, s.identifiers = #[i] → s.remarks ≠ "" →
          (promoted_properties s).remarks = "Promoted to 3D from " ++ i.code_space ++ ":" ++ i.code ++ ". " ++ s.remarks) := by
  have e : promoted_properties s = { (Identified.named s.name : Identified α) with
      domains := (s.domains.filter fun d => (((d.area.isSome || d.south.isSome) || d.west.isSome) || d.north.isSome) || d.east.isSome).map
        fun d => { d with scope := none },
      remarks := if s.identifiers.size = 1 then
          (if ¬ s.remarks.isEmpty = true then "Promoted to 3D from " ++ (Rs.idx s.identifiers 0).code_space ++ ":" ++ (Rs.idx s.identifiers 0).code ++ ". " ++ s.remarks
            else "Promoted to 3D from " ++ (Rs.idx s.identifiers 0).code_space ++ ":" ++ (Rs.idx s.identifiers 0).code)
        else s.remarks } := by
    unfold promoted_properties
    by_cases h : s.identifiers.size = 1
    · by_cases g : s.remarks.isEmpty = true
      · simp only [h, g, ite_true, not_true_eq_false, ite_false]; rfl
      · simp only [h, g, ite_true]; rfl
    · simp only [h, ite_false]; rfl
  rw [e]
  refine ⟨rfl, rfl, ?_, fun h => ite_eq_right h, fun i h k => ?_, fun i h k => ?_⟩
  · intro d hd
    simp only [Array.mem_map] at hd
    obtain ⟨x, -, rfl⟩ := hd; rfl
  · simp only [h, k]; rfl
  · have : ¬ s.remarks.isEmpty = true := by simpa using k
    simp only [this, h]; rfl

/-- `easting_northing_metre`: at least two axes, east then north, both named `metre`. -/
theorem m8_easting_northing_metre (c : CartesianCS α) (h : easting_northing_metre c = true) :
    2 ≤ c.axes.size ∧ (Rs.idx c.axes 0).direction = "east" ∧ (Rs.idx c.axes 1).direction = "north"
      ∧ (Rs.idx c.axes 0).unit.name = "metre" ∧ (Rs.idx c.axes 1).unit.name = "metre" := by
  unfold easting_northing_metre at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩ := h
  have : Int.ofNat c.axes.size ≥ 2 := h1
  simp only [Int.ofNat_eq_natCast] at this
  exact ⟨by omega, h2, h3, h4, h6⟩

/-! ## The order of the answers -/

theorem prefer_eq (a b : Bool) : prefer (α := α) a b = compare (!a) (!b) := by cases a <;> cases b <;> rfl

/-- Sorting by confidence, highest first, then by `p`, then by name. -/
theorem sorted {β : Type} (f : β → β → Ordering) (c : β → ℤ) (p : β → Bool) (n : β → String)
    (q : f = compareLex (compareLex (fun x y => compare (c y) (c x)) (compareOn fun x => !p x)) (compareOn n)) (a : Array β) :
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

/-- Compound CRS found: nothing is lost or repeated, and the confidence never goes up along the list. -/
theorem m8_sort_compound_hits (n : String) (a : Array (CompoundCRS α × ℤ)) :
    (sort_compound_hits n a).toList.Perm a.toList
      ∧ (sort_compound_hits n a).toList.Pairwise fun x y => y.2 ≤ x.2 := by
  change (Rs.sortBy _ a).toList.Perm _ ∧ (Rs.sortBy _ a).toList.Pairwise _
  refine sorted _ (fun x => x.2) (fun x => decide (x.1.name = n)) (fun x => x.1.name) ?_ a
  funext ⟨x, i⟩ ⟨y, j⟩
  simp only [compareLex, compareOn, prefer_eq, Rs.cmpI, Rs.cmpS]

/-- The same for projected CRS. -/
theorem m8_sort_projected_hits (n : String) (a : Array (ProjectedCRS α × ℤ)) :
    (sort_projected_hits n a).toList.Perm a.toList
      ∧ (sort_projected_hits n a).toList.Pairwise fun x y => y.2 ≤ x.2 := by
  change (Rs.sortBy _ a).toList.Perm _ ∧ (Rs.sortBy _ a).toList.Pairwise _
  refine sorted _ (fun x => x.2) (fun x => decide (x.1.name = n)) (fun x => x.1.name) ?_ a
  funext ⟨x, i⟩ ⟨y, j⟩
  simp only [compareLex, compareOn, prefer_eq, Rs.cmpI, Rs.cmpS]

end ProjModel.M8Identify
