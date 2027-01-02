import ProjProofs.Iso.TxWktNode
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.model.s08

/-! # What the WKT reader asks of the objects it has read -/

namespace ProjModel.R3Import

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

variable {α : Type} [Num α]

/-- The geographic CRS that need no change before a legacy GEOGCS: a datum whose meridian is within 1e-12 rad of Greenwich, and a
first axis in degrees. A CRS with an ensemble of datums only is never one. -/
theorem r3_greenwich_degree (g : GeographicCRS ℝ) : greenwich_degree_geographic g = true ↔
    (∃ d, g.datum = some d ∧ |d.prime_meridian.longitude.value * d.prime_meridian.longitude.unit.factor| < 1.0e-12)
      ∧ ∃ a, g.coordinate_system.axes[0]? = some a ∧ a.unit.name = "degree" := by
  unfold greenwich_degree_geographic GeographicCRS.datum' GeographicCRS.coordinate_system' EllipsoidalCS.axes'
  rw [Bool.and_eq_true]
  refine and_congr ?_ ?_
  · cases g.datum with
    | none => simp
    | some d =>
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, Option.some.injEq, exists_eq_left']
      exact Iff.rfl
  · change (Option.map _ g.coordinate_system.axes[0]?).getD false = true ↔ _
    cases g.coordinate_system.axes[0]? with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, Option.some.injEq, exists_eq_left']
      exact Iff.rfl

/-- `derived_base`: the base of a projected CRS, or of the projected CRS that comes first in a compound one; nothing else has one. -/
theorem r3_derived_base (c b : Crs α) : wkt_import.derived_base c = some b ↔
    ∃ p : ProjectedCRS α, (c = .Projected p ∨ ∃ k, c = .Compound k ∧ k.components[0]? = some (.Projected p))
      ∧ b = Crs.from_GeodeticCRS p.base := by
  unfold wkt_import.derived_base derived_projected ProjectedCRS.base_crs
  cases c <;> simp [eq_comm]
  case Compound k =>
    unfold CompoundCRS.components' Rs.getO
    change (∃ a, some a = (match k.components[0]? with | some (Crs.Projected p) => some p | _ => none : Option (ProjectedCRS α)) ∧ _) ↔ _
    rcases e : k.components[0]? with _ | x
    · simp
    · cases x <;> simp

/-- The Mercator of a sphere is chosen exactly for an ellipsoid that is one; without ellipsoid it is that of an ellipsoid. -/
theorem r3_reference_surface (e : Option (Ellipsoid α)) :
    (reference_surface e = .Sphere ↔ ∃ x, e = some x ∧ x.is_sphere = true)
      ∧ (reference_surface e = .Ellipsoid ↔ ∀ x, e = some x → x.is_sphere = false) := by
  unfold reference_surface
  cases e with
  | none => simp
  | some x => cases h : x.is_sphere <;> simp [h]

/-- An object read from a WKT text answers as one kind of object at most. -/
theorem r3_object_one_kind (o : WktObject α) :
    ([o.conversion.isSome, o.transformation.isSome, o.engineering.isSome, o.vertical_datum.isSome,
      o.ellipsoid.isSome || o.geodetic_datum.isSome].count true) ≤ 1 := by
  unfold WktObject.conversion WktObject.transformation WktObject.engineering WktObject.vertical_datum WktObject.ellipsoid
    WktObject.geodetic_datum
  cases o <;> try (simp; done)
  case Crs c => cases c <;> simp [List.count_cons] <;> split_ifs <;> simp

/-- When an object has a geodetic datum, its ellipsoid is that of the datum. Only a projected CRS shows its datum without
its ellipsoid. -/
theorem r3_object_ellipsoid (o : WktObject α) (d : GeodeticReferenceFrame α) (h : o.geodetic_datum = some d) :
    o.ellipsoid = some d.ellipsoid ∨ (∃ p, o = .Crs (.Projected p)) ∧ o.ellipsoid = none := by
  unfold WktObject.geodetic_datum at h
  split at h
  · cases h; exact Or.inl rfl
  · rename_i c
    left
    change c.datum = _ at h
    simp [WktObject.ellipsoid, GeographicCRS.ellipsoid, h, Id.run, pure, GeodeticReferenceFrame.ellipsoid']
  · rename_i c
    left
    unfold GeodeticCRS.datum at h
    split at h
    · rename_i g
      change g.datum = _ at h
      simp [WktObject.ellipsoid, GeodeticCRS.ellipsoid, GeographicCRS.ellipsoid, h, Id.run, pure, GeodeticReferenceFrame.ellipsoid']
    · simp [WktObject.ellipsoid, GeodeticCRS.ellipsoid, h, GeodeticReferenceFrame.ellipsoid']
    · simp [WktObject.ellipsoid, GeodeticCRS.ellipsoid, h, GeodeticReferenceFrame.ellipsoid']
  · rename_i p
    exact Or.inr ⟨⟨p, rfl⟩, rfl⟩
  · cases h

/-- After a GEOGCS, `vertcs_follows` looks past the blanks, one comma and the blanks after it: what is there decides. Without the
comma there is no VERTCS. -/
theorem r3_vertcs_follows (p : WktParser ℝ) (t : String) (i : Int) (u v r : List Char)
    (hu : ∀ c ∈ u, TxWktNode.Blank c) (hv : ∀ c ∈ v, TxWktNode.Blank c) (lu : u.length < 1000000) (lv : v.length < 1000000)
    (hr : TxWktNode.Solid r) :
    (TxWktNode.At t i (u ++ ',' :: (v ++ r)) → p.vertcs_follows t i = ci_starts (α := ℝ) (String.ofList r) "VERTCS")
      ∧ (TxWktNode.At t i (u ++ r) → r.head? ≠ some ',' → p.vertcs_follows t i = false) := by
  have comma : TxWktNode.Solid (',' :: (v ++ r)) := by
    intro c hc
    cases hc
    simp [TxWktNode.Blank, Rs.isAsciiWs, Rs.cp]
  constructor
  · intro h
    have h1 := TxWktNode.skip_blanks u _ h hu (by unfold Rs.loopFuel; exact lu) comma
    have h2 := TxWktNode.at_next_ascii h1 (by decide)
    have h3 := TxWktNode.skip_blanks v _ h2 hv (by unfold Rs.loopFuel; exact lv) hr
    unfold WktParser.vertcs_follows
    simp only [TxWktNode.at_slice h1, TxWktNode.startsWith_char, TxWktNode.at_slice h3]
    simp [Id.run, pure]
  · intro h hc
    have h1 := TxWktNode.skip_blanks u _ h hu (by unfold Rs.loopFuel; exact lu) hr
    unfold WktParser.vertcs_follows
    simp only [TxWktNode.at_slice h1, TxWktNode.startsWith_char]
    simp [Id.run, pure, hc]

/-- Two derived CRS that are equivalent are of the same kind and have the same name, letter for letter, equivalent conversions and
equivalent coordinate systems. -/
theorem r3_derived_equivalent (a b : niche.DerivedCRS α) (h : a.is_equivalent_to b = true) :
    a.kind = b.kind ∧ a.identified.name = b.identified.name ∧ a.conversion.is_equivalent_to b.conversion = true
      ∧ a.coordinate_system.is_equivalent_to b.coordinate_system = true := by
  unfold niche.DerivedCRS.is_equivalent_to niche.DerivedCRS.is_equivalent_to.once at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.2, h.2⟩

end ProjModel.R3Import
