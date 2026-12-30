import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.wkt.s16
import ProjModel.Gen.iso19111.geodetic_ops.s03
import ProjModel.Gen.iso19111.select.s02

/-! # The rules added for the CRS that Esri and the registry write in their own way -/

namespace ProjModel.V1Crs

open ProjModel Gen.iso19111.model

/-- A name is taken back to the datum it had before the ensemble exactly for the three ensembles EPSG made. -/
theorem v1_former_datum_name (s t : String) :
    Gen.iso19111.wkt_import.former_datum_name (α := ℝ) s = some t ↔
      (s = "World Geodetic System 1984 ensemble" ∧ t = "World Geodetic System 1984") ∨
      (s = "European Terrestrial Reference System 1989 ensemble" ∧ t = "European Terrestrial Reference System 1989") ∨
      (s = "Greenland Reference 1996 ensemble" ∧ t = "Greenland 1996") := by
  unfold Gen.iso19111.wkt_import.former_datum_name
  split <;> simp_all [eq_comm]

/-- Two CRS share their meridian exactly when the longitudes of their meridians are one number of radians. -/
theorem v1_same_prime_meridian (a b : Crs ℝ) :
    Gen.iso19111.geodetic_ops.same_prime_meridian a b = true ↔
      Gen.iso19111.geodetic_ops.prime_meridian_si a = Gen.iso19111.geodetic_ops.prime_meridian_si b := by
  unfold Gen.iso19111.geodetic_ops.same_prime_meridian
  simp [Num.eq]

/-- Without a database, no vertical datum is one of Esri. -/
theorem v1_no_esri_datum_without_database (n : String) (f : Gen.iso19111.wkt.WktFormatter ℝ) (h : f.db = none) :
    Gen.iso19111.wkt.is_esri_vertical_datum n f = false := by
  simp [Gen.iso19111.wkt.is_esri_vertical_datum, h]

/-- With a database, a name is one of Esri exactly when the search of the exact name among its vertical datums gives one object. -/
theorem v1_esri_datum (n : String) (f : Gen.iso19111.wkt.WktFormatter ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ)
    (h : f.db = some db) :
    Gen.iso19111.wkt.is_esri_vertical_datum n f = true ↔
      ∃ found, Gen.iso19111.factory.AuthorityFactory.create_objects_from_name
        (Gen.iso19111.factory.AuthorityFactory.create db "ESRI") n
        #[Gen.iso19111.factory.ObjectType.VerticalReferenceFrame] Gen.iso19111.factory.NameMatch.Exact 2 = .ok found ∧
        found.size = 1 := by
  unfold Gen.iso19111.wkt.is_esri_vertical_datum
  rw [h]
  cases hq : Gen.iso19111.factory.AuthorityFactory.create_objects_from_name
        (Gen.iso19111.factory.AuthorityFactory.create db "ESRI") n
        #[Gen.iso19111.factory.ObjectType.VerticalReferenceFrame] Gen.iso19111.factory.NameMatch.Exact 2 with
  | error e => simp [hq, Except.toOption]
  | ok v => simp [hq, Except.toOption]

/-- An operation without area counts for nothing. -/
theorem v1_no_area (e : Gen.iso19111.factory.SortExtents ℝ) : Gen.iso19111.select.pseudo_area_of none e = 0 := by
  show (0.0 : ℝ) = 0
  norm_num

/-- An extent that has a text and no box meets no operation: with that extent for the target and no other, every operation counts for nothing. -/
theorem v1_extent_without_box (b : BoundingBox ℝ) (e : Gen.iso19111.factory.SortExtents ℝ) (d : ObjectDomain ℝ)
    (ha : e.area = none) (hs : e.source = none) (ht : e.target = some d) (hb : ObjectDomain.bounding_box d = none)
    (htxt : (ObjectDomain.area' d).isSome = true) : Gen.iso19111.select.pseudo_area_of (some b) e = 0 := by
  simp [Gen.iso19111.select.pseudo_area_of, Id.run, ha, hs, ht, hb, htxt]
  show (0.0 : ℝ) = 0
  norm_num

/-- Without any extent, an operation counts for its whole area. -/
theorem v1_whole_area (b : BoundingBox ℝ) (e : Gen.iso19111.factory.SortExtents ℝ)
    (ha : e.area = none) (hs : e.source = none) (ht : e.target = none) :
    Gen.iso19111.select.pseudo_area_of (some b) e = BoundingBox.pseudo_area b := by
  simp only [Gen.iso19111.select.pseudo_area_of, Id.run, ha, hs, ht]
  rfl

/-- The scale is made positive only for a forward transverse Mercator whose scale is negative and whose origin is not shifted. -/
theorem v1_positive_scale_when (c p : Conversion ℝ) (h : Conversion.with_positive_scale c = some p) :
    c.inverted = false ∧ OperationMethod.epsg_number c.method = 9807 ∧
      (∃ m, Conversion.measure_of_code c 8805 = some m ∧ Measure.si_value m < 0) ∧
      Conversion.numeric_si c 8806 = 0 ∧ Conversion.numeric_si c 8807 = 0 := by
  unfold Conversion.with_positive_scale at h
  cases hm : Conversion.measure_of_code c 8805 with
  | none => simp [hm] at h
  | some m =>
    simp only [hm, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp at h
    · rename_i hn
      simp only [not_or, not_not, Num.eq] at hn
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hn
      refine ⟨by simpa using h1, h2, ⟨m, rfl, ?_⟩, ?_, ?_⟩
      · norm_num at h3; simpa using h3
      · norm_num at h4; simpa using h4
      · norm_num at h5; simpa using h5

end ProjModel.V1Crs
