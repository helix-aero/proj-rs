import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.iso19111.wkt_import.s02

/-! # The objects of ISO 19111: what a constructor builds, what a setter changes -/

namespace ProjModel.S5Model

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-- A box of the public API keeps west, south, east and north each in its place. -/
theorem s5_bbox_new (w s e n : α) :
    (Gen.api.crs.BBox.new w s e n).west = w ∧ (Gen.api.crs.BBox.new w s e n).south = s
      ∧ (Gen.api.crs.BBox.new w s e n).east = e ∧ (Gen.api.crs.BBox.new w s e n).north = n
      ∧ ∀ b : Gen.api.crs.BBox α, Gen.api.crs.BBox.new b.west b.south b.east b.north = b :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The name of a CRS of the public API is the one of the identification of its object, for each of the eleven kinds, the three geodetic ones included. -/
theorem s5_crs_name (c : Gen.api.crs.Crs α) : c.name = c.object.identified.name := by
  obtain ⟨object⟩ := c
  unfold Gen.api.crs.Crs.name
  cases object
  case Geodetic g => cases g <;> rfl
  all_goals rfl

/-- The source given to a conversion is the one read back, the target too; neither changes the other, nor anything else, the last one given wins, and
the order of the two does not matter. -/
theorem s5_conversion_ends (c : Conversion α) (s t s' : Crs α) :
    (c.with_source_crs s).source_crs = some s ∧ (c.with_target_crs t).target_crs = some t
      ∧ (c.with_source_crs s).target_crs = c.target_crs ∧ (c.with_target_crs t).source_crs = c.source_crs
      ∧ (c.with_source_crs s).with_target_crs t = (c.with_target_crs t).with_source_crs s
      ∧ (c.with_source_crs s').with_source_crs s = c.with_source_crs s ∧ (c.with_target_crs s').with_target_crs t = c.with_target_crs t
      ∧ (∀ o, c.source = some o → c.with_source_crs o = c) ∧ (∀ o, c.target = some o → c.with_target_crs o = c) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> intro o h <;> cases c <;> cases h <;> rfl

/-- A geocentric CRS is of the geocentric kind, with the name, the datum, the ensemble and the axes given, and a name alone as identification. -/
theorem s5_create_geocentric (name : String) (d : Option (GeodeticReferenceFrame α)) (e : Option (DatumEnsemble α)) (cs : CartesianCS α) :
    GeodeticCRS.create_geocentric name d e cs = .Geocentric ⟨.named (α := α) name, d, e, cs⟩
      ∧ (GeodeticCRS.create_geocentric name d e cs).name = name ∧ (GeodeticCRS.create_geocentric name d e cs).datum_ensemble = e :=
  ⟨rfl, rfl, rfl⟩

/-- An ordinal system has the axes given, a vertical one its axis, and both a blank identification. -/
theorem s5_create_cs (axes : Array (Axis α)) (axis : Axis α) :
    OrdinalCS.create axes = ⟨.named (α := α) "", axes⟩ ∧ VerticalCS.create axis = ⟨.named (α := α) "", axis⟩ := ⟨rfl, rfl⟩

/-- The PROJ method imposed on a projected CRS is written in the identification of its conversion, and nothing else changes: put back what was there
before and the CRS is the one of the start. -/
theorem s5_with_override (c : ProjectedCRS α) (m m' : String) :
    (c.with_override m).conversion.identified.proj_method_override = some m
      ∧ { c.with_override m with conversion := { (c.with_override m).conversion with identified :=
          { (c.with_override m).conversion.identified with proj_method_override := c.conversion.identified.proj_method_override } } } = c
      ∧ (c.with_override m').with_override m = c.with_override m ∧ (c.with_override m).name = c.name := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  obtain ⟨i, b, ⟨ci, _, _, _, _, _, _, _, _, _⟩, _, _⟩ := c
  cases ci; rfl

/-- What `identified_mut` and `source_crs_mut` lend of a bound CRS is its identification and its source, those that `source_crs` and `name` read. -/
theorem s5_bound_mut (c : BoundCRS α) :
    c.identified_mut = c.identified ∧ c.identified_mut.name = c.name ∧ c.source_crs_mut = c.source_crs := ⟨rfl, rfl, rfl⟩

/-- A CRS is geographic in the reader exactly when it is a geographic CRS, bare or wrapped as a geodetic one: a geocentric or a spherical one is not. -/
theorem s5_is_geographic (c : Crs α) :
    wkt_import.is_geographic_crs c = true ↔ ∃ g, c = .Geographic g ∨ c = .Geodetic (.Geographic g) := by
  cases c
  case Geodetic g => cases g <;> simp [wkt_import.is_geographic_crs]
  all_goals simp [wkt_import.is_geographic_crs]

/-- The three geocentric axes X, Y, Z in one unit; longitude, latitude and height, the height alone in the linear unit. No identifier, no bound, no
meridian. -/
theorem s5_reader_cs (u l : UnitOfMeasure α) :
    wkt_import.geocentric_cs u = ⟨.named (α := α) "", #[⟨"Geocentric X", "X", "geocentricX", u, none, none, none, none⟩,
        ⟨"Geocentric Y", "Y", "geocentricY", u, none, none, none, none⟩, ⟨"Geocentric Z", "Z", "geocentricZ", u, none, none, none, none⟩]⟩
      ∧ wkt_import.longitude_latitude_height u l = ⟨.named (α := α) "", #[⟨"Longitude", "lon", "east", u, none, none, none, none⟩,
        ⟨"Latitude", "lat", "north", u, none, none, none, none⟩, ⟨"Ellipsoidal height", "h", "up", l, none, none, none, none⟩]⟩ := ⟨rfl, rfl⟩

/-- The default prime meridian is Greenwich, EPSG:8901, at longitude zero in degrees. -/
theorem s5_greenwich :
    (wkt_import.greenwich (α := α)).identified.name = "Greenwich"
      ∧ (wkt_import.greenwich (α := α)).identified.identifiers = #[⟨"EPSG", "8901", none, none, none, none⟩]
      ∧ (wkt_import.greenwich (α := α)).longitude = ⟨0.0, UnitOfMeasure.degree⟩ := by
  refine ⟨?_, ?_, rfl⟩ <;>
    simp [wkt_import.greenwich, PrimeMeridian.greenwich, Identified.with_id, Identified.named, Identifier.new, Id.run, pure]

/-- A parameter of the reader is a measure, of the code space EPSG. -/
theorem s5_parameter (name code : String) (v : α) (u : UnitOfMeasure α) :
    wkt_import.parameter name code v u = ⟨name, "EPSG", code, .Measure ⟨v, u⟩⟩ := rfl

/-- The two lists of geoid grids that GDAL writes by itself, spelled exactly so, and no other text. -/
theorem s5_gdal_geoid (name : String) :
    wkt_import.gdal_hardcoded_geoid (α := α) name = true ↔ name = "g2003conus.gtx,g2003alaska.gtx,g2003h01.gtx,g2003p01.gtx"
      ∨ name = "g2012a_conus.gtx,g2012a_alaska.gtx,g2012a_guam.gtx,g2012a_hawaii.gtx,g2012a_puertorico.gtx,g2012a_samoa.gtx" := by
  simp [wkt_import.gdal_hardcoded_geoid]

end ProjModel.S5Model
