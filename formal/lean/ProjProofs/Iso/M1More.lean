import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s16

/-! # `iso19111::model` and `equiv`: remaining constructors and readers -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.model

open LotC Gen.iso19111.equiv

/-- With three components, the lax constructor of a compound system accepts and refuses what the strict one does. -/
theorem m1_lax_three (n : String) (a b c : Crs ℝ) (db : Option (factory.DatabaseContext ℝ)) :
    CompoundCRS.create_lax_with_database n #[a, b, c] db = (CompoundCRS.create n #[a, b, c]).map Crs.Compound := by
  unfold CompoundCRS.create_lax_with_database CompoundCRS.create_lax_with_database.once
  cases h : CompoundCRS.create n #[a, b, c] <;> simp [h, bind, Except.bind, pure, Except.pure, Except.map, Rs.idx]

/-- The name and identifiers of a datum are those of the frame it holds. -/
theorem m1_datum_fields (f : GeodeticReferenceFrame ℝ) (v : VerticalReferenceFrame ℝ) (e : EngineeringDatum ℝ) :
    (Datum.Geodetic f).name = f.name ∧ (Datum.Vertical v).name = v.name ∧ (Datum.Engineering e).name = e.name ∧
    (Datum.Geodetic f).identifiers = f.identifiers ∧ (Datum.Vertical v).identifiers = v.identifiers ∧ (Datum.Engineering e).identifiers = e.identifiers :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A frame of EPSG has its name and one identifier, in the space EPSG, when its code is written. -/
theorem m1_epsg_frame (n c : String) (e : Ellipsoid ℝ) (p : PrimeMeridian ℝ) (h : c ≠ "") : (GeodeticReferenceFrame.epsg n c e p).name = n ∧
    (GeodeticReferenceFrame.epsg n c e p).identifiers = #[Identifier.new (α := ℝ) "EPSG" c] ∧ (GeodeticReferenceFrame.epsg n c e p).domains = #[] ∧
    (GeodeticReferenceFrame.epsg n c e p).publication_date = none := by
  simp [GeodeticReferenceFrame.epsg, GeodeticReferenceFrame.name, GeodeticReferenceFrame.identifiers, GeodeticReferenceFrame.domains,
    GeodeticReferenceFrame.publication_date, Identified.with_id, Identified.named, h]

/-- The built-in ellipsoids WGS 84 and GRS 80 have the codes 7030 and 7019 of EPSG. -/
theorem m1_ellipsoid_codes : (Ellipsoid.wgs84 (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "7030"] ∧
    (Ellipsoid.grs80 (α := ℝ)).identifiers = #[Identifier.new (α := ℝ) "EPSG" "7019"] ∧
    (Ellipsoid.wgs84 (α := ℝ)).name = "WGS 84" ∧ (Ellipsoid.grs80 (α := ℝ)).name = "GRS 1980" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Ellipsoid.wgs84, Ellipsoid.grs80, Ellipsoid.flattened, Ellipsoid.identifiers, Ellipsoid.name, Identified.with_id, Identified.named]

/-- The built-in coordinate systems have no identifier, and those of a coordinate system are read whatever its kind. -/
theorem m1_cs_identifiers (e : EllipsoidalCS ℝ) (c : CartesianCS ℝ) (v : VerticalCS ℝ) (u : UnitOfMeasure ℝ) :
    (CoordinateSystem.Ellipsoidal e).identifiers = e.identifiers ∧ (CoordinateSystem.Cartesian c).identifiers = c.identifiers ∧
    (CoordinateSystem.Vertical v).identifiers = v.identifiers ∧ (CartesianCS.create_easting_northing u).identifiers = #[] ∧
    (EllipsoidalCS.create_latitude_longitude u).identifiers = #[] ∧ (VerticalCS.create_gravity_related_height u).identifiers = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What a geodetic system answers for a geocentric one is what the geocentric one answers. -/
theorem m1_geocentric (g : GeocentricCRS ℝ) : (GeodeticCRS.Geocentric g).name = g.name ∧ (GeodeticCRS.Geocentric g).identifiers = g.identifiers ∧
    (GeodeticCRS.Geocentric g).domains = g.domains ∧ (GeodeticCRS.Geocentric g).datum = g.datum' ∧
    (GeodeticCRS.Geocentric g).coordinate_system = .Cartesian g.coordinate_system' := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A frame that is not in a registry gives no official name: two names are then never equivalent through its identifier. -/
theorem m1_names_without_identifier (f : GeodeticReferenceFrame ℝ) (a b : String) (db : factory.DatabaseContext ℝ) (h : f.identifiers = #[]) :
    names_equivalent_by_identifier f a b db = false := by
  unfold names_equivalent_by_identifier
  simp [h, Rs.getO]

/-- A name that agrees with the official one of the identifier is equivalent to itself, whatever the aliases of the database. -/
theorem m1_names_by_identifier_self (f : GeodeticReferenceFrame ℝ) (a : String) (db : factory.DatabaseContext ℝ) (i : Identifier)
    (h : Rs.getO f.identifiers 0 = some i)
    (k : equivalent_name_bigger_differences (α := ℝ) a (db.object_name "geodetic_datum" (i.code_space' (α := ℝ)) (i.code' (α := ℝ))) = true) :
    names_equivalent_by_identifier f a a db = true := by
  unfold names_equivalent_by_identifier
  simp only [h, id_run, id_pure, id_bind, k, Bool.true_or, Bool.and_self]

/-- A dynamic frame read through `Deref` is the frame it converts to, with its epoch and its ellipsoid. -/
theorem m1_frame_dynamic_deref (n : String) (e : Ellipsoid ℝ) (a m : Option String) (p : PrimeMeridian ℝ) (t : ℝ) :
    (DynamicGeodeticReferenceFrame.create n e a p t m).deref =
      GeodeticReferenceFrame.from_DynamicGeodeticReferenceFrame (DynamicGeodeticReferenceFrame.create n e a p t m) ∧
    (DynamicGeodeticReferenceFrame.create n e a p t m).deref.frame_reference_epoch = some t ∧
    (DynamicGeodeticReferenceFrame.create n e a p t m).deref.ellipsoid' = e := by
  cases a <;> cases m <;> exact ⟨rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.model
