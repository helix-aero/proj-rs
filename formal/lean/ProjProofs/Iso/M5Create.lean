import ProjProofs.Iso.BuildTables
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # `Conversion::create_*` by method name: the method found, and each argument under its parameter, in its unit -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjProofs.M5Create
open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.parammap ProjModel.Gen.iso19111.buildop
open ProjProofs.BuildIso

/-- The constructor succeeds: the method has this name and this EPSG code (0 for none, written as no code), is written with
this `+proj`, and the parameters are these, in this order, with these names and values. -/
def Built (r : Except FactoryError (Conversion ℝ)) (name : String) (code : ℤ) (proj : String)
    (l : List (String × ParameterValue ℝ)) : Prop :=
  ∃ c m, r = .ok c ∧ method_by_name (α := ℝ) name = some m ∧ m.proj_name = some proj ∧ c.method.name = name ∧
    c.method.code = (if code = 0 then "" else toString code) ∧ c.parameters.toList.map (fun p => (p.name, p.value)) = l

private noncomputable def row (name : String) : Option (String × ℤ × Option String × List String) :=
  (table.find? fun m => canon m.wkt2_name == canon name).map fun m =>
    (m.wkt2_name, m.epsg_code, m.proj_name, m.params.toList.map (·.wkt2_name))

private def rows : List (String × ℤ × String × List String) := [
  ("Equidistant Cylindrical", 1028, "eqc", ["Latitude of 1st standard parallel", "Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Mollweide", 0, "moll", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Orthographic", 9840, "ortho", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("American Polyconic", 9818, "poly", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Azimuthal Equidistant", 1125, "aeqd", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Bonne", 9827, "bonne", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Cassini-Soldner", 9806, "cass", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Equal Earth", 1078, "eqearth", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Equidistant Conic", 1119, "eqdc", ["Latitude of false origin", "Longitude of false origin", "Latitude of 1st standard parallel", "Latitude of 2nd standard parallel", "Easting at false origin", "Northing at false origin"]),
  ("Equidistant Cylindrical (Spherical)", 1029, "eqc", ["Latitude of 1st standard parallel", "Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Gall Stereographic", 0, "gall", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Gauss Schreiber Transverse Mercator", 0, "gstmerc", ["Latitude of natural origin", "Longitude of natural origin", "Scale factor at natural origin", "False easting", "False northing"]),
  ("Geostationary Satellite (Sweep X)", 0, "geos", ["Longitude of natural origin", "Satellite Height", "False easting", "False northing"]),
  ("Geostationary Satellite (Sweep Y)", 0, "geos", ["Longitude of natural origin", "Satellite Height", "False easting", "False northing"]),
  ("Gnomonic", 0, "gnom", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Goode Homolosine", 0, "goode", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Guam Projection", 9831, "aeqd", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Hotine Oblique Mercator Two Point Natural Origin", 0, "omerc", ["Latitude of projection centre", "Latitude of 1st point", "Longitude of 1st point", "Latitude of 2nd point", "Longitude of 2nd point", "Scale factor at projection centre", "Easting at projection centre", "Northing at projection centre"]),
  ("International Map of the World Polyconic", 0, "imw_p", ["Longitude of natural origin", "Latitude of 1st point", "Latitude of 2nd point", "False easting", "False northing"]),
  ("Interrupted Goode Homolosine", 0, "igh", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Lambert Azimuthal Equal Area", 9820, "laea", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Lambert Cylindrical Equal Area", 9835, "cea", ["Latitude of 1st standard parallel", "Longitude of natural origin", "False easting", "False northing"]),
  ("Lambert Cylindrical Equal Area (Spherical)", 9834, "cea", ["Latitude of 1st standard parallel", "Longitude of natural origin", "False easting", "False northing"]),
  ("Local Orthographic", 1130, "ortho", ["Latitude of projection centre", "Longitude of projection centre", "Azimuth at projection centre", "Scale factor at projection centre", "Easting at projection centre", "Northing at projection centre"]),
  ("Miller Cylindrical", 0, "mill", ["Longitude of natural origin", "False easting", "False northing"]),
  ("New Zealand Map Grid", 9811, "nzmg", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Oblique Stereographic", 9809, "sterea", ["Latitude of natural origin", "Longitude of natural origin", "Scale factor at natural origin", "False easting", "False northing"]),
  ("Quadrilateralized Spherical Cube", 0, "qsc", ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"]),
  ("Robinson", 0, "robin", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Sinusoidal", 0, "sinu", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Spherical Cross-Track Height", 0, "sch", ["Peg point latitude", "Peg point longitude", "Peg point heading", "Peg point height"]),
  ("Stereographic", 0, "stere", ["Latitude of natural origin", "Longitude of natural origin", "Scale factor at natural origin", "False easting", "False northing"]),
  ("Two Point Equidistant", 0, "tpeqd", ["Latitude of 1st point", "Longitude of 1st point", "Latitude of 2nd point", "Longitude of 2nd point", "False easting", "False northing"]),
  ("Van Der Grinten", 0, "vandg", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Vertical Perspective", 9838, "nsper", ["Latitude of topocentric origin", "Longitude of topocentric origin", "Ellipsoidal height of topocentric origin", "Viewpoint height", "False easting", "False northing"]),
  ("Wagner I", 0, "wag1", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Wagner II", 0, "wag2", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Wagner III", 0, "wag3", ["Latitude of true scale", "Longitude of natural origin", "False easting", "False northing"]),
  ("Wagner IV", 0, "wag4", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Wagner V", 0, "wag5", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Wagner VI", 0, "wag6", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Wagner VII", 0, "wag7", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Eckert I", 0, "eck1", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Eckert II", 0, "eck2", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Eckert III", 0, "eck3", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Eckert IV", 0, "eck4", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Eckert V", 0, "eck5", ["Longitude of natural origin", "False easting", "False northing"]),
  ("Eckert VI", 0, "eck6", ["Longitude of natural origin", "False easting", "False northing"])]

private theorem rows_ok : (rows.all fun r => row r.1 == some (r.1, r.2.1, some r.2.2.1, r.2.2.2)) = true := by
  unfold row rows table canon; decide +kernel

/-- `from_name` keeps the values in the order of the parameters of the method found. -/
private theorem from_name_built (props : OpProps) (name : String) (code : ℤ) (proj : String) (names : List String)
    (vals : List (ParameterValue ℝ)) (h : (name, code, proj, names) ∈ rows) (len : vals.length = names.length) :
    Built (Conversion.from_name props name vals.toArray) name code proj (names.zip vals) := by
  have a := List.all_eq_true.mp rows_ok _ h
  rw [beq_iff_eq] at a
  unfold row at a
  rw [Option.map_eq_some_iff] at a
  obtain ⟨m, h1, h2⟩ := a
  have h1' : method_by_name (α := ℝ) name = some m := by
    rw [method_by_name_first]
    simpa only [Option.map_some, Option.some_beq_some] using h1
  simp only [Prod.mk.injEq] at h2
  obtain ⟨e1, e2, e3, e4⟩ := h2
  have n : m.params.size = vals.length := by rw [len, ← e4, List.length_map, Array.length_toList]
  unfold Conversion.from_name
  rw [h1']
  simp only [Rs.okOr, bind, Except.bind, Conversion.from_mapped, mapped_method, List.size_toArray, n,
    ne_eq, not_true, ite_false, pure, Except.pure]
  refine ⟨_, m, rfl, h1', e3, e1, ?_, ?_⟩
  · rw [← e2]; rfl
  · simp only [Array.toList_map, Array.toList_zip, List.map_map]
    rw [← e4]
    clear h1 h1' n len e4
    generalize m.params.toList = ps
    induction ps generalizing vals with
    | nil => simp
    | cons p ps ih => cases vals with
      | nil => simp
      | cons v vs => simpa using ih vs

/-- The longitude of origin and the false offsets, in degrees and metres: fifteen pseudocylindrical and cylindrical projections. -/
theorem m5_long_only (props : OpProps) (lon fe fn : ℝ) :
    let l := [("Longitude of natural origin", .angle lon), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_mollweide props lon fe fn) "Mollweide" 0 "moll" l ∧
    Built (Conversion.create_equal_earth props lon fe fn) "Equal Earth" 1078 "eqearth" l ∧
    Built (Conversion.create_gall props lon fe fn) "Gall Stereographic" 0 "gall" l ∧
    Built (Conversion.create_goode_homolosine props lon fe fn) "Goode Homolosine" 0 "goode" l ∧
    Built (Conversion.create_interrupted_goode_homolosine props lon fe fn) "Interrupted Goode Homolosine" 0 "igh" l ∧
    Built (Conversion.create_miller_cylindrical props lon fe fn) "Miller Cylindrical" 0 "mill" l ∧
    Built (Conversion.create_robinson props lon fe fn) "Robinson" 0 "robin" l ∧
    Built (Conversion.create_sinusoidal props lon fe fn) "Sinusoidal" 0 "sinu" l ∧
    Built (Conversion.create_van_der_grinten props lon fe fn) "Van Der Grinten" 0 "vandg" l ∧
    Built (Conversion.create_wagner_i props lon fe fn) "Wagner I" 0 "wag1" l ∧
    Built (Conversion.create_wagner_ii props lon fe fn) "Wagner II" 0 "wag2" l ∧
    Built (Conversion.create_wagner_iv props lon fe fn) "Wagner IV" 0 "wag4" l ∧
    Built (Conversion.create_wagner_v props lon fe fn) "Wagner V" 0 "wag5" l ∧
    Built (Conversion.create_wagner_vi props lon fe fn) "Wagner VI" 0 "wag6" l ∧
    Built (Conversion.create_wagner_vii props lon fe fn) "Wagner VII" 0 "wag7" l := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact from_name_built _ "Mollweide" 0 "moll" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 1) rfl) rfl
  · exact from_name_built _ "Equal Earth" 1078 "eqearth" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 7) rfl) rfl
  · exact from_name_built _ "Gall Stereographic" 0 "gall" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 10) rfl) rfl
  · exact from_name_built _ "Goode Homolosine" 0 "goode" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 15) rfl) rfl
  · exact from_name_built _ "Interrupted Goode Homolosine" 0 "igh" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 19) rfl) rfl
  · exact from_name_built _ "Miller Cylindrical" 0 "mill" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 24) rfl) rfl
  · exact from_name_built _ "Robinson" 0 "robin" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 28) rfl) rfl
  · exact from_name_built _ "Sinusoidal" 0 "sinu" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 29) rfl) rfl
  · exact from_name_built _ "Van Der Grinten" 0 "vandg" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 33) rfl) rfl
  · exact from_name_built _ "Wagner I" 0 "wag1" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 35) rfl) rfl
  · exact from_name_built _ "Wagner II" 0 "wag2" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 36) rfl) rfl
  · exact from_name_built _ "Wagner IV" 0 "wag4" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 38) rfl) rfl
  · exact from_name_built _ "Wagner V" 0 "wag5" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 39) rfl) rfl
  · exact from_name_built _ "Wagner VI" 0 "wag6" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 40) rfl) rfl
  · exact from_name_built _ "Wagner VII" 0 "wag7" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 41) rfl) rfl

/-- Latitude and longitude of origin and the false offsets. -/
theorem m5_lat_long (props : OpProps) (lat lon fe fn : ℝ) :
    let l := [("Latitude of natural origin", .angle lat), ("Longitude of natural origin", .angle lon), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_orthographic props lat lon fe fn) "Orthographic" 9840 "ortho" l ∧
    Built (Conversion.create_american_polyconic props lat lon fe fn) "American Polyconic" 9818 "poly" l ∧
    Built (Conversion.create_azimuthal_equidistant props lat lon fe fn) "Azimuthal Equidistant" 1125 "aeqd" l ∧
    Built (Conversion.create_bonne props lat lon fe fn) "Bonne" 9827 "bonne" l ∧
    Built (Conversion.create_cassini_soldner props lat lon fe fn) "Cassini-Soldner" 9806 "cass" l ∧
    Built (Conversion.create_gnomonic props lat lon fe fn) "Gnomonic" 0 "gnom" l ∧
    Built (Conversion.create_guam_projection props lat lon fe fn) "Guam Projection" 9831 "aeqd" l ∧
    Built (Conversion.create_lambert_azimuthal_equal_area props lat lon fe fn) "Lambert Azimuthal Equal Area" 9820 "laea" l ∧
    Built (Conversion.create_new_zealand_mapping_grid props lat lon fe fn) "New Zealand Map Grid" 9811 "nzmg" l ∧
    Built (Conversion.create_quadrilateralized_spherical_cube props lat lon fe fn) "Quadrilateralized Spherical Cube" 0 "qsc" l := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact from_name_built _ "Orthographic" 9840 "ortho" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 2) rfl) rfl
  · exact from_name_built _ "American Polyconic" 9818 "poly" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 3) rfl) rfl
  · exact from_name_built _ "Azimuthal Equidistant" 1125 "aeqd" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 4) rfl) rfl
  · exact from_name_built _ "Bonne" 9827 "bonne" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 5) rfl) rfl
  · exact from_name_built _ "Cassini-Soldner" 9806 "cass" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 6) rfl) rfl
  · exact from_name_built _ "Gnomonic" 0 "gnom" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 14) rfl) rfl
  · exact from_name_built _ "Guam Projection" 9831 "aeqd" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 16) rfl) rfl
  · exact from_name_built _ "Lambert Azimuthal Equal Area" 9820 "laea" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 20) rfl) rfl
  · exact from_name_built _ "New Zealand Map Grid" 9811 "nzmg" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 25) rfl) rfl
  · exact from_name_built _ "Quadrilateralized Spherical Cube" 0 "qsc" ["Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 27) rfl) rfl

/-- The latitude given to the two cylindrical equal-area projections is their standard parallel, not a latitude of origin. -/
theorem m5_equal_area (props : OpProps) (lat lon fe fn : ℝ) :
    let l := [("Latitude of 1st standard parallel", .angle lat), ("Longitude of natural origin", .angle lon), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_lambert_cylindrical_equal_area props lat lon fe fn) "Lambert Cylindrical Equal Area" 9835 "cea" l ∧
    Built (Conversion.create_lambert_cylindrical_equal_area_spherical props lat lon fe fn) "Lambert Cylindrical Equal Area (Spherical)" 9834 "cea" l := by
  refine ⟨?_, ?_⟩
  · exact from_name_built _ "Lambert Cylindrical Equal Area" 9835 "cea" ["Latitude of 1st standard parallel", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 21) rfl) rfl
  · exact from_name_built _ "Lambert Cylindrical Equal Area (Spherical)" 9834 "cea" ["Latitude of 1st standard parallel", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 22) rfl) rfl

/-- Latitude and longitude of origin, scale and false offsets. -/
theorem m5_with_scale (props : OpProps) (lat lon k fe fn : ℝ) :
    let l := [("Latitude of natural origin", .angle lat), ("Longitude of natural origin", .angle lon), ("Scale factor at natural origin", .scale k), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_gauss_schreiber_transverse_mercator props lat lon k fe fn) "Gauss Schreiber Transverse Mercator" 0 "gstmerc" l ∧
    Built (Conversion.create_oblique_stereographic props lat lon k fe fn) "Oblique Stereographic" 9809 "sterea" l ∧
    Built (Conversion.create_stereographic props lat lon k fe fn) "Stereographic" 0 "stere" l := by
  refine ⟨?_, ?_, ?_⟩
  · exact from_name_built _ "Gauss Schreiber Transverse Mercator" 0 "gstmerc" ["Latitude of natural origin", "Longitude of natural origin", "Scale factor at natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .scale k, .length fe, .length fn] (List.mem_of_getElem? (i := 11) rfl) rfl
  · exact from_name_built _ "Oblique Stereographic" 9809 "sterea" ["Latitude of natural origin", "Longitude of natural origin", "Scale factor at natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .scale k, .length fe, .length fn] (List.mem_of_getElem? (i := 26) rfl) rfl
  · exact from_name_built _ "Stereographic" 0 "stere" ["Latitude of natural origin", "Longitude of natural origin", "Scale factor at natural origin", "False easting", "False northing"] [.angle lat, .angle lon, .scale k, .length fe, .length fn] (List.mem_of_getElem? (i := 31) rfl) rfl

/-- The equidistant cylindrical projections take the standard parallel, and have the equator as the latitude of origin. -/
theorem m5_equirectangular (props : OpProps) (lat lon fe fn : ℝ) :
    let l := [("Latitude of 1st standard parallel", .angle lat), ("Latitude of natural origin", .angle 0.0), ("Longitude of natural origin", .angle lon), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_equidistant_cylindrical props lat lon fe fn) "Equidistant Cylindrical" 1028 "eqc" l ∧
    Built (Conversion.create_equidistant_cylindrical_spherical props lat lon fe fn) "Equidistant Cylindrical (Spherical)" 1029 "eqc" l := by
  refine ⟨?_, ?_⟩
  · exact from_name_built _ "Equidistant Cylindrical" 1028 "eqc" ["Latitude of 1st standard parallel", "Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle 0.0, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 0) rfl) rfl
  · exact from_name_built _ "Equidistant Cylindrical (Spherical)" 1029 "eqc" ["Latitude of 1st standard parallel", "Latitude of natural origin", "Longitude of natural origin", "False easting", "False northing"] [.angle lat, .angle 0.0, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 9) rfl) rfl

/-- The two geostationary views differ by the name of the method only: longitude, height and offsets are the same. -/
theorem m5_geostationary (props : OpProps) (lon h fe fn : ℝ) :
    let l := [("Longitude of natural origin", .angle lon), ("Satellite Height", .length h), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_geostationary_satellite_sweep_x props lon h fe fn) "Geostationary Satellite (Sweep X)" 0 "geos" l ∧
    Built (Conversion.create_geostationary_satellite_sweep_y props lon h fe fn) "Geostationary Satellite (Sweep Y)" 0 "geos" l := by
  refine ⟨?_, ?_⟩
  · exact from_name_built _ "Geostationary Satellite (Sweep X)" 0 "geos" ["Longitude of natural origin", "Satellite Height", "False easting", "False northing"] [.angle lon, .length h, .length fe, .length fn] (List.mem_of_getElem? (i := 12) rfl) rfl
  · exact from_name_built _ "Geostationary Satellite (Sweep Y)" 0 "geos" ["Longitude of natural origin", "Satellite Height", "False easting", "False northing"] [.angle lon, .length h, .length fe, .length fn] (List.mem_of_getElem? (i := 13) rfl) rfl

/-- The equidistant conic is EPSG:1119, with a false origin and two standard parallels. -/
theorem m5_equidistant_conic (props : OpProps) (lat lon p1 p2 e n : ℝ) :
    let l := [("Latitude of false origin", .angle lat), ("Longitude of false origin", .angle lon), ("Latitude of 1st standard parallel", .angle p1), ("Latitude of 2nd standard parallel", .angle p2), ("Easting at false origin", .length e), ("Northing at false origin", .length n)]
    Built (Conversion.create_equidistant_conic props lat lon p1 p2 e n) "Equidistant Conic" 1119 "eqdc" l := by
  exact from_name_built _ "Equidistant Conic" 1119 "eqdc" ["Latitude of false origin", "Longitude of false origin", "Latitude of 1st standard parallel", "Latitude of 2nd standard parallel", "Easting at false origin", "Northing at false origin"] [.angle lat, .angle lon, .angle p1, .angle p2, .length e, .length n] (List.mem_of_getElem? (i := 8) rfl) rfl

/-- The oblique Mercator by two points of the axis. -/
theorem m5_hotine_two_points (props : OpProps) (lat p1 l1 p2 l2 k e n : ℝ) :
    let l := [("Latitude of projection centre", .angle lat), ("Latitude of 1st point", .angle p1), ("Longitude of 1st point", .angle l1), ("Latitude of 2nd point", .angle p2), ("Longitude of 2nd point", .angle l2), ("Scale factor at projection centre", .scale k), ("Easting at projection centre", .length e), ("Northing at projection centre", .length n)]
    Built (Conversion.create_hotine_oblique_mercator_two_point_natural_origin props lat p1 l1 p2 l2 k e n) "Hotine Oblique Mercator Two Point Natural Origin" 0 "omerc" l := by
  exact from_name_built _ "Hotine Oblique Mercator Two Point Natural Origin" 0 "omerc" ["Latitude of projection centre", "Latitude of 1st point", "Longitude of 1st point", "Latitude of 2nd point", "Longitude of 2nd point", "Scale factor at projection centre", "Easting at projection centre", "Northing at projection centre"] [.angle lat, .angle p1, .angle l1, .angle p2, .angle l2, .scale k, .length e, .length n] (List.mem_of_getElem? (i := 17) rfl) rfl

/-- The International Map of the World polyconic, by its longitude and its two parallels. -/
theorem m5_imw (props : OpProps) (lon p1 p2 fe fn : ℝ) :
    let l := [("Longitude of natural origin", .angle lon), ("Latitude of 1st point", .angle p1), ("Latitude of 2nd point", .angle p2), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_international_map_world_polyconic props lon p1 p2 fe fn) "International Map of the World Polyconic" 0 "imw_p" l := by
  exact from_name_built _ "International Map of the World Polyconic" 0 "imw_p" ["Longitude of natural origin", "Latitude of 1st point", "Latitude of 2nd point", "False easting", "False northing"] [.angle lon, .angle p1, .angle p2, .length fe, .length fn] (List.mem_of_getElem? (i := 18) rfl) rfl

/-- The local orthographic projection, with its azimuth and its scale. -/
theorem m5_local_orthographic (props : OpProps) (lat lon az k e n : ℝ) :
    let l := [("Latitude of projection centre", .angle lat), ("Longitude of projection centre", .angle lon), ("Azimuth at projection centre", .angle az), ("Scale factor at projection centre", .scale k), ("Easting at projection centre", .length e), ("Northing at projection centre", .length n)]
    Built (Conversion.create_local_orthographic props lat lon az k e n) "Local Orthographic" 1130 "ortho" l := by
  exact from_name_built _ "Local Orthographic" 1130 "ortho" ["Latitude of projection centre", "Longitude of projection centre", "Azimuth at projection centre", "Scale factor at projection centre", "Easting at projection centre", "Northing at projection centre"] [.angle lat, .angle lon, .angle az, .scale k, .length e, .length n] (List.mem_of_getElem? (i := 23) rfl) rfl

/-- The spherical cross-track height, by its peg point. -/
theorem m5_cross_track (props : OpProps) (lat lon hd h : ℝ) :
    let l := [("Peg point latitude", .angle lat), ("Peg point longitude", .angle lon), ("Peg point heading", .angle hd), ("Peg point height", .length h)]
    Built (Conversion.create_spherical_cross_track_height props lat lon hd h) "Spherical Cross-Track Height" 0 "sch" l := by
  exact from_name_built _ "Spherical Cross-Track Height" 0 "sch" ["Peg point latitude", "Peg point longitude", "Peg point heading", "Peg point height"] [.angle lat, .angle lon, .angle hd, .length h] (List.mem_of_getElem? (i := 30) rfl) rfl

/-- The two-point equidistant projection, by its two points. -/
theorem m5_two_points (props : OpProps) (p1 l1 p2 l2 fe fn : ℝ) :
    let l := [("Latitude of 1st point", .angle p1), ("Longitude of 1st point", .angle l1), ("Latitude of 2nd point", .angle p2), ("Longitude of 2nd point", .angle l2), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_two_point_equidistant props p1 l1 p2 l2 fe fn) "Two Point Equidistant" 0 "tpeqd" l := by
  exact from_name_built _ "Two Point Equidistant" 0 "tpeqd" ["Latitude of 1st point", "Longitude of 1st point", "Latitude of 2nd point", "Longitude of 2nd point", "False easting", "False northing"] [.angle p1, .angle l1, .angle p2, .angle l2, .length fe, .length fn] (List.mem_of_getElem? (i := 32) rfl) rfl

/-- The vertical perspective, with the height of the origin and that of the viewpoint, in this order. -/
theorem m5_vertical_perspective (props : OpProps) (lat lon h v fe fn : ℝ) :
    let l := [("Latitude of topocentric origin", .angle lat), ("Longitude of topocentric origin", .angle lon), ("Ellipsoidal height of topocentric origin", .length h), ("Viewpoint height", .length v), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_vertical_perspective props lat lon h v fe fn) "Vertical Perspective" 9838 "nsper" l := by
  exact from_name_built _ "Vertical Perspective" 9838 "nsper" ["Latitude of topocentric origin", "Longitude of topocentric origin", "Ellipsoidal height of topocentric origin", "Viewpoint height", "False easting", "False northing"] [.angle lat, .angle lon, .length h, .length v, .length fe, .length fn] (List.mem_of_getElem? (i := 34) rfl) rfl

/-- Wagner III has a latitude of true scale before its longitude. -/
theorem m5_wagner_iii (props : OpProps) (ts lon fe fn : ℝ) :
    let l := [("Latitude of true scale", .angle ts), ("Longitude of natural origin", .angle lon), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_wagner_iii props ts lon fe fn) "Wagner III" 0 "wag3" l := by
  exact from_name_built _ "Wagner III" 0 "wag3" ["Latitude of true scale", "Longitude of natural origin", "False easting", "False northing"] [.angle ts, .angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 37) rfl) rfl

/-- The six Eckert projections, by their number; any other number is refused. -/
theorem m5_eckert (props : OpProps) (lon fe fn : ℝ) :
    let l := [("Longitude of natural origin", .angle lon), ("False easting", .length fe), ("False northing", .length fn)]
    Built (Conversion.create_eckert props 1 lon fe fn) "Eckert I" 0 "eck1" l ∧
    Built (Conversion.create_eckert props 2 lon fe fn) "Eckert II" 0 "eck2" l ∧
    Built (Conversion.create_eckert props 3 lon fe fn) "Eckert III" 0 "eck3" l ∧
    Built (Conversion.create_eckert props 4 lon fe fn) "Eckert IV" 0 "eck4" l ∧
    Built (Conversion.create_eckert props 5 lon fe fn) "Eckert V" 0 "eck5" l ∧
    Built (Conversion.create_eckert props 6 lon fe fn) "Eckert VI" 0 "eck6" l ∧
    ∀ w : ℤ, w < 1 ∨ 6 < w → Conversion.create_eckert props w lon fe fn = .error (.Invalid "Eckert projection number must be 1 to 6") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact from_name_built _ "Eckert I" 0 "eck1" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 42) rfl) rfl
  · exact from_name_built _ "Eckert II" 0 "eck2" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 43) rfl) rfl
  · exact from_name_built _ "Eckert III" 0 "eck3" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 44) rfl) rfl
  · exact from_name_built _ "Eckert IV" 0 "eck4" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 45) rfl) rfl
  · exact from_name_built _ "Eckert V" 0 "eck5" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 46) rfl) rfl
  · exact from_name_built _ "Eckert VI" 0 "eck6" ["Longitude of natural origin", "False easting", "False northing"] [.angle lon, .length fe, .length fn] (List.mem_of_getElem? (i := 47) rfl) rfl
  · intro w h
    unfold Conversion.create_eckert
    split <;> first | omega | rfl

/-- `create_by_name` refuses a name that no method has, and a count of values that is not that of the method. -/
theorem m5_by_name (props : OpProps) (name : String) (vals : Array (ParameterValue ℝ)) :
    (method_by_name (α := ℝ) name = none →
      Conversion.create_by_name props name vals = .error (.Invalid ("unknown operation method " ++ name))) ∧
    (∀ m, method_by_name (α := ℝ) name = some m → vals.size ≠ m.params.size →
      Conversion.create_by_name props name vals = .error (.Invalid "Inconsistent number of parameters and parameter values")) := by
  unfold Conversion.create_by_name Conversion.from_name
  constructor
  · intro h; rw [h]; rfl
  · intro m h n
    rw [h]
    have n' : Int.ofNat vals.size ≠ Int.ofNat m.params.size := fun e => n (Int.ofNat_inj.mp e)
    simp only [Rs.okOr, bind, Except.bind, Conversion.from_mapped, mapped_method, n', ne_eq, not_false_iff, ite_true]
    rfl

end ProjProofs.M5Create
