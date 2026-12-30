import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.projstring.s06

/-! # `iso19111::projstring`: axes, units and refusals of the PROJ strings of a CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- The direction of each slot of `+order` for a CRS: 1 is east, -1 west, 2 north, -2 south, in the unit given; 3 is refused. -/
theorem m5_axis_for_slot (u : UnitOfMeasure α) (k : AxisKind) :
    (∃ a, axis_for_slot "1" u k = .ok a ∧ a.direction = "east" ∧ a.unit = u) ∧
    (∃ a, axis_for_slot "-1" u k = .ok a ∧ a.direction = "west" ∧ a.unit = u) ∧
    (∃ a, axis_for_slot "2" u k = .ok a ∧ a.direction = "north" ∧ a.unit = u) ∧
    (∃ a, axis_for_slot "-2" u k = .ok a ∧ a.direction = "south" ∧ a.unit = u) ∧
    axis_for_slot "3" u k = .error (.Invalid "Unhandled order=3") := by
  cases k <;> exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, rfl⟩

/-- Without `+order` the axes are east then north, whatever the unit. -/
theorem m5_axis_pair_default (u : UnitOfMeasure α) (k : AxisKind) :
    ∃ a b, axis_pair none u k = .ok #[a, b] ∧ a.direction = "east" ∧ b.direction = "north" ∧ a.unit = u ∧ b.unit = u := by
  obtain ⟨⟨a, ha, da, ua⟩, _, ⟨b, hb, db, ub⟩, _⟩ := m5_axis_for_slot u k
  refine ⟨a, b, ?_, da, db, ua, ub⟩
  have e : axis_pair none u k = Rs.sequence (#["1", "2"].map fun s => axis_for_slot s u k) := by
    unfold axis_pair
    simp only [show ¬ Int.ofNat (#["1", "2"] : Array String).size < (2 : Int) by decide, ite_false]
    rfl
  rw [e, show (#["1", "2"].map fun s => axis_for_slot s u k) = #[axis_for_slot "1" u k, axis_for_slot "2" u k] by simp, ha, hb]; rfl

/-- An order with fewer than two slots is refused, by name. -/
theorem m5_axis_pair_short (o : String) (u : UnitOfMeasure α) (k : AxisKind) (h : (Rs.split o (Rs.pChar ',')).size < 2) :
    axis_pair (some o) u k = .error (.Invalid ("Unhandled order=" ++ o)) := by
  unfold axis_pair
  have h' : Int.ofNat (Rs.split o (Rs.pChar ',')).size < (2 : Int) := by simpa using (by omega : ((Rs.split o (Rs.pChar ',')).size : Int) < 2)
  simp only [h', ite_true]; rfl

/-- A pipeline without axis step has no order; an inverted axis step is refused, and so is an order with one slot. -/
theorem m5_swap_order (s : Array PipeStep) (i : Int) :
    swap_order (α := α) s none = .ok none ∧
    ((Rs.idx s i).inverted = true → swap_order (α := α) s (some i) = .error (.Invalid "Unhandled +inv for +proj=axisswap")) ∧
    ((Rs.idx s i).inverted = false → 2 ≤ (Rs.split (step_value (α := α) (Rs.idx s i) "order") (Rs.pChar ',')).size →
      swap_order (α := α) s (some i) = .ok (some (step_value (α := α) (Rs.idx s i) "order"))) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h; unfold swap_order; simp only [h, ite_true]; rfl
  · intro h k; unfold swap_order
    have k' : ¬ Int.ofNat (Rs.split (step_value (α := α) (Rs.idx s i) "order") (Rs.pChar ',')).size < (2 : Int) := by
      generalize (Rs.split (step_value (α := α) (Rs.idx s i) "order") (Rs.pChar ',')).size = n at k ⊢
      show ¬ ((n : Int) < 2)
      omega
    simp only [h, k', Bool.false_eq_true, ite_false]; rfl

/-- The linear units read from `+xy_out`: the four names, a number of metres, and nothing else. -/
theorem m5_xy_out (t : String) :
    (unit_from_xy_out "m" : Except FactoryError (UnitOfMeasure α)) = .ok (UnitOfMeasure.new "metre" 1.0 .Linear) ∧
    (unit_from_xy_out "km" : Except FactoryError (UnitOfMeasure α)) = .ok (UnitOfMeasure.new "kilometre" 1000.0 .Linear) ∧
    (unit_from_xy_out "ft" : Except FactoryError (UnitOfMeasure α)) = .ok (UnitOfMeasure.new "foot" 0.3048 .Linear) ∧
    (unit_from_xy_out "us-ft" : Except FactoryError (UnitOfMeasure α)) = .ok (UnitOfMeasure.new "US survey foot" 0.304800609601219 .Linear) ∧
    (t ∉ ["km", "m", "ft", "us-ft"] → (Rs.parseF t : Except Unit α) = .error () →
      (unit_from_xy_out t : Except FactoryError (UnitOfMeasure α)) = .error (.Invalid "unhandled values for xy_in and/or xy_out")) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h k
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold unit_from_xy_out
  split <;> first | exact absurd rfl (by assumption) | (rw [k]; rfl)

/-- A linear unit is written by its PROJ name when it has one, by its size in metres otherwise; a scale or time unit has no name. -/
theorem m5_unit_names (u : UnitOfMeasure α) :
    (∀ n, projections.conversions.linear_proj_unit u.conversion_to_si = some n → linear_out_name u = n ∧ (u.kind = .Linear → proj_unit_name u = some n)) ∧
    (projections.conversions.linear_proj_unit u.conversion_to_si = none → linear_out_name u = wkt.format_g u.conversion_to_si 15) ∧
    (u.kind = .Scale → proj_unit_name u = none) := by
  unfold linear_out_name proj_unit_name UnitOfMeasure.conversion_to_si UnitOfMeasure.kind'
  refine ⟨fun n h => ⟨by rw [h]; rfl, fun k => by rw [k]; exact h⟩, fun h => by rw [h]; rfl, fun k => by rw [k]⟩

/-- A definition whose kind is not known keeps all its tokens. -/
theorem m5_extension_tokens (p : String) (t : Array (String × String)) : extension_tokens (α := α) none p t = t := rfl

/-- The geographic CRS of a CRS: itself, also as a geodetic one; none for a projected, vertical or geocentric one. -/
theorem m5_geographic_of (g : GeographicCRS α) (p : ProjectedCRS α) (v : VerticalCRS α) (c : GeocentricCRS α) :
    geographic_of (.Geographic g) = some g ∧ geographic_of (.Geodetic (.Geographic g)) = some g ∧
    geographic_of (.Projected p) = none ∧ geographic_of (.Vertical v) = none ∧ geographic_of (.Geodetic (.Geocentric c)) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The PROJ name of a datum by its EPSG code goes before the search by ellipsoid, for a frame and for an ensemble. -/
theorem m5_datum_code (d : GeodeticReferenceFrame α) (e : DatumEnsemble α) (c t : String) (h : proj_datum_name (α := α) c = some t) :
    (epsg_code (α := α) d.identifiers = some c → datum_code_token d = some t) ∧
    (epsg_code (α := α) e.identifiers = some c → ensemble_code_token e = some t) := by
  constructor
  · intro k; unfold datum_code_token; rw [k, Option.bind_some, h]
  · intro k; unfold ensemble_code_token; rw [k, Option.bind_some, h]

/-- A named meridian is one of the list, and its longitude is that of the list within 1e-10 rad. -/
theorem m5_pm_name (r : ℝ) (n : String) (h : well_known_pm_name r = some n) :
    ∃ d : ℝ, (n, d) ∈ (PRIME_MERIDIANS : Array (String × ℝ)) ∧ |r - Rs.toRadians d| < 1.0e-10 := by
  unfold well_known_pm_name at h
  obtain ⟨⟨a, d⟩, e, k⟩ := Option.map_eq_some_iff.mp h
  cases k
  refine ⟨d, Array.mem_of_find?_eq_some e, ?_⟩
  have := Array.find?_some e
  simpa using this

/-- Greenwich is written by nothing at all: no `+pm`, and `+proj=noop` alone. -/
theorem m5_greenwich_string (m : PrimeMeridian ℝ) (h : m.longitude.si_value = 0) :
    prime_meridian_params m = none ∧ m.export_to_proj_string = "+proj=noop" := by
  have p : prime_meridian_params m = none := by
    unfold prime_meridian_params prime_meridian_radians_params PrimeMeridian.longitude'
    have z : Num.eq m.longitude.si_value (0.0 : ℝ) := (h.trans zero_lit.symm : m.longitude.si_value = 0.0)
    simp only [z, ite_true]; rfl
  refine ⟨p, ?_⟩
  unfold PrimeMeridian.export_to_proj_string prime_meridian_proj
  rw [p]; rfl

/-- The datum of a geocentric CRS goes before its ensemble. -/
theorem m5_geocentric_datum (g : GeocentricCRS α) (f : GeodeticReferenceFrame α) (h : g.datum = some f) : g.frame = some f := by
  unfold GeocentricCRS.frame; rw [h]; rfl

/-- West-south axes belong to two methods only, Krovak (9819) and Modified Krovak (1042). -/
theorem m5_west_south (p : ProjectedCRS α) (h : p.conversion.method.code ≠ "9819") (h' : p.conversion.method.code ≠ "1042") :
    p.has_west_south_axes = false := by
  unfold ProjectedCRS.has_west_south_axes ProjectedCRS.deriving_conversion Conversion.method' OperationMethod.code'
  rw [Bool.and_eq_false_iff]; left
  split <;> simp_all

/-- Pseudo-Mercator is recognised by EPSG:1024 or by the name of the conversion, and by nothing else. -/
theorem m5_pseudo_mercator (p : ProjectedCRS α) (h : p.conversion.method.code ≠ "1024")
    (h' : Rs.eqIgnoreCase p.conversion.name "Popular Visualisation Mercator" = false) : p.pseudo_mercator_proj = none := by
  unfold ProjectedCRS.pseudo_mercator_proj ProjectedCRS.deriving_conversion Conversion.method' OperationMethod.code'
  simp only [h, h', decide_false, Bool.and_false, Bool.false_eq_true, not_false_iff, and_self, ite_true]

/-- The PROJ string kept with a pole rotation goes before the one built from its parameters. -/
theorem m5_pole_text (c : Conversion α) (t : String) (h : c.identified.extension_proj4 = some t) : pole_text c = some t := by
  unfold pole_text; rw [h]; rfl

/-- The export through the string of PROJ is left out when neither CRS has one. -/
theorem m5_no_extension (s t : Crs α) (h : has_proj_extension s t = false) : operation_from_proj_extensions s t = .ok none := by
  unfold operation_from_proj_extensions
  simp only [h, Bool.false_eq_true, not_false_iff, ite_true]; rfl

/-- A projection on a spherical source is refused when its base CRS is geographic or geocentric. -/
theorem m5_spherical_source (s : SphericalGeodeticCRS α) (p : ProjectedCRS α) (g : GeographicCRS α) (h : p.base_crs = .Geographic g) :
    spherical_source_projection s p = .error (.Format "the projected CRS base is not spherical") := by
  unfold spherical_source_projection; rw [h]; rfl

/-- The names of projections of PROJ: `merc` is one, a wrong spelling is not. -/
theorem m5_pj_list : is_pj_list_name (α := α) "merc" = true ∧ is_pj_list_name (α := α) "Merc" = false ∧
    is_pj_list_name (α := α) "mercator" = false := by
  unfold is_pj_list_name PJ_LIST_NAMES; decide +kernel

/-- The keys that choose between two methods of one `+proj`; another projection has none. -/
theorem m5_selectors (t : Array (String × String)) :
    selector_keys (α := α) "tmerc" t = #["approx"] ∧ selector_keys (α := α) "lcc" t = #["lat_0", "lat_1", "lat_2", "k"] ∧
    selector_keys (α := α) "utm" t = #["zone", "south"] ∧ selector_keys (α := α) "robin" t = #[] := ⟨rfl, rfl, rfl, rfl⟩

/-- A vertical CRS without geoid is its unit, by name, then `+no_defs +type=crs`; with a grid the grid stands first. -/
theorem m5_vertical (c : VerticalCRS α) (n g : String) (x : ProjExtras α) (h : proj_unit_name c.coordinate_system.axis.unit = some n) :
    (x.geoid_grid = none → vertical_proj c x = Rs.join #["+vunits=" ++ n, "+no_defs", "+type=crs"] " ") ∧
    (x.geoid_grid = some g → x.geoid_crs = "" →
      vertical_proj c x = Rs.join #["+geoidgrids=" ++ g, "+vunits=" ++ n, "+no_defs", "+type=crs"] " ") := by
  have h' : proj_unit_name c.coordinate_system'.axis'.unit' = some n := h
  unfold vertical_proj
  constructor
  · intro k; simp only [Id.run, pure, bind, k, h']; rfl
  · intro k l; simp only [Id.run, pure, bind, k, l, h']; rfl

end ProjModel.Gen.iso19111.projstring
