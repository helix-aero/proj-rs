import ProjProofs.Reals
import ProjProofs.Iso.TxWktNode
import ProjModel.Gen.iso19111.wkt.niche.s16
import ProjModel.Gen.iso19111.wkt.niche.s03
import ProjModel.Gen.iso19111.wkt.niche.s02
import ProjModel.Gen.iso19111.wkt.s20

/-! # Small parts of the WKT writer, and what it refuses -/

namespace ProjModel.M4Writer

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt

variable {α : Type} [Num α]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Settings -/

/-- Each setting changes what it names and nothing else; the last call wins, and two different settings commute. -/
theorem m4_settings (f : WktFormatter α) (l m : WktLines) (w : Int) (r : OutputAxisRule) (s : WktStrictness)
    (p : LinunitPolicy) (e : EllipsoidalHeightPolicy) :
    (WktFormatter.set_lines (α := α) (WktFormatter.set_lines (α := α) f l).1 m).1 = (WktFormatter.set_lines (α := α) f m).1 ∧
    (WktFormatter.set_indentation_width (α := α) (WktFormatter.set_lines (α := α) f l).1 w).1 =
      (WktFormatter.set_lines (α := α) (WktFormatter.set_indentation_width (α := α) f w).1 l).1 ∧
    (WktFormatter.set_output_axis (α := α) f r).1.output_axis = r ∧
    ((WktFormatter.set_strictness (α := α) f s).1.strict = true ↔ s = .Strict) ∧
    ((WktFormatter.set_linunit (α := α) f p).1.allow_linunit = true ↔ p = .Allow) ∧
    ((WktFormatter.set_ellipsoidal_height (α := α) f e).1.allow_ellipsoidal_height = true ↔ e = .AllowAsVertical) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    simp [WktFormatter.set_strictness, WktFormatter.set_linunit, WktFormatter.set_ellipsoidal_height, Id.run, pure]

/-- The indentation adds spaces only. -/
theorem m4_indent (f : WktFormatter α) : ∃ n : Nat, WktFormatter.write_indent (α := α) f =
    { f with result := f.result ++ String.ofList (List.replicate n ' ') } := by
  simp only [WktFormatter.write_indent, Id.run, pure, Array.toList_replicate]
  exact ⟨_, rfl⟩

/-! ## Names and types -/

/-- The edition of 2015 has one word for all the temporal axes. -/
theorem m4_temporal_2015 (c : niche.TemporalCS α) (f : WktFormatter α) (h : f.keywords_2019 = false) :
    cs_wkt2_type (α := α) (.Temporal c) f = "temporal" := by
  simp [cs_wkt2_type, Id.run, pure, h]

/-- In the edition of 2019 the word is that of the kind of the temporal axes, and the three words differ. -/
theorem m4_temporal_2019 (c d : niche.TemporalCS α) (f : WktFormatter α) (h : f.keywords_2019 = true) :
    cs_wkt2_type (α := α) (.Temporal c) f = cs_wkt2_type (α := α) (.Temporal d) f ↔
      niche.TemporalCS.kind' (α := α) c = niche.TemporalCS.kind' (α := α) d := by
  simp only [cs_wkt2_type, Id.run, pure, h, not_true_eq_false, ite_false]
  cases niche.TemporalCS.kind' (α := α) c <;> cases niche.TemporalCS.kind' (α := α) d <;> simp

/-- The name of a parameter in a method without a table is its own name. -/
theorem m4_own_name (r : Parameter α) : wkt1_parameter_name (α := α) none r = some r.name := rfl

/-- A number without an exponent and without a point is written as it is. -/
theorem m4_no_zeros (t : String) (h : Rs.find t (Rs.pAny #['e', 'E']) = none) (k : Rs.contains t (Rs.pChar '.') = false) :
    strip_trailing_zeros (α := α) t = t := by
  simp only [strip_trailing_zeros, Id.run, pure, h, strip_fixed, k, Bool.false_eq_true, ite_false]

/-- Only a number with an `e` gets the exponent of C. -/
theorem m4_c_exponent (t : String) (h : Rs.splitOnce t (Rs.pChar 'e') = none) : c_exponent (α := α) t = t := by
  simp only [c_exponent, Id.run, pure, h]

/-- The exponent has a sign and at least two digits. -/
theorem m4_c_exponent_examples : c_exponent (α := ℝ) "1.5e-7" = "1.5e-07" ∧ c_exponent (α := ℝ) "2e21" = "2e+21" ∧
    c_exponent (α := ℝ) "1e-100" = "1e-100" := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Without a database -/

/-- Without a database: no ESRI vertical CRS, no projected name that is known, no name in the ESRI tables. -/
theorem m4_no_database (f : WktFormatter α) (h : f.db = none) (d : Option (GeodeticReferenceFrame α)) (b : ProjectedCRS α) :
    esri_ellipsoidal_vertical (α := α) d f = none ∧ niche.known_projected_name (α := α) b f = false := by
  constructor
  · simp only [esri_ellipsoidal_vertical, h, bind, Option.bind]
  · simp only [niche.known_projected_name, h, Id.run, pure]

/-- Without a database the projected CRS of two axes is the one demoted, no longer marked. -/
theorem m4_projected_2d (c : ProjectedCRS α) :
    (nonconformant_projected_2d (α := α) c none).identified.allow_non_conformant_wkt1 = false ∧
    (nonconformant_projected_2d (α := α) c none).conversion = (ProjectedCRS.demote_to_2d (α := α) c none).conversion ∧
    (nonconformant_projected_2d (α := α) c none).coordinate_system =
      (ProjectedCRS.demote_to_2d (α := α) c none).coordinate_system := ⟨rfl, rfl, rfl⟩

/-- The authalic sphere is lost only for the method 1027 of EPSG, and a sphere loses nothing. -/
theorem m4_authalic (c : ProjectedCRS α) (h : loses_authalic_sphere (α := α) c = true) :
    c.conversion.method.code = "1027" ∧ c.conversion.method.code_space = "EPSG" ∧
      ∃ e, GeodeticCRS.ellipsoid (α := α) (ProjectedCRS.base_crs (α := α) c) = some e ∧ Ellipsoid.is_sphere (α := α) e = false := by
  simp only [loses_authalic_sphere, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, k⟩ := h
  refine ⟨b, a, ?_⟩
  cases he : GeodeticCRS.ellipsoid (α := α) (ProjectedCRS.base_crs (α := α) c) with
  | none => rw [he] at k; simp at k
  | some e => rw [he] at k; exact ⟨e, rfl, by simpa using k⟩

/-! ## Derived CRSs -/

theorem first_done {β σ : Type} (a : β) (l : List β) (b r : σ) (f : β → σ → Id (ForInStep σ)) (h : f a b = .done r) :
    forIn (m := Id) (a :: l) b f = r := by
  rw [List.forIn_cons, h]; rfl

/-- A derived vertical CRS is a plain change of axis only for the methods 1068, 1069 and 1104. -/
theorem m4_vertical_derivation (c : niche.DerivedCRS α) (h : niche.simple_vertical_derivation (α := α) c = true) :
    c.conversion.method.code = "1069" ∨ c.conversion.method.code = "1104" ∨ c.conversion.method.code = "1068" := by
  by_contra k
  rw [not_or, not_or] at k
  have : niche.simple_vertical_derivation (α := α) c = false := by
    unfold niche.simple_vertical_derivation
    simp only [Id.run, pure, bind]
    obtain ⟨m, hm⟩ : ∃ m, Rs.loopFuel = m + 1 :=
      ⟨Rs.loopFuel - 1, (Nat.succ_pred_eq_of_pos (by unfold Rs.loopFuel; norm_num)).symm⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hm]
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_succ]
    have hc : ¬ ((match c.conversion.method.code with | "1069" | "1104" | "1068" => true | _ => false) = true) := by
      split <;> simp_all
    generalize hT : forIn (m := Id) (0 :: _) (none, c) _ = T
    have e : T = (some false, c) := hT.symm.trans (first_done _ _ _ _ _ (ite_eq_left hc))
    rw [e]
  rw [this] at h; cases h

/-- The datum, the ensemble and the kind of a geodetic base: a geographic CRS gives its own, and a projected CRS none. -/
theorem m4_geodetic_parts (g : GeographicCRS α) (p : ProjectedCRS α) :
    niche.geodetic_parts (α := α) (.Geographic g) = some (g.datum, g.ensemble, true) ∧
    niche.geodetic_parts (α := α) (.Geodetic (.Geographic g)) = some (g.datum, g.ensemble, true) ∧
    niche.geodetic_parts (α := α) (.Projected p) = none := ⟨rfl, rfl, rfl⟩

/-! ## What is refused -/

/-- A geocentric CRS has no form for ESRI. -/
theorem m4_geocentric_esri (c : GeocentricCRS α) (f : WktFormatter α) (h : f.esri = true) :
    export_geocentric (α := α) c f = .error (.Format "a geocentric CRS is not supported in WKT1 Esri") := by
  unfold export_geocentric
  simp only [h, ite_true]; rfl

/-- A temporal CRS and a parametric CRS are written in WKT 2 only. -/
theorem m4_wkt2_only (t : niche.TemporalCRS α) (c : niche.ParametricCRS α) (f : WktFormatter α) (h : f.wkt2 = false) :
    niche.export_temporal (α := α) t f = .error (.Format "TemporalCRS can only be exported to WKT2") ∧
    niche.export_parametric (α := α) c f = .error (.Format "ParametricCRS can only be exported to WKT2") := by
  constructor
  · unfold niche.export_temporal niche.require_wkt2
    simp only [h, Bool.false_eq_true, ite_false]; rfl
  · unfold niche.export_parametric niche.require_wkt2
    simp only [h, Bool.false_eq_true, ite_false]; rfl

/-- **A height is not dropped in silence**: for WKT 1, a strict writer refuses a geographic CRS of three axes, unless it
was read from a compound CRS, is marked, or its height may be written as a vertical CRS. -/
theorem m4_geographic_3d (c : GeographicCRS α) (f : WktFormatter α) (h1 : f.wkt2 = false) (h2 : f.esri = false)
    (h3 : f.strict = true) (h4 : c.coordinate_system.axes.size = 3) (h5 : f.output_axis ≠ .No)
    (h6 : c.identified.allow_non_conformant_wkt1 = false) (h7 : c.identified.original_compound = none)
    (h8 : f.allow_ellipsoidal_height = false) :
    export_geographic (α := α) c f = .error (.Format "WKT1 does not support Geographic 3D CRS.") := by
  unfold export_geographic
  generalize export_bound.deep (α := α) Rs.loopFuel = d
  have e : decide ((Int.ofNat c.coordinate_system.axes.size) = (3 : Int)) = true := by rw [h4]; rfl
  unfold export_geographic.once
  simp only [h1, h2, h3, e, h5, h6, h7, h8, Bool.false_eq_true, not_false_eq_true, and_self, ne_eq, ite_true, ite_false]
  rfl

/-- The same for a projected CRS of three axes, which only WKT 2 of 2019 can write. -/
theorem m4_projected_3d (c : ProjectedCRS α) (f : WktFormatter α) (h1 : f.wkt2 = false) (h2 : f.esri = false)
    (h4 : c.coordinate_system.axes.size = 3)
    (h6 : c.identified.allow_non_conformant_wkt1 = false) (h7 : c.identified.original_compound = none)
    (h8 : f.allow_ellipsoidal_height = false) :
    export_projected (α := α) c f = .error (.Format "a projected 3D CRS can only be exported as WKT2:2019") := by
  unfold export_projected
  generalize export_bound.deep (α := α) Rs.loopFuel = d
  have e : (Int.ofNat c.coordinate_system.axes.size) = (3 : Int) := by rw [h4]; rfl
  have t : esri_projected_text (α := α) c f = none := by
    unfold esri_projected_text
    simp [h2, pure, bind]
  unfold export_projected.once
  simp only [t, h1, h2, e, h6, h7, h8, Bool.false_eq_true, false_and, not_false_eq_true, and_self, ite_true, ite_false]
  rfl

/-- WKT 2 of 2015 refuses it too. -/
theorem m4_projected_3d_2015 (c : ProjectedCRS α) (f : WktFormatter α) (h1 : f.wkt2 = true) (h2 : f.esri = false)
    (h3 : f.keywords_2019 = false) (h4 : c.coordinate_system.axes.size = 3) :
    export_projected (α := α) c f = .error (.Format "a projected 3D CRS can only be exported as WKT2:2019") := by
  unfold export_projected
  generalize export_bound.deep (α := α) Rs.loopFuel = d
  have e : (Int.ofNat c.coordinate_system.axes.size) = (3 : Int) := by rw [h4]; rfl
  have t : esri_projected_text (α := α) c f = none := by
    unfold esri_projected_text
    simp [h2, pure, bind]
  unfold export_projected.once
  simp only [t, h1, h2, h3, e, Bool.false_eq_true, and_false, false_and, not_true_eq_false, not_false_eq_true, and_self, ite_true,
    ite_false]
  rfl

end ProjModel.M4Writer
