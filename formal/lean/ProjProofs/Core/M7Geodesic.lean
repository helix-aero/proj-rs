import ProjProofs.LemmasA
import ProjProofs.Core.GeodSeries
import ProjModel.Gen.projmath
import ProjModel.Gen.geodesic.s01

/-! # Geodesics: the masks of what is asked, the empty answer, and the short ways in -/

namespace ProjModel.Gen.geodesic

open ProjModel.LotA

variable {α : Type} [Num α]

/-- Each quantity that can be asked for has one output bit of its own, and together they are the whole answer. -/
theorem m7_output_bits :
    (Rs.bitAnd (GEOD_LATITUDE (α := α)) (OUT_ALL (α := α)) = 128 ∧
      Rs.bitAnd (GEOD_LONGITUDE (α := α)) (OUT_ALL (α := α)) = 256 ∧
      Rs.bitAnd (GEOD_AZIMUTH (α := α)) (OUT_ALL (α := α)) = 512 ∧
      Rs.bitAnd (GEOD_DISTANCE (α := α)) (OUT_ALL (α := α)) = 1024 ∧
      Rs.bitAnd (GEOD_DISTANCE_IN (α := α)) (OUT_ALL (α := α)) = 2048 ∧
      Rs.bitAnd (GEOD_REDUCEDLENGTH (α := α)) (OUT_ALL (α := α)) = 4096 ∧
      Rs.bitAnd (GEOD_GEODESICSCALE (α := α)) (OUT_ALL (α := α)) = 8192 ∧
      Rs.bitAnd (GEOD_AREA (α := α)) (OUT_ALL (α := α)) = 16384) ∧
    OUT_ALL (α := α) = 128 + 256 + 512 + 1024 + 2048 + 4096 + 8192 + 16384 := by
  unfold GEOD_LATITUDE GEOD_LONGITUDE GEOD_AZIMUTH GEOD_DISTANCE GEOD_DISTANCE_IN GEOD_REDUCEDLENGTH
    GEOD_GEODESICSCALE GEOD_AREA OUT_ALL CAP_C1 CAP_C1P CAP_C2 CAP_C3 CAP_C4
  decide

/-- The two flags are not quantities: they touch no output bit, and they differ from each other. -/
theorem m7_flags :
    Rs.bitAnd (GEOD_ARCMODE (α := α)) (OUT_ALL (α := α)) = 0 ∧
    Rs.bitAnd (GEOD_LONG_UNROLL (α := α)) (OUT_ALL (α := α)) = 0 ∧
    Rs.bitAnd (GEOD_ARCMODE (α := α)) (GEOD_LONG_UNROLL (α := α)) = 0 := by
  unfold GEOD_ARCMODE GEOD_LONG_UNROLL OUT_ALL
  decide

/-- A line that was not made to take a distance answers nothing to one, instead of a wrong place. -/
theorem m7_no_distance_in (line : GeodesicLine α) (flags want : Int) (s : α)
    (hf : Rs.bitAnd flags (GEOD_ARCMODE (α := α)) = 0)
    (hc : Rs.bitAnd line.caps (Rs.bitAnd (GEOD_DISTANCE_IN (α := α)) (OUT_ALL (α := α))) = 0) :
    GeodesicLine.gen_position line flags s want = nothing_computed ∧
    (nothing_computed (α := α)).computed = 0 := by
  refine ⟨?_, rfl⟩
  unfold GeodesicLine.gen_position GeodesicLine.genposition
  simp [hf, hc, nothing_computed, pure, Id.run]

/-- `direct_line` keeps the distance it was given, and the latitude and azimuth of the start. -/
theorem m7_direct_line (g : Geodesic α) (lat1 lon1 azi1 s12 : α) (caps : Int) :
    GeodesicLine.distance (Geodesic.direct_line g lat1 lon1 azi1 s12 caps) = s12 ∧
    GeodesicLine.latitude (Geodesic.direct_line g lat1 lon1 azi1 s12 caps) =
      GeodesicLine.latitude (GeodesicLine.from_start g lat1 lon1 azi1 caps) ∧
    GeodesicLine.azimuth (Geodesic.direct_line g lat1 lon1 azi1 s12 caps) =
      GeodesicLine.azimuth (GeodesicLine.from_start g lat1 lon1 azi1 caps) ∧
    GeodesicLine.longitude (Geodesic.direct_line g lat1 lon1 azi1 s12 caps) =
      GeodesicLine.longitude (GeodesicLine.from_start g lat1 lon1 azi1 caps) ∧
    GeodesicLine.capabilities (Geodesic.direct_line g lat1 lon1 azi1 s12 caps) =
      GeodesicLine.capabilities (GeodesicLine.from_start g lat1 lon1 azi1 caps) := by
  have h : Rs.bitAnd (0 : Int) (GEOD_ARCMODE (α := α)) = 0 := by
    unfold GEOD_ARCMODE; decide
  unfold Geodesic.direct_line Geodesic.gen_direct_line GeodesicLine.gen_set_distance GeodesicLine.from_start
  simp only [h, ne_eq, not_true_eq_false, ite_false]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In arc mode the line keeps the arc it was given. -/
theorem m7_direct_line_arc (g : Geodesic α) (lat1 lon1 azi1 a12 : α) (caps : Int) :
    GeodesicLine.arc (Geodesic.gen_direct_line g lat1 lon1 azi1 (GEOD_ARCMODE (α := α)) a12 caps) = a12 := by
  have h : Rs.bitAnd (GEOD_ARCMODE (α := α)) (GEOD_ARCMODE (α := α)) ≠ 0 := by
    unfold GEOD_ARCMODE; decide
  unfold Geodesic.gen_direct_line GeodesicLine.gen_set_distance
  simp only [h, ne_eq, not_false_eq_true, ite_true]
  unfold GeodesicLine.set_arc GeodesicLine.arc
  dsimp only [Id.run]
  split <;> rfl

/-- The three short inverses read the full one: same distance, same azimuths, same reduced length and scale. -/
theorem m7_inverse_full (g : Geodesic α) (lat1 lon1 lat2 lon2 : α) :
    Geodesic.inverse_full g lat1 lon1 lat2 lon2 =
      ((Geodesic.gen_inverse g lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := α))).s12,
       (Geodesic.gen_inverse g lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := α))).azi1,
       (Geodesic.gen_inverse g lat1 lon1 lat2 lon2 (GEOD_DISTANCE (α := α))).azi2) ∧
    Geodesic.inverse_scale g lat1 lon1 lat2 lon2 =
      (let w := Rs.bitOr (GEOD_REDUCEDLENGTH (α := α)) (GEOD_GEODESICSCALE (α := α))
       ((Geodesic.gen_inverse g lat1 lon1 lat2 lon2 w).azi1, (Geodesic.gen_inverse g lat1 lon1 lat2 lon2 w).m12,
        (Geodesic.gen_inverse g lat1 lon1 lat2 lon2 w).big_m12)) := ⟨rfl, rfl⟩

/-- The gnomonic line can take a distance and give place, reduced length and scale, but it has no area. -/
theorem m7_gnom_caps :
    Rs.bitAnd (GNOM_CAPS (α := α)) (GEOD_DISTANCE_IN (α := α)) = GEOD_DISTANCE_IN (α := α) ∧
    Rs.bitAnd (GNOM_CAPS (α := α)) (GEOD_LATITUDE (α := α)) = GEOD_LATITUDE (α := α) ∧
    Rs.bitAnd (GNOM_CAPS (α := α)) (GEOD_LONGITUDE (α := α)) = GEOD_LONGITUDE (α := α) ∧
    Rs.bitAnd (GNOM_CAPS (α := α)) (GEOD_REDUCEDLENGTH (α := α)) = GEOD_REDUCEDLENGTH (α := α) ∧
    Rs.bitAnd (GNOM_CAPS (α := α)) (GEOD_GEODESICSCALE (α := α)) = GEOD_GEODESICSCALE (α := α) ∧
    Rs.bitAnd (Rs.bitAnd (GNOM_CAPS (α := α)) (GEOD_AREA (α := α))) (OUT_ALL (α := α)) = 0 := by
  unfold GNOM_CAPS GEOD_LATITUDE GEOD_LONGITUDE GEOD_DISTANCE_IN GEOD_REDUCEDLENGTH GEOD_GEODESICSCALE GEOD_AREA
    OUT_ALL CAP_C1 CAP_C1P CAP_C2 CAP_C3 CAP_C4
  decide

/-- `sq` is a square: never negative, and zero only for zero. -/
theorem m7_sq (x : ℝ) : 0 ≤ sq x ∧ (sq x = 0 ↔ x = 0) ∧ sq (-x) = sq x := by
  unfold sq
  exact ⟨mul_self_nonneg x, mul_self_eq_zero, by ring⟩

/-- The tolerances of the solver, one from the other: `tol2` is the root of the machine step, and they are in order. -/
theorem m7_tolerances :
    0 < TOL0 (α := ℝ) ∧ tol2 (α := ℝ) * tol2 (α := ℝ) = TOL0 (α := ℝ) ∧ tol1 (α := ℝ) = 200 * TOL0 (α := ℝ) ∧
    xthresh (α := ℝ) = 1000 * tol2 (α := ℝ) ∧ TOL0 (α := ℝ) < tol1 (α := ℝ) ∧ tol2 (α := ℝ) < xthresh (α := ℝ) := by
  have e : TOL0 (α := ℝ) = 2 ^ (-52 : ℤ) := rfl
  have h0 : 0 < TOL0 (α := ℝ) := by rw [e]; positivity
  have h2 : tol2 (α := ℝ) = Real.sqrt (TOL0 (α := ℝ)) := rfl
  have h1 : tol1 (α := ℝ) = 200 * TOL0 (α := ℝ) := by
    unfold tol1; change (200.0 : ℝ) * _ = _; norm_num
  have hx : xthresh (α := ℝ) = 1000 * tol2 (α := ℝ) := by
    unfold xthresh; change (1000.0 : ℝ) * _ = _; norm_num
  have hp : 0 < tol2 (α := ℝ) := by rw [h2]; exact Real.sqrt_pos.mpr h0
  refine ⟨h0, ?_, h1, hx, ?_, ?_⟩
  · rw [h2]; exact Real.mul_self_sqrt h0.le
  · rw [h1]; linarith
  · rw [hx]; linarith

/-- The unit ellipsoid has radius 1 and the flattening asked; WGS 84 has its own radius and flattening. -/
theorem m7_unit_wgs84 (f : ℝ) :
    Geodesic.equatorial_radius (Geodesic.unit f) = 1 ∧ Geodesic.flattening (Geodesic.unit f) = f ∧
    Geodesic.equatorial_radius (Geodesic.wgs84 (α := ℝ)) = 6378137 ∧
    Geodesic.flattening (Geodesic.wgs84 (α := ℝ)) = 1 / 298.257223563 := by
  obtain ⟨h1, h2, -⟩ := geodesic_new_fields (1.0 : ℝ) f
  obtain ⟨h3, h4, -⟩ := geodesic_new_fields (6378137.0 : ℝ) ((1.0 : ℝ) / (298.257223563 : ℝ))
  refine ⟨h1.trans (by norm_num), h2, h3.trans (by norm_num), h4.trans (by norm_num)⟩

/-- A line knows where it starts: its longitude is the one given, its latitude the one given put back in range
(not a number past the poles), its azimuth the one given brought to one turn; the capabilities asked never
change them. -/
theorem m7_line_start (g : Geodesic α) (lat1 lon1 azi1 : α) (caps : Int) :
    GeodesicLine.longitude (GeodesicLine.from_start g lat1 lon1 azi1 caps) = lon1 ∧
    GeodesicLine.latitude (GeodesicLine.from_start g lat1 lon1 azi1 caps) = lat_fix lat1 ∧
    GeodesicLine.azimuth (GeodesicLine.from_start g lat1 lon1 azi1 caps) = ang_normalize azi1 := by
  unfold GeodesicLine.longitude GeodesicLine.latitude GeodesicLine.azimuth GeodesicLine.from_start GeodesicLine.new
    GeodesicLine.start
  simp only [Id.run, pure]
  refine ⟨?_, ?_, ?_⟩
  · simp only [apply_ite GeodesicLine.lon1, ite_self]
  · simp only [apply_ite GeodesicLine.lat1, ite_self]
  · simp only [apply_ite GeodesicLine.azi1, ite_self]

/-- `from_azimuth` is the line with what the gnomonic projection needs, and starts where it is told. -/
theorem m7_from_azimuth (g : Geodesic α) (lat1 lon1 azi1 : α) :
    GeodesicLine.from_azimuth g lat1 lon1 azi1 = GeodesicLine.from_start g lat1 lon1 azi1 (GNOM_CAPS (α := α)) ∧
    GeodesicLine.longitude (GeodesicLine.from_azimuth g lat1 lon1 azi1) = lon1 :=
  ⟨rfl, (m7_line_start g lat1 lon1 azi1 (GNOM_CAPS (α := α))).1⟩

end ProjModel.Gen.geodesic

namespace ProjModel.Gen.projmath

/-- The conversion of a latitude from its sine and cosine is the conversion of the latitude; with no coefficient,
the case of the sphere, it changes nothing, whatever sine and cosine are given. -/
theorem m7_convert_sincos (zeta s c : ℝ) (f : Array ℝ) :
    auxlat_convert_sincos zeta (Real.sin zeta) (Real.cos zeta) f = auxlat_convert zeta f ∧
    auxlat_convert_sincos zeta s c #[] = zeta := by
  refine ⟨rfl, ?_⟩
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold auxlat_convert_sincos clenshaw
  obtain ⟨n, hn⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨_, rfl⟩
  rw [hn]
  simp [Id.run, pure, z, List.range'_succ]
  change (2.0 : ℝ) * s * c * 0 = 0
  exact mul_zero _

end ProjModel.Gen.projmath
