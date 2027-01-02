import ProjProofs.Core.GeodSphere
import ProjProofs.Core.GeodSeries
import ProjModel.Gen.geodesic.s00

/-! # `geodesic`: `direct` and `gen_direct` are the line's position -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic.MoreG3

open LotC ProjModel.Gen.geodesic

private noncomputable def capsOf (c : ℤ) : ℤ :=
  Rs.bitOr (Rs.bitOr (Rs.bitOr (if c ≠ 0 then c else Rs.bitOr (GEOD_DISTANCE_IN (α := ℝ)) (GEOD_LONGITUDE (α := ℝ)))
    (GEOD_LATITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ))) (GEOD_LONG_UNROLL (α := ℝ))

private theorem start_caps (g : Geodesic ℝ) (lat lon : ℝ) (p : ℝ × ℝ × ℝ) (c d : ℤ) (h : capsOf c = capsOf d) :
    GeodesicLine.start g lat lon p c = GeodesicLine.start g lat lon p d := by
  unfold capsOf at h
  unfold GeodesicLine.start
  simp only [h]

private theorem caps_direct : capsOf (Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ)))
    (GEOD_DISTANCE_IN (α := ℝ))) = capsOf 0 := by
  show capsOf (Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1))) = capsOf 0
  unfold capsOf
  show Rs.bitOr (Rs.bitOr (Rs.bitOr (if Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) ≠ 0 then
      Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) else
      Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)))
      (Rs.shl 1 7)) (Rs.shl 1 9)) (Rs.shl 1 15) =
    Rs.bitOr (Rs.bitOr (Rs.bitOr (if (0 : ℤ) ≠ 0 then 0 else
      Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)))
      (Rs.shl 1 7)) (Rs.shl 1 9)) (Rs.shl 1 15)
  decide

private theorem new_caps (g : Geodesic ℝ) (lat lon azi : ℝ) (c : ℤ) (h : capsOf c = capsOf 0) :
    GeodesicLine.new g lat lon azi c = GeodesicLine.plain g lat lon azi := by
  unfold GeodesicLine.plain GeodesicLine.new
  exact start_caps _ _ _ _ _ _ h

set_option maxHeartbeats 4000000 in
/-- Asked with or without the azimuth, a line gives the same latitude and longitude. -/
private theorem genposition_latlon (L : GeodesicLine ℝ) (hc : L.caps = 35723) (s : ℝ) :
    (L.genposition 0 s (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ)))).lat2 =
      (L.genposition 0 s (Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)))).lat2 ∧
    (L.genposition 0 s (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ)))).lon2 =
      (L.genposition 0 s (Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)))).lon2 := by
  have want : Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)) = 904 := by
    show Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 9) = 904
    decide
  have want2 : Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ)) = 392 := by
    show Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)) = 392
    decide
  have om : Rs.bitAnd (Rs.bitAnd 904 35723) (OUT_ALL (α := ℝ)) = 896 := by
    show Rs.bitAnd (Rs.bitAnd 904 35723) 32640 = 896
    decide
  have om2 : Rs.bitAnd (Rs.bitAnd 392 35723) (OUT_ALL (α := ℝ)) = 384 := by
    show Rs.bitAnd (Rs.bitAnd 392 35723) 32640 = 384
    decide
  have arc : ¬ Rs.bitAnd 0 (GEOD_ARCMODE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 1 ≠ 0; decide
  have din : Rs.bitAnd 35723 (Rs.bitAnd (GEOD_DISTANCE_IN (α := ℝ)) (OUT_ALL (α := ℝ))) ≠ 0 := by
    show Rs.bitAnd 35723 (Rs.bitAnd (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) 32640) ≠ 0
    decide
  have bits (m : ℤ) (hm : m = 896 ∨ m = 384) :
      (¬ Rs.bitAnd m (Rs.bitOr (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_REDUCEDLENGTH (α := ℝ))) (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0) ∧
      (¬ Rs.bitAnd m (GEOD_DISTANCE (α := ℝ)) ≠ 0) ∧ Rs.bitAnd m (GEOD_LONGITUDE (α := ℝ)) ≠ 0 ∧
      Rs.bitAnd m (GEOD_LATITUDE (α := ℝ)) ≠ 0 ∧
      (¬ Rs.bitAnd m (Rs.bitOr (GEOD_REDUCEDLENGTH (α := ℝ)) (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0) ∧
      (¬ Rs.bitAnd m (GEOD_AREA (α := ℝ)) ≠ 0) := by
    have a : (GEOD_DISTANCE (α := ℝ)) = 1025 := by show Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0) = 1025; decide
    have b : (GEOD_REDUCEDLENGTH (α := ℝ)) = 4101 := by
      show Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2) = 4101; decide
    have c : (GEOD_GEODESICSCALE (α := ℝ)) = 8197 := by
      show Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2) = 8197; decide
    have d : (GEOD_LONGITUDE (α := ℝ)) = 264 := by show Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3) = 264; decide
    have e : (GEOD_LATITUDE (α := ℝ)) = 128 := by show Rs.shl 1 7 = 128; decide
    have f : (GEOD_AREA (α := ℝ)) = 16400 := by show Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4) = 16400; decide
    rw [a, b, c, d, e, f]
    rcases hm with rfl | rfl <;> decide
  obtain ⟨n1, n2, y1, y2, n3, n4⟩ := bits 896 (Or.inl rfl)
  obtain ⟨m1, m2, z1, z2, m3, m4⟩ := bits 384 (Or.inr rfl)
  have y3 : Rs.bitAnd 896 (GEOD_AZIMUTH (α := ℝ)) ≠ 0 := by show Rs.bitAnd 896 (Rs.shl 1 9) ≠ 0; decide
  have z3 : ¬ Rs.bitAnd 384 (GEOD_AZIMUTH (α := ℝ)) ≠ 0 := by show ¬ Rs.bitAnd 384 (Rs.shl 1 9) ≠ 0; decide
  have arcF : ¬ (false = true) := by simp
  rw [want, want2]
  unfold GeodesicLine.genposition
  simp (config := { maxSteps := 2000000 }) only [id_run, id_pure, hc, om, om2, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
    or_false, false_or, if_false, if_true, arcF, n1, n2, y1, y2, y3, n3, n4, m1, m2, z1, z2, z3, m3, m4, Bool.false_eq_true, ne_eq,
    apply_ite (Position.lat2 (α := ℝ)), apply_ite (Position.lon2 (α := ℝ)), ite_self]
  trivial

/-- **`Geodesic::direct` is `GeodesicLine::position_azimuth`** of the line without capabilities, on any
ellipsoid: the same latitude and longitude. -/
theorem direct_eq_line (g : Geodesic ℝ) (lat lon azi s : ℝ) :
    g.direct lat lon azi s = (((GeodesicLine.plain g lat lon azi).position_azimuth s).1,
      ((GeodesicLine.plain g lat lon azi).position_azimuth s).2.1) := by
  obtain ⟨h1, h2⟩ := genposition_latlon _ (plain_line_caps g lat lon azi) s
  unfold Geodesic.direct
  simp only [new_caps g lat lon azi _ caps_direct]
  exact Prod.ext h1 h2

/-- `gen_direct`, given a distance and asked for latitude, longitude and azimuth, is that line position too. -/
theorem gen_direct_eq_line (g : Geodesic ℝ) (lat lon azi s : ℝ) :
    let p := g.gen_direct lat lon azi 0 s (Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)))
    (p.lat2, p.lon2, p.azi2) = (GeodesicLine.plain g lat lon azi).position_azimuth s := by
  intro p
  have arc : ¬ Rs.bitAnd 0 (GEOD_ARCMODE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 1 ≠ 0; decide
  have c : capsOf (Rs.bitOr (Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)))
      (GEOD_DISTANCE_IN (α := ℝ))) = capsOf 0 := by
    have a : Rs.bitOr (Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)))
        (GEOD_DISTANCE_IN (α := ℝ)) = 2955 := by
      show Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 9))
        (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) = 2955
      decide
    rw [a]
    unfold capsOf
    show Rs.bitOr (Rs.bitOr (Rs.bitOr (if (2955 : ℤ) ≠ 0 then 2955 else
        Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)))
        (Rs.shl 1 7)) (Rs.shl 1 9)) (Rs.shl 1 15) =
      Rs.bitOr (Rs.bitOr (Rs.bitOr (if (0 : ℤ) ≠ 0 then 0 else
        Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)))
        (Rs.shl 1 7)) (Rs.shl 1 9)) (Rs.shl 1 15)
    decide
  have e : p = (GeodesicLine.plain g lat lon azi).genposition 0 s
      (Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ))) := by
    show Geodesic.gen_direct _ _ _ _ _ _ _ = _
    unfold Geodesic.gen_direct
    simp only [arc, if_false, new_caps g lat lon azi _ c]
  rw [e]; rfl

/-- **`Geodesic::direct` on a sphere** is the great circle direct problem at arc `s / a`, for a start off the
poles and a destination not at a pole; the longitude comes back reduced to `[-180, 180]`. -/
theorem direct_sphere (g : Geodesic ℝ) (a lat1 lon1 azi1 s : ℝ) (hg : Sphere g a) (h : OffPole lat1) :
    let φ := lat1 * (Real.pi / 180)
    let α := azi1 * (Real.pi / 180)
    let σ := s / a
    let north := Real.cos φ * Real.cos α * Real.cos σ - Real.sin φ * Real.sin σ
    let east := Real.sin α * Real.cos φ
    let up := Real.sin φ * Real.cos σ + Real.cos φ * Real.cos α * Real.sin σ
    √(east ^ 2 + north ^ 2) ≠ 0 →
    g.direct lat1 lon1 azi1 s = (Real.arcsin up / (Real.pi / 180),
      ang_normalize (ang_normalize lon1 + ang_normalize (Complex.arg
        ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ / (Real.pi / 180)))) := by
  intro φ α σ north east up hne
  obtain ⟨h1, -, h3⟩ := position_sphere g a lat1 lon1 azi1 s hg h hne
  rw [direct_eq_line]
  exact Prod.ext (h1.trans (latitude_arcsin φ α σ hne)) h3

private theorem two_args (x y X Y : ℝ) (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (hx : R * X = c * x) (hy : R * Y = -(c * y)) :
    ∃ m : ℤ, Complex.arg ⟨x, y⟩ + Complex.arg ⟨X, Y⟩ = 2 * Real.pi * m := by
  have e : (R : ℂ) * ⟨X, Y⟩ = (c : ℂ) * (starRingEnd ℂ) ⟨x, y⟩ := by
    apply Complex.ext <;> simp [hx, hy]
  have a : Complex.arg ⟨X, Y⟩ = Complex.arg ((starRingEnd ℂ) ⟨x, y⟩) := by
    rw [← Complex.arg_real_mul ⟨X, Y⟩ hR, e, Complex.arg_real_mul _ hc]
  rw [a, Complex.arg_conj]
  split_ifs with q
  · exact ⟨1, by rw [q]; push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

/-- **The direct problem on the sphere goes back**: from the point reached, with the azimuth the line reports
there, `direct` over `-s` answers the starting latitude, and the starting longitude up to whole turns. The start
is off the poles and the point reached has `cos` of its latitude at least `tiny`. -/
theorem direct_sphere_back (g : Geodesic ℝ) (a lat1 lon1 azi1 s : ℝ) (hg : Sphere g a) (h : OffPole lat1) :
    let φ := lat1 * (Real.pi / 180)
    let α := azi1 * (Real.pi / 180)
    let σ := s / a
    let north := Real.cos φ * Real.cos α * Real.cos σ - Real.sin φ * Real.sin σ
    let east := Real.sin α * Real.cos φ
    (tiny : ℝ) ≤ √(east ^ 2 + north ^ 2) →
    let p := (GeodesicLine.plain g lat1 lon1 azi1).position_azimuth s
    let q := g.direct p.1 p.2.1 p.2.2 (-s)
    q.1 = lat1 ∧ ∃ k : ℤ, q.2 = lon1 - 360 * k := by
  intro φ α σ north east ht p q
  obtain ⟨up, hup⟩ : ∃ up, up = Real.sin φ * Real.cos σ + Real.cos φ * Real.cos α * Real.sin σ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = √(east ^ 2 + north ^ 2) := ⟨_, rfl⟩
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact Real.sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have R0 : 0 < R := by rw [hR]; exact lt_of_lt_of_le t0 ht
  have c0 : 0 < Real.cos φ := lt_of_lt_of_le t0 h.2
  have hp := Real.pi_pos
  have dg : (0 : ℝ) < Real.pi / 180 := by positivity
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 := Real.sin_sq_add_cos_sq α
  have h3 := Real.sin_sq_add_cos_sq σ
  have unit : east ^ 2 + north ^ 2 + up ^ 2 = 1 := by
    rw [hup]; simp only [north, east]
    linear_combination h1 + (Real.cos φ ^ 2 * (Real.sin σ ^ 2 + Real.cos σ ^ 2)) * h2 +
      (Real.sin φ ^ 2 + Real.cos φ ^ 2 - Real.sin α ^ 2 * Real.cos φ ^ 2) * h3
  have R2 : R ^ 2 = east ^ 2 + north ^ 2 := by rw [hR]; exact Real.sq_sqrt (by positivity)
  have hne : √(east ^ 2 + north ^ 2) ≠ 0 := by rw [← hR]; exact R0.ne'
  obtain ⟨p1, p3, p2⟩ := position_sphere g a lat1 lon1 azi1 s hg h hne
  have q1 : p.1 = Real.arcsin up / (Real.pi / 180) := by
    rw [hup]; exact p1.trans (latitude_arcsin φ α σ hne)
  have u1 : -1 ≤ up ∧ up ≤ 1 := by
    have : up ^ 2 ≤ 1 := by nlinarith [sq_nonneg east, sq_nonneg north]
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith))
  have r2 : p.1 * (Real.pi / 180) = Real.arcsin up := by rw [q1]; exact div_mul_cancel₀ _ dg.ne'
  have s2 : Real.sin (p.1 * (Real.pi / 180)) = up := by rw [r2, Real.sin_arcsin u1.1 u1.2]
  have co2 : Real.cos (p.1 * (Real.pi / 180)) = R := by
    rw [r2, Real.cos_arcsin, hR]; congr 1; linarith
  have nm : ‖(⟨north, east⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR]; congr 1; ring
  have nz : (⟨north, east⟩ : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, nm]; exact R0.ne'
  have az : p.2.2 * (Real.pi / 180) = Complex.arg ⟨north, east⟩ := by
    have : p.2.2 = atan2dx east north := p3
    rw [this, atan2dx_eq]
    · exact div_mul_cancel₀ _ dg.ne'
    · by_contra c
      rw [not_or, not_not, not_not] at c
      exact nz (Complex.ext c.1 c.2)
  have ca2 : Real.cos (p.2.2 * (Real.pi / 180)) = north / R := by rw [az, Complex.cos_arg nz, nm]
  have sa2 : Real.sin (p.2.2 * (Real.pi / 180)) = east / R := by rw [az, Complex.sin_arg, nm]
  have off2 : OffPole p.1 := by
    refine ⟨?_, by rw [co2, hR]; exact ht⟩
    rw [q1, abs_div, abs_of_pos dg, div_le_iff₀ dg, show (90 : ℝ) * (Real.pi / 180) = Real.pi / 2 by ring]
    exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have eσ : -s / a = -σ := by simp only [σ]; ring
  have E2 : Real.sin (p.2.2 * (Real.pi / 180)) * Real.cos (p.1 * (Real.pi / 180)) = east := by
    rw [sa2, co2]; exact div_mul_cancel₀ _ R0.ne'
  have N2 : Real.cos (p.1 * (Real.pi / 180)) * Real.cos (p.2.2 * (Real.pi / 180)) * Real.cos (-s / a) -
      Real.sin (p.1 * (Real.pi / 180)) * Real.sin (-s / a) = Real.cos φ * Real.cos α := by
    rw [co2, ca2, s2, eσ, Real.cos_neg, Real.sin_neg, mul_div_cancel₀ _ R0.ne', hup]
    simp only [north]
    linear_combination (Real.cos φ * Real.cos α) * h3
  have U2 : Real.sin (p.1 * (Real.pi / 180)) * Real.cos (-s / a) +
      Real.cos (p.1 * (Real.pi / 180)) * Real.cos (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a) = Real.sin φ := by
    rw [co2, ca2, s2, eσ, Real.cos_neg, Real.sin_neg, mul_div_cancel₀ _ R0.ne', hup]
    simp only [north]
    linear_combination (Real.sin φ) * h3
  have hyp2 : √(east ^ 2 + (Real.cos φ * Real.cos α) ^ 2) = Real.cos φ := by
    rw [show east ^ 2 + (Real.cos φ * Real.cos α) ^ 2 = Real.cos φ ^ 2 by
      simp only [east]; linear_combination (Real.cos φ ^ 2) * h2, Real.sqrt_sq c0.le]
  have hne2 : √((Real.sin (p.2.2 * (Real.pi / 180)) * Real.cos (p.1 * (Real.pi / 180))) ^ 2 +
      (Real.cos (p.1 * (Real.pi / 180)) * Real.cos (p.2.2 * (Real.pi / 180)) * Real.cos (-s / a) -
        Real.sin (p.1 * (Real.pi / 180)) * Real.sin (-s / a)) ^ 2) ≠ 0 := by
    rw [E2, N2, hyp2]; exact c0.ne'
  have back := direct_sphere g a p.1 p.2.1 p.2.2 (-s) hg off2 hne2
  have eq : q = g.direct p.1 p.2.1 p.2.2 (-s) := rfl
  rw [back, U2] at eq
  rw [eq]
  constructor
  · show Real.arcsin (Real.sin φ) / (Real.pi / 180) = lat1
    have l : |φ| ≤ Real.pi / 2 := by
      simp only [φ]
      rw [abs_mul, abs_of_pos dg, show Real.pi / 2 = 90 * (Real.pi / 180) by ring]
      exact mul_le_mul_of_nonneg_right h.1 dg.le
    rw [Real.arcsin_sin (abs_le.mp l).1 (abs_le.mp l).2]
    exact mul_div_cancel_right₀ _ dg.ne'
  · have X : R * (Real.cos (p.1 * (Real.pi / 180)) * Real.cos (-s / a) -
        Real.sin (p.1 * (Real.pi / 180)) * Real.cos (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a)) =
        Real.cos φ * (Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ) := by
      rw [co2, ca2, s2, eσ, Real.cos_neg, Real.sin_neg]
      have : R * (R * Real.cos σ - up * (north / R) * -Real.sin σ) = R ^ 2 * Real.cos σ + up * north * Real.sin σ := by
        field_simp; ring
      rw [this, show R ^ 2 = 1 - up ^ 2 by rw [R2]; linarith, hup]
      simp only [north]
      linear_combination (-(Real.cos σ)) * h1 +
        (-(Real.sin φ * Real.sin φ * Real.cos σ + Real.sin φ * Real.cos φ * Real.cos α * Real.sin σ)) * h3
    have Y : R * (Real.sin (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a)) = -(Real.cos φ * (Real.sin α * Real.sin σ)) := by
      rw [sa2, eσ, Real.sin_neg, ← mul_assoc, mul_div_cancel₀ _ R0.ne']
      simp only [east]; ring
    obtain ⟨m, hm⟩ := two_args _ _ _ _ R (Real.cos φ) R0 c0 X Y
    have p2' : p.2.1 = ang_normalize (ang_normalize lon1 + ang_normalize (Complex.arg
        ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ / (Real.pi / 180))) := p2
    obtain ⟨-, k1, e1⟩ := ang_normalize_spec lon1
    obtain ⟨-, k2, e2⟩ := ang_normalize_spec (Complex.arg
        ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ / (Real.pi / 180))
    obtain ⟨-, k3, e3⟩ := ang_normalize_spec (ang_normalize lon1 + ang_normalize (Complex.arg
        ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ / (Real.pi / 180)))
    obtain ⟨-, k4, e4⟩ := ang_normalize_spec p.2.1
    show ∃ k : ℤ, ang_normalize (ang_normalize p.2.1 + ang_normalize (Complex.arg
      ⟨Real.cos (p.1 * (Real.pi / 180)) * Real.cos (-s / a) -
        Real.sin (p.1 * (Real.pi / 180)) * Real.cos (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a),
        Real.sin (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a)⟩ / (Real.pi / 180))) = lon1 - 360 * k
    obtain ⟨-, k5, e5⟩ := ang_normalize_spec (Complex.arg
      ⟨Real.cos (p.1 * (Real.pi / 180)) * Real.cos (-s / a) -
        Real.sin (p.1 * (Real.pi / 180)) * Real.cos (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a),
        Real.sin (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a)⟩ / (Real.pi / 180))
    obtain ⟨-, k6, e6⟩ := ang_normalize_spec (ang_normalize p.2.1 + ang_normalize (Complex.arg
      ⟨Real.cos (p.1 * (Real.pi / 180)) * Real.cos (-s / a) -
        Real.sin (p.1 * (Real.pi / 180)) * Real.cos (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a),
        Real.sin (p.2.2 * (Real.pi / 180)) * Real.sin (-s / a)⟩ / (Real.pi / 180)))
    refine ⟨k1 + k2 + k3 + k4 + k5 + k6 - m, ?_⟩
    have sum := congrArg (fun z => z / (Real.pi / 180)) hm
    simp only [add_div] at sum
    have turn : 2 * Real.pi * (m : ℝ) / (Real.pi / 180) = 360 * m := by field_simp; ring
    rw [turn] at sum
    rw [e6, e5, e4, p2', e3, e2, e1]
    push_cast
    linarith

end ProjModel.Gen.geodesic.MoreG3
