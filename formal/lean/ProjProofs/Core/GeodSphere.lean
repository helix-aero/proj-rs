import ProjProofs.Core.Geodesic
import ProjModel.Gen.geod

/-! # `geodesic`: the direct problem on the sphere -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

theorem sin_series_zero (x y : ℝ) : sin_series x y #[0, 0, 0, 0, 0, 0, 0] 6 = 0 := by
  have h : Rs.rangeI 0 (Int.tdiv 6 2) = #[0, 1, 2] := by
    apply Array.ext'; simp [Rs.rangeI, List.range_succ]
  have o : Rs.bitAnd 6 1 = 0 := by decide
  have z (i : ℤ) : Rs.idx (#[0, 0, 0, 0, 0, 0, 0] : Array ℝ) i = 0 := by
    unfold Rs.idx
    generalize i.toNat = n
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl
  unfold sin_series
  rw [h]
  simp [o, z, zero_lit, id_bind, ← Array.forIn_toList]

theorem fourier_zero (coeff : Array ℝ) :
    fourier 0 coeff #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by
  have r : Rs.rangeI 1 (N_SERIES (α := ℝ) + 1) = #[1, 2, 3, 4, 5, 6] := by
    apply Array.ext'; simp [N_SERIES, Rs.rangeI, List.range_succ]
  unfold fourier
  rw [r]
  simp [sq, Rs.setIdx, id_bind, ← Array.forIn_toList]

private theorem horner_at_zero (p : Array ℝ) : polyvalx 3 p 0 = Rs.idx p 3 := by
  unfold polyvalx
  have h0 : ¬ (3 : ℤ) < 0 := by omega
  simp only [h0, if_false, id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel _ _ (fun s => ∃ k : ℕ, k ≤ 3 ∧ s = (((k : ℤ) + 1), Rs.idx p k, (3 : ℤ) - k))
    (fun s => s.2.1 = Rs.idx p 3) (fun s => (s.2.2 + 1).toNat) ⟨0, by omega, rfl⟩ (by simp [Rs.loopFuel]) ?_
  rintro _ s ⟨k, hk, rfl⟩
  dsimp only
  by_cases h : (3 : ℤ) - k - 1 < 0
  · refine Or.inl ⟨_, if_pos h, ?_⟩
    have : k = 3 := by omega
    simp [this]
  · refine Or.inr ⟨_, if_neg h, ⟨k + 1, by omega, ?_⟩, by dsimp only; omega⟩
    refine Prod.ext (by push_cast; ring) (Prod.ext ?_ (by push_cast; ring))
    dsimp only
    rw [mul_zero, zero_add]
    congr 1

theorem a1m1f_zero : a1m1f (0 : ℝ) = 0 := by
  have m : Int.tdiv (N_SERIES (α := ℝ)) 2 = 3 := by simp [N_SERIES]
  have r : (-(2 ^ 31) : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have i (a b c d f : ℝ) : Rs.idx #[a, b, c, d, f] 4 = f := rfl
  have s0 : sq (0 : ℝ) = 0 := by simp [sq]
  simp only [a1m1f, m, r, and_self, if_true, Except.toOption, Option.getD_some, s0, horner_at_zero,
    show (3 : ℤ) + 1 = 4 from rfl, i, idx3, num_add, num_sub, num_div]
  norm_num

/-- The fields of a sphere of radius `a`, as `Geodesic::new(a, 0)` sets them. -/
structure Sphere (g : Geodesic ℝ) (a : ℝ) : Prop where
  f : g.f = 0
  f1 : g.f1 = 1
  ep2 : g.ep2 = 0
  b : g.b = a

theorem lat_fix_abs (x : ℝ) (h : |x| ≤ 90) : lat_fix x = x := by
  have q : (QD : ℝ) = 90 := by simp [QD]; norm_num
  simp only [lat_fix, q, num_abs, num_gt]
  exact if_neg (not_lt.mpr h)

/-- The latitudes the direct theorems cover: in `[-90, 90]` and not so close to a pole that `cos φ` is under
`tiny` (about `1.5e-154`). -/
def OffPole (lat : ℝ) : Prop := |lat| ≤ 90 ∧ (tiny : ℝ) ≤ Real.cos (lat * (Real.pi / 180))

/-- What a line without capabilities (`Geod::line`) holds on the sphere. -/
theorem plain_line_sphere (g : Geodesic ℝ) (a lat1 lon1 azi1 : ℝ) (hg : Sphere g a) (h : OffPole lat1) :
    let φ := lat1 * (Real.pi / 180)
    let α := azi1 * (Real.pi / 180)
    let L := GeodesicLine.plain g lat1 lon1 azi1
    L.lon1 = lon1 ∧ L.f = 0 ∧ L.f1 = 1 ∧ L.b = a ∧ L.a1m1 = 0 ∧ L.a3c = 0 ∧ L.c1pa = #[0, 0, 0, 0, 0, 0, 0] ∧ L.b11 = 0 ∧ L.b31 = sin_series L.ssig1 L.csig1 L.c3a 5 ∧
      L.salp0 = Real.sin α * Real.cos φ ∧ L.calp0 * L.ssig1 = Real.sin φ ∧ L.calp0 * L.csig1 = Real.cos φ * Real.cos α ∧
      L.calp0 = √(Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2) ∧ L.ssig1 ^ 2 + L.csig1 ^ 2 = 1 ∧ L.somg1 = L.salp0 * Real.sin φ ∧
      ((L.calp0 ≠ 0 ∧ L.comg1 = Real.cos φ * Real.cos α) ∨
        (L.calp0 = 0 ∧ Real.sin φ = 0 ∧ Real.cos α = 0 ∧ L.comg1 = 1 ∧ L.ssig1 = 0 ∧ L.csig1 = 1)) := by
  intro φ α L
  obtain ⟨hf, hf1, hep, hb⟩ := hg
  obtain ⟨hl, hc⟩ := h
  obtain ⟨-, k, ek⟩ := ang_normalize_spec azi1
  have dg : ∀ x : ℝ, sincosdx x = (Real.sin (x * (Real.pi / 180)), Real.cos (x * (Real.pi / 180))) := sincosdx_eq
  have ea : ang_normalize azi1 * (Real.pi / 180) = α - k * (2 * Real.pi) := by
    rw [ek]; show _ = azi1 * (Real.pi / 180) - _; ring
  have sa : Real.sin (ang_normalize azi1 * (Real.pi / 180)) = Real.sin α := by rw [ea, Real.sin_sub_int_mul_two_pi]
  have ca : Real.cos (ang_normalize azi1 * (Real.pi / 180)) = Real.cos α := by rw [ea, Real.cos_sub_int_mul_two_pi]
  have lf : lat_fix lat1 = lat1 := (lat_fix_abs lat1 hl)
  have nn : norm2 (Real.sin φ) (Real.cos φ) = (Real.sin φ, Real.cos φ) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, Real.sin_sq_add_cos_sq, Real.sqrt_one, div_one]
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact Real.sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have mx : max (tiny : ℝ) (Real.cos φ) = Real.cos φ := max_eq_right hc
  have sincos_phi : sincosdx (ang_round (lat_fix lat1)) = (Real.sin φ, Real.cos φ) := by rw [lf, ang_round_eq, dg]
  have azs : sincosdx (ang_round (ang_normalize azi1)) = (Real.sin α, Real.cos α) := by rw [ang_round_eq, dg, sa, ca]
  have z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl
  have c1 : c1f (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by simp only [c1f, id_run, id_pure, fourier_zero]
  have c1p : c1pf (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by simp only [c1pf, id_run, id_pure, fourier_zero]
  have caps : Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (GEOD_DISTANCE_IN (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_LATITUDE (α := ℝ)))
      (GEOD_AZIMUTH (α := ℝ))) (GEOD_LONG_UNROLL (α := ℝ)) = 35723 := by
    show Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1))
      (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 7)) (Rs.shl 1 9)) (Rs.shl 1 15) = 35723
    decide
  have k1 : Rs.bitAnd 35723 (CAP_C1 (α := ℝ)) ≠ 0 := by show Rs.bitAnd 35723 (Rs.shl 1 0) ≠ 0; decide
  have k1p : Rs.bitAnd 35723 (CAP_C1P (α := ℝ)) ≠ 0 := by show Rs.bitAnd 35723 (Rs.shl 1 1) ≠ 0; decide
  have k2 : ¬ Rs.bitAnd 35723 (CAP_C2 (α := ℝ)) ≠ 0 := by show ¬ Rs.bitAnd 35723 (Rs.shl 1 2) ≠ 0; decide
  have k3 : Rs.bitAnd 35723 (CAP_C3 (α := ℝ)) ≠ 0 := by show Rs.bitAnd 35723 (Rs.shl 1 3) ≠ 0; decide
  have k4 : ¬ Rs.bitAnd 35723 (CAP_C4 (α := ℝ)) ≠ 0 := by show ¬ Rs.bitAnd 35723 (Rs.shl 1 4) ≠ 0; decide
  have z00 : ¬ (0 : ℤ) ≠ 0 := by simp
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  have eL : L = GeodesicLine.plain g lat1 lon1 azi1 := rfl
  unfold GeodesicLine.plain GeodesicLine.new GeodesicLine.start at eL
  simp only [azs, sincos_phi, id_run, id_pure, hf, hf1, hep, hb, z00, if_false, caps, k1, k1p, k2, k3, k4, if_true, not_false_eq_true,
    num_mul, mul_one, nn, num_max, mx, z7, mul_zero, num_add, add_zero, l1, l2, num_sqrt, Real.sqrt_one, num_div, zero_div,
    a1m1f_zero, c1, c1p, sin_series_zero, num_neg, neg_zero, zero_mul, num_hypot, num_eq, zero_lit, ne_eq, show (N_SERIES (α := ℝ)) = 6 from rfl] at eL
  have hc0 : 0 < Real.cos φ := lt_of_lt_of_le t0 hc
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = if ¬Real.sin φ = 0 ∨ ¬Real.cos α = 0 then Real.cos φ * Real.cos α else 1 := ⟨_, rfl⟩
  rw [← hcs] at eL
  have key : Real.sin φ ^ 2 + (Real.cos φ * Real.cos α) ^ 2 = Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2 := by
    linear_combination (Real.cos α ^ 2) * Real.sin_sq_add_cos_sq φ - (Real.sin φ ^ 2) * Real.sin_sq_add_cos_sq α
  have facts : √(Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2) * (norm2 (Real.sin φ) cs).1 = Real.sin φ ∧
      √(Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2) * (norm2 (Real.sin φ) cs).2 = Real.cos φ * Real.cos α ∧
      (norm2 (Real.sin φ) cs).1 ^ 2 + (norm2 (Real.sin φ) cs).2 ^ 2 = 1 ∧
      ((√(Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2) ≠ 0 ∧ cs = Real.cos φ * Real.cos α) ∨
        (√(Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2) = 0 ∧ Real.sin φ = 0 ∧ Real.cos α = 0 ∧ cs = 1 ∧
          (norm2 (Real.sin φ) cs).1 = 0 ∧ (norm2 (Real.sin φ) cs).2 = 1)) := by
    by_cases d : ¬Real.sin φ = 0 ∨ ¬Real.cos α = 0
    · rw [if_pos d] at hcs
      have pos : 0 < Real.sin φ ^ 2 + cs ^ 2 := by
        rcases d with d | d
        · have := sq_pos_of_ne_zero d; positivity
        · rw [hcs]
          have := sq_pos_of_ne_zero (mul_ne_zero hc0.ne' d); positivity
      obtain ⟨u, s1, s2⟩ := norm2_spec (Real.sin φ) cs pos
      have er : √(Real.sin φ ^ 2 + cs ^ 2) = √(Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2) := by rw [hcs, key]
      rw [er] at s1 s2
      have nz : √(Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2) ≠ 0 := by
        rw [← er]; exact (Real.sqrt_pos.mpr pos).ne'
      exact ⟨s1.symm, by rw [← s2, hcs], u, Or.inl ⟨nz, hcs⟩⟩
    · rw [if_neg d] at hcs
      rw [not_or, not_not, not_not] at d
      obtain ⟨d1, d2⟩ := d
      have n1 : norm2 (Real.sin φ) cs = (0, 1) := by
        simp [norm2, d1, hcs]
      rw [n1, d1, d2]
      exact ⟨by simp, by simp, by simp, Or.inr ⟨by simp, rfl, rfl, hcs, rfl, rfl⟩⟩
  obtain ⟨f1, f2, f3, f4⟩ := facts
  have a3 : (-(0 : ℝ)) = 0 := neg_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [eL] <;>
    first | rfl | exact f1 | exact f2 | exact f3 | exact f4 | skip
  all_goals simp

/-- A line made with no capability (`Geod::line`) can still be positioned by a distance, and gives latitude,
longitude and azimuth. -/
theorem plain_line_caps (g : Geodesic ℝ) (lat1 lon1 azi1 : ℝ) : (GeodesicLine.plain g lat1 lon1 azi1).caps = 35723 := by
  have caps : Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (GEOD_DISTANCE_IN (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_LATITUDE (α := ℝ)))
      (GEOD_AZIMUTH (α := ℝ))) (GEOD_LONG_UNROLL (α := ℝ)) = 35723 := by
    show Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1))
      (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 7)) (Rs.shl 1 9)) (Rs.shl 1 15) = 35723
    decide
  have z00 : ¬ (0 : ℤ) ≠ 0 := by simp
  unfold GeodesicLine.plain GeodesicLine.new GeodesicLine.start
  simp only [id_run, id_pure, z00, if_false, caps]
  simp only [apply_ite (GeodesicLine.caps (α := ℝ)), ite_self]

set_option maxHeartbeats 1600000 in
/-- **The direct problem on the sphere**, as `geod` computes it (`Geod::line` then `Line::position`): with
`σ = s / a`, the latitude is that of the point at arc `σ` along the great circle of azimuth `α`, and the
azimuth is the one of the circle there; the longitude is the start plus the angle between the two
meridians (the one of the textbook formula), reduced to `[-180, 180]`. Away from a destination at a pole, where `cos` of the latitude is set to
`tiny`. -/
theorem position_sphere (g : Geodesic ℝ) (a lat1 lon1 azi1 s : ℝ) (hg : Sphere g a) (h : OffPole lat1) :
    let φ := lat1 * (Real.pi / 180)
    let α := azi1 * (Real.pi / 180)
    let σ := s / a
    let north := Real.cos φ * Real.cos α * Real.cos σ - Real.sin φ * Real.sin σ
    let east := Real.sin α * Real.cos φ
    let up := Real.sin φ * Real.cos σ + Real.cos φ * Real.cos α * Real.sin σ
    √(east ^ 2 + north ^ 2) ≠ 0 →
    let r := (GeodesicLine.plain g lat1 lon1 azi1).position_azimuth s
    r.1 = atan2dx up (√(east ^ 2 + north ^ 2)) ∧ r.2.2 = atan2dx east north ∧
      r.2.1 = ang_normalize (ang_normalize lon1 + ang_normalize (Complex.arg
        ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ / (Real.pi / 180))) := by
  intro φ α σ north east up hne r
  obtain ⟨ll, lf, lf1, lb, la1, la3, lc1p, lb11, -, ls0, lss, lcs, lc0, lun, lsom, lcom⟩ := plain_line_sphere g a lat1 lon1 azi1 hg h
  have caps : (GeodesicLine.plain g lat1 lon1 azi1).caps = 35723 := plain_line_caps g lat1 lon1 azi1
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  rw [← hL] at ll lf lf1 lb la1 la3 lc1p lb11 ls0 lss lcs lc0 lun lsom lcom caps
  have er : r = L.position_azimuth s := by rw [hL]
  have want : Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)) = 904 := by
    show Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 9) = 904
    decide
  have om : Rs.bitAnd (Rs.bitAnd 904 35723) (OUT_ALL (α := ℝ)) = 896 := by
    show Rs.bitAnd (Rs.bitAnd 904 35723) 32640 = 896
    decide
  have arc : ¬ Rs.bitAnd 0 (GEOD_ARCMODE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 1 ≠ 0; decide
  have din : Rs.bitAnd 35723 (Rs.bitAnd (GEOD_DISTANCE_IN (α := ℝ)) (OUT_ALL (α := ℝ))) ≠ 0 := by
    show Rs.bitAnd 35723 (Rs.bitAnd (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) 32640) ≠ 0
    decide
  have n1 : ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_REDUCEDLENGTH (α := ℝ)))
      (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2)))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2))) ≠ 0
    decide
  have n2 : ¬ Rs.bitAnd 896 (GEOD_DISTANCE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) ≠ 0; decide
  have y1 : Rs.bitAnd 896 (GEOD_LONGITUDE (α := ℝ)) ≠ 0 := by
    show Rs.bitAnd 896 (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)) ≠ 0; decide
  have y2 : Rs.bitAnd 896 (GEOD_LATITUDE (α := ℝ)) ≠ 0 := by show Rs.bitAnd 896 (Rs.shl 1 7) ≠ 0; decide
  have y3 : Rs.bitAnd 896 (GEOD_AZIMUTH (α := ℝ)) ≠ 0 := by show Rs.bitAnd 896 (Rs.shl 1 9) ≠ 0; decide
  have n3 : ¬ Rs.bitAnd 896 (Rs.bitOr (GEOD_REDUCEDLENGTH (α := ℝ)) (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2))) ≠ 0
    decide
  have n4 : ¬ Rs.bitAnd 896 (GEOD_AREA (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4)) ≠ 0; decide
  have nf : ¬ (0.01 : ℝ) < |(0 : ℝ)| := by norm_num
  have arcF : ¬ (false = true) := by simp
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have tau : s / (a * (1 + 0)) = σ := by rw [add_zero, mul_one]
  have tau1 : s / (a * 1) = σ := by rw [mul_one]
  have sb : L.calp0 * (L.ssig1 * Real.cos σ + L.csig1 * Real.sin σ) = up := by
    linear_combination (Real.cos σ) * lss + (Real.sin σ) * lcs
  have cb : L.calp0 * (L.csig1 * Real.cos σ - L.ssig1 * Real.sin σ) = north := by
    linear_combination (Real.cos σ) * lcs - (Real.sin σ) * lss
  have hyp : √(L.salp0 ^ 2 + (L.calp0 * (L.csig1 * Real.cos σ - L.ssig1 * Real.sin σ)) ^ 2) = √(east ^ 2 + north ^ 2) := by
    rw [cb, ls0]
  have unr : ¬ Rs.bitAnd 0 (GEOD_LONG_UNROLL (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 (Rs.shl 1 15) ≠ 0; decide
  have hc0 : 0 < Real.cos φ := lt_of_lt_of_le (by unfold tiny; exact Real.sqrt_pos.mpr (by
    set_option exponentiation.threshold 400 in norm_num [num_ofScientific])) h.2
  have meridians : Complex.arg
      ⟨(L.csig1 * Real.cos σ - L.ssig1 * Real.sin σ) * L.comg1 + L.salp0 * (L.ssig1 * Real.cos σ + L.csig1 * Real.sin σ) * L.somg1,
        L.salp0 * (L.ssig1 * Real.cos σ + L.csig1 * Real.sin σ) * L.comg1 - (L.csig1 * Real.cos σ - L.ssig1 * Real.sin σ) * L.somg1⟩ =
      Complex.arg ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ := by
    rcases lcom with ⟨c0, e⟩ | ⟨-, d1, d2, e, e1, e2⟩
    · have cpos : 0 < L.calp0 := lt_of_le_of_ne (by rw [lc0]; exact Real.sqrt_nonneg _) (Ne.symm c0)
      have sq : L.calp0 ^ 2 = Real.cos α ^ 2 + (Real.sin α * Real.sin φ) ^ 2 := by
        rw [lc0]; exact Real.sq_sqrt (by positivity)
      have h1 := Real.sin_sq_add_cos_sq φ
      have h2 := Real.sin_sq_add_cos_sq α
      rw [← Complex.arg_real_mul ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩
        (mul_pos cpos hc0)]
      congr 1
      have e' : L.comg1 = Real.cos φ * Real.cos α := e
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]
        refine mul_left_cancel₀ c0 ?_
        have : L.calp0 * ((L.csig1 * Real.cos σ - L.ssig1 * Real.sin σ) * L.comg1 +
            L.salp0 * (L.ssig1 * Real.cos σ + L.csig1 * Real.sin σ) * L.somg1) =
            north * (Real.cos φ * Real.cos α) + Real.sin α * Real.cos φ * up * (Real.sin α * Real.cos φ * Real.sin φ) := by
          rw [← cb, ← sb, e', lsom, ls0]; ring
        show L.calp0 * _ = _
        rw [this]
        show _ = L.calp0 * (L.calp0 * Real.cos φ * (Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ))
        rw [show ∀ X, L.calp0 * (L.calp0 * Real.cos φ * X) = L.calp0 ^ 2 * (Real.cos φ * X) from fun X => by ring, sq]
        simp only [north, up]
        linear_combination (Real.sin φ * Real.cos φ * Real.cos α * Real.sin σ * Real.sin α ^ 2) * h1 +
          (Real.sin φ * Real.cos φ * Real.cos α * Real.sin σ) * h2
      · rw [Complex.im_ofReal_mul]
        refine mul_left_cancel₀ c0 ?_
        have : L.calp0 * (L.salp0 * (L.ssig1 * Real.cos σ + L.csig1 * Real.sin σ) * L.comg1 -
            (L.csig1 * Real.cos σ - L.ssig1 * Real.sin σ) * L.somg1) =
            Real.sin α * Real.cos φ * up * (Real.cos φ * Real.cos α) - north * (Real.sin α * Real.cos φ * Real.sin φ) := by
          rw [← cb, ← sb, e', lsom, ls0]; ring
        show L.calp0 * _ = _
        rw [this]
        show _ = L.calp0 * (L.calp0 * Real.cos φ * (Real.sin α * Real.sin σ))
        rw [show ∀ X, L.calp0 * (L.calp0 * Real.cos φ * X) = L.calp0 ^ 2 * (Real.cos φ * X) from fun X => by ring, sq]
        simp only [north, up]
        linear_combination (Real.sin α * Real.cos φ * Real.sin σ * Real.cos α ^ 2) * h1 -
          (Real.sin α * Real.cos φ * Real.sin σ * Real.sin φ ^ 2) * h2
    · have d1' : Real.sin φ = 0 := d1
      have c1 : Real.cos φ = 1 := by
        have h1 := Real.sin_sq_add_cos_sq φ
        rw [d1'] at h1
        nlinarith [hc0]
      rw [e, e1, e2, lsom, ls0, d1', c1, d2]
      congr 1
      apply Complex.ext <;> simp
      exact Or.inl rfl
  have main : (L.position_azimuth s).1 = atan2dx up (√(east ^ 2 + north ^ 2)) ∧
      (L.position_azimuth s).2.2 = atan2dx east north ∧
      (L.position_azimuth s).2.1 = ang_normalize (ang_normalize lon1 + ang_normalize (Complex.arg
        ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ / (Real.pi / 180))) := by
    unfold GeodesicLine.position_azimuth GeodesicLine.genposition
    simp only [id_run, id_pure, want, caps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
      or_false, false_or, if_false, if_true, arcF, n1, n2, y1, y2, y3, n3, n4, lf, lb, la1, la3, lc1p, lb11, num_abs,
      num_gt, nf, l1, num_add, num_mul, num_div, num_sub, num_neg, num_sin, num_cos, num_sqrt, num_hypot, num_eq, zero_lit,
      sin_series_zero, show (N_SERIES (α := ℝ)) = 6 from rfl, neg_zero, sub_zero, tau, hyp, hne, sb,
      Bool.false_eq_true, ne_eq, false_or, or_false, unr, la3, num_atan2, zero_mul, add_zero, ll, tau1]
    have dg : (DEGREE : ℝ) = Real.pi / 180 := by simp [DEGREE, HD]; norm_num
    exact ⟨by rw [lf1, one_mul], by rw [cb, ls0], by rw [meridians, dg]⟩
  rw [er]; exact main

/-- The `atan2dx` of `position_sphere` for the latitude is the arc sine: the vector is a unit one. -/
theorem latitude_arcsin (φ α σ : ℝ) :
    let north := Real.cos φ * Real.cos α * Real.cos σ - Real.sin φ * Real.sin σ
    let east := Real.sin α * Real.cos φ
    let up := Real.sin φ * Real.cos σ + Real.cos φ * Real.cos α * Real.sin σ
    √(east ^ 2 + north ^ 2) ≠ 0 → atan2dx up (√(east ^ 2 + north ^ 2)) = Real.arcsin up / (Real.pi / 180) := by
  intro north east up h
  have unit : east ^ 2 + north ^ 2 + up ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.sin_sq_add_cos_sq α
    have h3 := Real.sin_sq_add_cos_sq σ
    simp only [north, east, up]
    linear_combination h1 + (Real.cos φ ^ 2 * (Real.sin σ ^ 2 + Real.cos σ ^ 2)) * h2 +
      (Real.sin φ ^ 2 + Real.cos φ ^ 2 - Real.sin α ^ 2 * Real.cos φ ^ 2) * h3
  have nn : 0 ≤ east ^ 2 + north ^ 2 := by positivity
  have nm : ‖(⟨√(east ^ 2 + north ^ 2), up⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt nn, show up * up = up ^ 2 by ring, unit, Real.sqrt_one]
  rw [atan2dx_eq _ _ (Or.inl h), Complex.arg_of_re_nonneg (Real.sqrt_nonneg _), nm, div_one]

/-- `geod` on the sphere: `Geod::line` then `Line::position` answers the great circle's latitude and azimuth. -/
theorem geod_line_position_sphere (G : ProjModel.Gen.geod.Geod ℝ) (a lat1 lon1 azi1 s : ℝ) (hg : Sphere G.earth a)
    (h : OffPole lat1) :
    let φ := lat1 * (Real.pi / 180)
    let α := azi1 * (Real.pi / 180)
    let σ := s / a
    let north := Real.cos φ * Real.cos α * Real.cos σ - Real.sin φ * Real.sin σ
    let east := Real.sin α * Real.cos φ
    let up := Real.sin φ * Real.cos σ + Real.cos φ * Real.cos α * Real.sin σ
    √(east ^ 2 + north ^ 2) ≠ 0 →
    let r := (G.line lat1 lon1 azi1).position s
    r.1 = Real.arcsin up / (Real.pi / 180) ∧ r.2.2 = atan2dx east north := by
  intro φ α σ north east up hne r
  have e : r = (GeodesicLine.plain G.earth lat1 lon1 azi1).position_azimuth s := rfl
  obtain ⟨h1, h2, -⟩ := position_sphere G.earth a lat1 lon1 azi1 s hg h hne
  rw [e]
  exact ⟨h1.trans (latitude_arcsin φ α σ hne), h2⟩

end ProjModel.Gen.geodesic
