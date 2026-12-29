import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjModel.Gen.engine.s02

/-! # `build_utm`: the zone and the constants of the frame it builds -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine

open LotC

private theorem zone_of_index (n : ℤ) (h0 : 0 ≤ n) (h1 : n ≤ 60) :
    ((Rs.rangeI (0 : Int) (60 : Int)).reverse.find? (fun (zone : Int) => decide ((Num.ofInt zone : ℝ) ≤ (n : ℝ)))).getD 0
      = min n 59 := by
  have e : (fun (zone : Int) => decide ((Num.ofInt zone : ℝ) ≤ (n : ℝ))) = fun zone => decide (zone ≤ n) := by
    funext z
    exact decide_eq_decide.mpr Int.cast_le
  rw [e]
  simp only [Rs.rangeI, ← Array.find?_toList, Array.toList_reverse, Array.toList_map, Array.toList_range]
  interval_cases n <;> decide

/-- The zone picked from `lon_0` contains it: its central meridian is at most 3 degrees (`π/60`) away. -/
theorem utm_zone_contains (lam : ℝ) (h : |lam| ≤ Real.pi) :
    let index := ⌊(lam + Real.pi) * 30 / Real.pi⌋
    let zone := ((Rs.rangeI (0 : Int) (60 : Int)).reverse.find? (fun (z : Int) => decide ((Num.ofInt z : ℝ) ≤ (index : ℝ)))).getD 0 + 1
    1 ≤ zone ∧ zone ≤ 60 ∧ |lam - (((zone : ℝ) - 1 / 2) * Real.pi / 30 - Real.pi)| ≤ Real.pi / 60 := by
  intro index zone
  have hp := Real.pi_pos
  obtain ⟨hl, hr⟩ := abs_le.mp h
  obtain ⟨q, hq⟩ : ∃ q, q = (lam + Real.pi) * 30 / Real.pi := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; apply div_nonneg _ hp.le; nlinarith
  have q60 : q ≤ 60 := by rw [hq, div_le_iff₀ hp]; nlinarith
  have hi : index = ⌊q⌋ := by rw [hq]
  have i0 : 0 ≤ index := by rw [hi]; exact Int.floor_nonneg.mpr q0
  have i60 : index ≤ 60 := by
    rw [hi]; exact Int.floor_le_iff.mpr (by push_cast; linarith)
  have hz : zone = min index 59 + 1 := by simp only [zone, zone_of_index index i0 i60]
  have lamq : lam = q * Real.pi / 30 - Real.pi := by rw [hq]; field_simp; ring
  have f1 : (index : ℝ) ≤ q := by rw [hi]; exact Int.floor_le q
  have f2 : q < index + 1 := by rw [hi]; exact Int.lt_floor_add_one q
  have near : |q - ((zone : ℝ) - 1 / 2)| ≤ 1 / 2 := by
    rw [abs_le, hz]
    rcases le_or_gt index 59 with c | c
    · rw [min_eq_left c]; push_cast; constructor <;> linarith
    · have : index = 60 := by omega
      rw [this] at f1 ⊢
      norm_num at f1 ⊢
      constructor <;> linarith
  refine ⟨by omega, by omega, ?_⟩
  rw [lamq, show q * Real.pi / 30 - Real.pi - (((zone : ℝ) - 1 / 2) * Real.pi / 30 - Real.pi) =
    (q - ((zone : ℝ) - 1 / 2)) * (Real.pi / 30) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 30)]
  calc |q - ((zone : ℝ) - 1 / 2)| * (Real.pi / 30) ≤ 1 / 2 * (Real.pi / 30) := by
        exact mul_le_mul_of_nonneg_right near (by positivity)
    _ = Real.pi / 60 := by ring

/-- `tmerc::utm_central_meridian`: zone `z` is centred `6 z - 183` degrees east. -/
theorem utm_central_meridian_degrees (z : tmerc.UtmZone) :
    (tmerc.utm_central_meridian z : ℝ) = (6 * (z.f0 : ℝ) - 183) * (Real.pi / 180) := by
  unfold tmerc.utm_central_meridian
  simp only [num_sub, num_div, num_mul, num_pi, show (0.5 : ℝ) = 1 / 2 by norm_num, show (30.0 : ℝ) = 30 by norm_num]
  show ((z.f0 : ℝ) - 1 / 2) * Real.pi / 30 - Real.pi = _
  ring

/-- The frame `utm` hands to the transverse Mercator for zone `z`. -/
private noncomputable def utmFrame (f : Frame ℝ) (params : Params) (z : ℤ) : Frame ℝ :=
  { f with
    lam0 := tmerc.utm_central_meridian ⟨z⟩, phi0 := 0, k0 := 0.9996, x0 := 500000.0,
    y0 := if Params.is_on (α := ℝ) params "south" = true then 10000000.0 else 0 }

private theorem try_new_ok (z : ℤ) (h1 : 1 ≤ z) (h60 : z ≤ 60) : tmerc.UtmZone.try_new (α := ℝ) z = .ok ⟨z⟩ := by
  unfold tmerc.UtmZone.try_new
  have : (0 : ℤ) ≤ z ∧ z ≤ 2 ^ 8 - 1 := ⟨by omega, by omega⟩
  simp [this, h1, h60]
  rw [if_pos (by omega : z ≤ 255)]
  simp [h1, not_lt.mpr h60]
  try rfl

/-- `+proj=utm` without `+zone`, Poder/Engsager algorithm: the step is the transverse Mercator with `k0 = 0.9996`, false easting
500 km, false northing 10 000 km with `+south`, and the central meridian of a zone at most 3 degrees from `lon_0`. -/
theorem build_utm_zone_of_lon_0 (params : Params) (f : Frame ℝ) (hes : f.earth.es ≠ 0) (hl : |f.lam0| ≤ 1000)
    (hw : |angle.adjlon f.lam0| ≤ Real.pi) (hz : Params.text (α := ℝ) params "zone" = none)
    (ha : tmerc_algo (α := ℝ) params = .ok .Exact) :
    ∃ z : ℤ, 1 ≤ z ∧ z ≤ 60 ∧ |angle.adjlon f.lam0 - (((z : ℝ) - 1 / 2) * Real.pi / 30 - Real.pi)| ≤ Real.pi / 60 ∧
      (utmFrame f params z).lam0 = (6 * (z : ℝ) - 183) * (Real.pi / 180) ∧
      build_utm params f = .ok (classic_tmerc (utmFrame f params z)) := by
  obtain ⟨z1, z60, near⟩ := utm_zone_contains _ hw
  refine ⟨_, z1, z60, near, utm_central_meridian_degrees _, ?_⟩
  have hl' : (-1000.0 : ℝ) ≤ f.lam0 ∧ f.lam0 ≤ 1000.0 := by
    have := abs_le.mp hl; norm_num; exact this
  have range : ∀ q : ℤ, 1 ≤ q → q ≤ 60 → 0 ≤ q ∧ q ≤ 2 ^ 32 - 1 := fun q a b => ⟨by omega, by omega⟩
  unfold build_utm
  simp only [ellipsoid.Ellipsoid.es', num_eq, show (0.0 : ℝ) = 0 by norm_num, hes, ite_false, num_le, hl', decide_true,
    Bool.and_self, not_true_eq_false, hz, num_floor, num_add, num_mul, num_div, num_pi, show (30.0 : ℝ) = 30 by norm_num,
    range _ z1 z60, and_self, ite_true, Except.mapError, try_new_ok _ z1 z60, ha, bind, Except.bind, pure, Except.pure]
  unfold utmFrame
  cases h : Params.is_on (α := ℝ) params "south" <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] <;> rfl

/-- A `+zone` outside 1 to 60 is refused. -/
theorem build_utm_refuses_zone (params : Params) (f : Frame ℝ) (text : String) (z : ℤ)
    (hz : Params.text (α := ℝ) params "zone" = some text) (hi : Params.integer (α := ℝ) params "zone" = .ok (some z))
    (out : z < 1 ∨ 60 < z) : ∃ e, build_utm params f = .error e := by
  cases h : build_utm params f with
  | error e => exact ⟨e, rfl⟩
  | ok step =>
    exfalso
    have bad : ∀ q : ℤ, q = z → ∀ u, tmerc.UtmZone.try_new (α := ℝ) q = .ok u → False := by
      intro q hq u hu
      unfold tmerc.UtmZone.try_new at hu
      by_cases c : 0 ≤ q ∧ q ≤ 2 ^ 8 - 1
      · have c2 : ¬ (1 ≤ q ∧ q ≤ 60) := by omega
        rw [if_pos c] at hu
        simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hu
        rw [if_pos (by simpa [not_and] using c2)] at hu
        cases hu
      · rw [if_neg c] at hu; cases hu
    unfold build_utm at h
    simp only [hz, hi, Except.mapError, Rs.okOr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases c0 : Num.eq (ellipsoid.Ellipsoid.es' f.earth) (0.0 : ℝ)
    · rw [if_pos c0] at h; cases h
    rw [if_neg c0] at h
    by_cases c1 : ¬(decide ((-1000.0 : ℝ) ≤ f.lam0) && decide (f.lam0 ≤ (1000.0 : ℝ))) = true
    · rw [if_pos c1] at h; cases h
    rw [if_neg c1] at h
    by_cases c2 : 0 ≤ z ∧ z ≤ 2 ^ 32 - 1
    · rw [if_pos c2] at h
      simp only at h
      cases hu : tmerc.UtmZone.try_new (α := ℝ) z with
      | error e => simp only [hu] at h; cases h
      | ok u => exact bad z rfl u hu
    · rw [if_neg c2] at h; cases h

end ProjModel.Gen.engine
