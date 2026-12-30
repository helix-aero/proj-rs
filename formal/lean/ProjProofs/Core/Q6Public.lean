import ProjProofs.LemmasA
import ProjModel.Gen.math
import ProjModel.Gen.lcc.batch.s01
import ProjModel.Gen.merc.batch.s01
import ProjModel.Gen.tmerc.batch.s01
import ProjModel.Gen.geodesic.s00

/-! # Public functions of the projections and of the geodesic lines -/

namespace ProjModel.Gen
open Real ProjModel.LotA

/-- A latitude given by `phi2` is one of the globe, never a pole nor beyond, and it is the one of the kernels. -/
theorem q6_phi2_range (ts e : ℝ) :
    (∀ v, math.phi2 ts e = .ok v → |v| < π / 2) ∧ (∀ v, math.phi2 ts e = .ok v ↔ projmath.phi2 ts e = .ok v) := by
  have h2 : ∀ v, math.phi2 ts e = .ok v ↔ projmath.phi2 ts e = .ok v := by
    intro v
    unfold math.phi2
    cases projmath.phi2 ts e <;> simp [Except.mapError]
  refine ⟨fun v h => ?_, h2⟩
  have h3 := (h2 v).1 h
  unfold projmath.phi2 at h3
  dsimp only at h3
  revert h3
  generalize projmath.sinhpsi2tanphi (α := ℝ) _ e = r
  intro h3
  cases r with
  | error x => cases h3
  | ok t =>
    cases h3
    exact abs_lt.2 ⟨neg_pi_div_two_lt_arctan t, arctan_lt_pi_div_two t⟩

/-- The number of a UTM zone that was accepted is the one asked, from 1 to 60, and every one of these is accepted. -/
theorem q6_utm_zone (n : Int) :
    (∀ z, tmerc.UtmZone.try_new (α := ℝ) n = .ok z → tmerc.UtmZone.number (α := ℝ) z = n ∧ 1 ≤ n ∧ n ≤ 60) ∧
    (1 ≤ n → n ≤ 60 → ∃ z, tmerc.UtmZone.try_new (α := ℝ) n = .ok z) := by
  unfold tmerc.UtmZone.try_new
  constructor
  · intro z h
    split at h
    · next m hm =>
      split at hm
      · cases hm
        split at h
        · cases h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_iff, not_not] at hc
          exact ⟨rfl, hc.1, hc.2⟩
      · cases hm
    · cases h
  · intro h1 h2
    have h3 : (0 : Int) ≤ n ∧ n ≤ 2 ^ 8 - 1 := by omega
    rw [ite_eq_left h3]
    dsimp only
    rw [ite_eq_right (by simp [h1, h2])]
    exact ⟨_, rfl⟩

section points
variable {α : Type} [Num α]

private theorem q6_point {E B : Type} (r : Except E B) (f : B → α × α) :
    (∀ b, r = .ok b → (Option.map f r.toOption).getD (Num.nan, Num.nan) = f b) ∧
    (∀ e, r = .error e → (Option.map f r.toOption).getD (Num.nan, Num.nan) = ((Num.nan : α), (Num.nan : α))) :=
  ⟨fun b h => by rw [h]; rfl, fun e h => by rw [h]; rfl⟩

/-- In a batch, a row whose point is refused has NaN in both columns, never one good number beside a bad one, and an
accepted row is the answer for one point. Forward, for the three conformal projections, in degrees and in radians. -/
theorem q6_batch_forward_rows (l : lcc.Lcc α) (m : merc.Mercator α) (t : tmerc.Tmerc α) (x y : α) :
    (∀ p, l.forward x y = .ok p → lcc.batch.Forward.point ⟨l⟩ x y = (p.east, p.north)) ∧
    (∀ e, l.forward x y = .error e → lcc.batch.Forward.point ⟨l⟩ x y = (Num.nan, Num.nan)) ∧
    (∀ p, m.forward x y = .ok p → merc.batch.Forward.point ⟨m⟩ x y = (p.east, p.north)) ∧
    (∀ e, m.forward x y = .error e → merc.batch.Forward.point ⟨m⟩ x y = (Num.nan, Num.nan)) ∧
    (∀ p, m.forward_rad x y = .ok p → merc.batch.ForwardRad.point ⟨m⟩ x y = (p.east, p.north)) ∧
    (∀ e, m.forward_rad x y = .error e → merc.batch.ForwardRad.point ⟨m⟩ x y = (Num.nan, Num.nan)) ∧
    (∀ p, t.forward x y = .ok p → tmerc.batch.Forward.point ⟨t⟩ x y = (p.east, p.north)) ∧
    (∀ e, t.forward x y = .error e → tmerc.batch.Forward.point ⟨t⟩ x y = (Num.nan, Num.nan)) ∧
    (∀ p, t.forward_rad x y = .ok p → tmerc.batch.ForwardRad.point ⟨t⟩ x y = (p.east, p.north)) ∧
    (∀ e, t.forward_rad x y = .error e → tmerc.batch.ForwardRad.point ⟨t⟩ x y = (Num.nan, Num.nan)) :=
  ⟨(q6_point _ _).1, (q6_point _ _).2, (q6_point _ _).1, (q6_point _ _).2, (q6_point _ _).1, (q6_point _ _).2,
    (q6_point _ _).1, (q6_point _ _).2, (q6_point _ _).1, (q6_point _ _).2⟩

/-- The same for the way back. -/
theorem q6_batch_inverse_rows (l : lcc.Lcc α) (m : merc.Mercator α) (t : tmerc.Tmerc α) (x y : α) :
    (∀ p, l.inverse ⟨x, y⟩ = .ok p → lcc.batch.Inverse.point ⟨l⟩ x y = (p.lon_deg, p.lat_deg)) ∧
    (∀ e, l.inverse ⟨x, y⟩ = .error e → lcc.batch.Inverse.point ⟨l⟩ x y = (Num.nan, Num.nan)) ∧
    (∀ p, m.inverse ⟨x, y⟩ = .ok p → merc.batch.Inverse.point ⟨m⟩ x y = (p.lon_deg, p.lat_deg)) ∧
    (∀ e, m.inverse ⟨x, y⟩ = .error e → merc.batch.Inverse.point ⟨m⟩ x y = (Num.nan, Num.nan)) ∧
    (∀ p, m.inv_unit x y = .ok p → merc.batch.InverseUnit.point ⟨m⟩ x y = p) ∧
    (∀ e, m.inv_unit x y = .error e → merc.batch.InverseUnit.point ⟨m⟩ x y = (Num.nan, Num.nan)) ∧
    (∀ p, t.inverse ⟨x, y⟩ = .ok p → tmerc.batch.Inverse.point ⟨t⟩ x y = (p.lon_deg, p.lat_deg)) ∧
    (∀ e, t.inverse ⟨x, y⟩ = .error e → tmerc.batch.Inverse.point ⟨t⟩ x y = (Num.nan, Num.nan)) := by
  refine ⟨(q6_point _ _).1, (q6_point _ _).2, (q6_point _ _).1, (q6_point _ _).2, ?_, ?_, (q6_point _ _).1,
    (q6_point _ _).2⟩
  · intro p h; unfold merc.batch.InverseUnit.point; dsimp only; rw [h]; rfl
  · intro e h; unfold merc.batch.InverseUnit.point; dsimp only; rw [h]; rfl

end points

set_option exponentiation.threshold 400 in
/-- The smallest number that the geodesic solver puts for a zero is above zero, and its square is the smallest normal
double. -/
theorem q6_tiny : 0 < (geodesic.tiny : ℝ) ∧ (geodesic.tiny : ℝ) ^ 2 = 22250738585072014 / 10 ^ 324 := by
  have h : (geodesic.tiny : ℝ) = √(2.2250738585072014e-308 : ℝ) := rfl
  have e : (2.2250738585072014e-308 : ℝ) = 22250738585072014 / 10 ^ 324 := by norm_num
  have p : (0 : ℝ) < 22250738585072014 / 10 ^ 324 := by positivity
  rw [h, e]
  exact ⟨Real.sqrt_pos.2 p, Real.sq_sqrt p.le⟩

/-- `position` on a line that was not made to take a distance: the distance asked stands, and nothing else is made up
from it. -/
theorem q6_position_refused (l : geodesic.GeodesicLine ℝ) (d : ℝ)
    (hc : Rs.bitAnd l.caps (Rs.bitAnd (geodesic.GEOD_DISTANCE_IN (α := ℝ)) (geodesic.OUT_ALL (α := ℝ))) = 0) :
    geodesic.GeodesicLine.position l d = (0, 0, d, 0, 0) := by
  have hf : Rs.bitAnd (0 : Int) (geodesic.GEOD_ARCMODE (α := ℝ)) = 0 := by
    unfold geodesic.GEOD_ARCMODE; decide
  have h : ∀ w : Int, geodesic.GeodesicLine.genposition l 0 d w = geodesic.nothing_computed := by
    intro w
    unfold geodesic.GeodesicLine.genposition
    simp [hf, hc, geodesic.nothing_computed, pure, Id.run]
  have z : Rs.bitAnd (0 : Int) (geodesic.GEOD_DISTANCE (α := ℝ)) = 0 := by
    unfold geodesic.GEOD_DISTANCE geodesic.CAP_C1; decide
  unfold geodesic.GeodesicLine.position
  simp only [h]
  rw [ite_eq_right (by show ¬ (Rs.bitAnd (0 : Int) _ ≠ 0); rw [z]; simp)]
  show ((0.0 : ℝ), (0.0 : ℝ), d, (0.0 : ℝ), (0.0 : ℝ)) = _
  rw [lit0]

/-- The third point of a line: asked by arc, `arc` gives back exactly the arc asked; asked by distance, `distance`
gives back exactly the distance asked. The capabilities and the start of the line do not change. -/
theorem q6_third_point {α : Type} [Num α] (l : geodesic.GeodesicLine α) (flags : Int) (v : α) :
    let m := geodesic.GeodesicLine.gen_set_distance l flags v
    (if Rs.bitAnd flags (geodesic.GEOD_ARCMODE (α := α)) ≠ 0 then m.arc = v else m.distance = v) ∧
      m.capabilities = l.capabilities ∧ m.lat1 = l.lat1 ∧ m.lon1 = l.lon1 ∧ m.azi1 = l.azi1 := by
  intro m
  have hm : m = if Rs.bitAnd flags (geodesic.GEOD_ARCMODE (α := α)) ≠ 0 then geodesic.GeodesicLine.set_arc l v
      else geodesic.GeodesicLine.set_distance l v := by
    show geodesic.GeodesicLine.gen_set_distance l flags v = _
    unfold geodesic.GeodesicLine.gen_set_distance
    split <;> rfl
  rw [hm]
  split
  · unfold geodesic.GeodesicLine.set_arc
    dsimp only [Id.run]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.Gen
