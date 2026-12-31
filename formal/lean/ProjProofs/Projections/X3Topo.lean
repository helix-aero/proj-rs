import ProjProofs.LemmasB
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.topocentric.s02

/-! # `topocentric`: the frame of an observer, rigid, east, north and up -/

namespace ProjModel.X3Topo

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-- What `build` stores for an observer at `(lam, phi, h0)` on the ellipsoid `e`. -/
structure Observer (o : topocentric.Topo ℝ) (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h0 : ℝ) : Prop where
  place : (o.x0, o.y0, o.z0) = Gen.engine.geodetic_to_cartesian e lam phi h0
  sinphi : o.sinphi = sin phi
  cosphi : o.cosphi = cos phi
  sinlam : o.sinlam = sin lam
  coslam : o.coslam = cos lam

abbrev V := ℝ × ℝ × ℝ

/-- What the step does to a point of space, the time apart. -/
def seen (o : topocentric.Topo ℝ) (p : V) : V :=
  (-(p.1 - o.x0) * o.sinlam + (p.2.1 - o.y0) * o.coslam,
    -(p.1 - o.x0) * o.sinphi * o.coslam - (p.2.1 - o.y0) * o.sinphi * o.sinlam + (p.2.2 - o.z0) * o.cosphi,
    (p.1 - o.x0) * o.cosphi * o.coslam + (p.2.1 - o.y0) * o.cosphi * o.sinlam + (p.2.2 - o.z0) * o.sinphi)

theorem x3_o_forward (o : topocentric.Topo ℝ) (c : Gen.engine.Coord ℝ) : o.forward c =
    .ok ⟨(seen o (c.x, c.y, c.z)).1, (seen o (c.x, c.y, c.z)).2.1, (seen o (c.x, c.y, c.z)).2.2, c.t⟩ := by
  unfold topocentric.Topo.forward seen
  num_goal

def distance (p q : V) : ℝ := √((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

/-- The point `h` above the place `(lam, phi)` of the ellipsoid. -/
def above (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h : ℝ) : V := Gen.engine.geodetic_to_cartesian e lam phi h

theorem x3_o_above (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h : ℝ) :
    above e lam phi h = ((e.a / √(1 - e.es * sin phi ^ 2) + h) * cos phi * cos lam,
      (e.a / √(1 - e.es * sin phi ^ 2) + h) * cos phi * sin lam,
      (e.a / √(1 - e.es * sin phi ^ 2) * (1 - e.es) + h) * sin phi) := by
  simp only [above, Gen.engine.geodetic_to_cartesian, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a']
  num_goal
  split_ifs with h0
  · simp [h0]
  · rw [show e.es * sin phi * sin phi = e.es * sin phi ^ 2 by ring]

/-- The distance between any two points of space is the distance between their images. -/
theorem x3_topo_rigid (o : topocentric.Topo ℝ) (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h0 : ℝ)
    (hb : Observer o e lam phi h0) (c d c' d' : Gen.engine.Coord ℝ) (hc : o.forward c = .ok c')
    (hd : o.forward d = .ok d') :
    distance (c'.x, c'.y, c'.z) (d'.x, d'.y, d'.z) = distance (c.x, c.y, c.z) (d.x, d.y, d.z) := by
  rw [x3_o_forward] at hc hd
  simp only [Except.ok.injEq] at hc hd
  rw [← hc, ← hd]
  unfold distance seen
  simp only [hb.sinphi, hb.cosphi, hb.sinlam, hb.coslam]
  congr 1
  have hl := sin_sq_add_cos_sq lam
  have hp := sin_sq_add_cos_sq phi
  generalize hX : c.x - d.x = X
  generalize hY : c.y - d.y = Y
  generalize hZ : c.z - d.z = Z
  have ex : c.x - o.x0 = X + (d.x - o.x0) := by rw [← hX]; ring
  have ey : c.y - o.y0 = Y + (d.y - o.y0) := by rw [← hY]; ring
  have ez : c.z - o.z0 = Z + (d.z - o.z0) := by rw [← hZ]; ring
  rw [ex, ey, ez]
  linear_combination ((X * cos lam + Y * sin lam) ^ 2 + Z ^ 2) * hp + (X ^ 2 + Y ^ 2) * hl

/-- The three axes: the vertical of the observer is the third one, `h` on it being at `h - h0`; a small step to the east
goes along the first one and a small step to the north along the second one, both at their true length. -/
theorem x3_topo_axes (o : topocentric.Topo ℝ) (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h0 : ℝ) (h1 : 0 ≤ e.es)
    (h2 : e.es < 1) (hb : Observer o e lam phi h0) :
    (∀ h : ℝ, seen o (above e lam phi h) = (0, 0, h - h0)) ∧
      HasDerivAt (fun l => seen o (above e l phi h0)) ((e.a / √(1 - e.es * sin phi ^ 2) + h0) * cos phi, 0, 0) lam ∧
      HasDerivAt (fun p => seen o (above e lam p h0))
        (0, e.a * (1 - e.es) / √(1 - e.es * sin phi ^ 2) ^ 3 + h0, 0) phi := by
  have hl := sin_sq_add_cos_sq lam
  have hp := sin_sq_add_cos_sq phi
  have hw : 0 < 1 - e.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  have pl := hb.place
  change _ = above e lam phi h0 at pl
  rw [x3_o_above] at pl
  simp only [Prod.mk.injEq] at pl
  obtain ⟨p1, p2, p3⟩ := pl
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold seen
    rw [x3_o_above, hb.sinphi, hb.cosphi, hb.sinlam, hb.coslam, p1, p2, p3]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination (-(h - h0) * cos phi * sin phi) * hl
    · linear_combination ((h - h0) * cos phi ^ 2) * hl + (h - h0) * hp
  · have ds := hasDerivAt_sin lam
    have dc := hasDerivAt_cos lam
    simp only [x3_o_above, seen, hb.sinphi, hb.cosphi, hb.sinlam, hb.coslam]
    generalize e.a / √(1 - e.es * sin phi ^ 2) = n
    have X := (dc.const_mul ((n + h0) * cos phi)).sub_const o.x0
    have Y := (ds.const_mul ((n + h0) * cos phi)).sub_const o.y0
    refine HasDerivAt.prodMk (((X.neg.mul_const _).add (Y.mul_const _)).congr_deriv ?_) (HasDerivAt.prodMk
      ((((X.neg.mul_const _).mul_const _).sub ((Y.mul_const _).mul_const _)).add_const _ |>.congr_deriv ?_)
      ((((X.mul_const _).mul_const _).add ((Y.mul_const _).mul_const _)).add_const _ |>.congr_deriv ?_))
    · linear_combination ((n + h0) * cos phi) * hl
    · ring
    · ring
  · obtain ⟨w, hwd⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
    have w0 : 0 < w := by rw [hwd]; exact sqrt_pos.mpr hw
    have w2 : w ^ 2 = 1 - e.es * sin phi ^ 2 := by rw [hwd]; exact sq_sqrt hw.le
    have ds := hasDerivAt_sin phi
    have dc := hasDerivAt_cos phi
    have dn : HasDerivAt (fun p => e.a / √(1 - e.es * sin p ^ 2)) (e.a * (e.es * sin phi * cos phi) / w ^ 3) phi := by
      have r := (((ds.pow 2).const_mul e.es).const_sub 1).sqrt (by simpa using hw.ne')
      refine ((hasDerivAt_const phi e.a).div r (by simpa using (sqrt_pos.mpr hw).ne')).congr_deriv ?_
      simp only [Pi.pow_apply, ← hwd]
      field_simp
      ring
    simp only [x3_o_above, seen, hb.sinphi, hb.cosphi, hb.sinlam, hb.coslam]
    rw [← hwd]
    have R := ((dn.add_const h0).mul dc)
    have X := (R.mul_const (cos lam)).sub_const o.x0
    have Y := (R.mul_const (sin lam)).sub_const o.y0
    have Z := (((dn.mul_const (1 - e.es)).add_const h0).mul ds).sub_const o.z0
    have k : e.a / w = e.a * (1 - e.es * sin phi ^ 2) / w ^ 3 := by rw [← w2]; field_simp
    refine HasDerivAt.prodMk (((X.neg.mul_const _).add (Y.mul_const _)).congr_deriv ?_) (HasDerivAt.prodMk
      (((((X.neg.mul_const _).mul_const _).sub ((Y.mul_const _).mul_const _)).add (Z.mul_const _)).congr_deriv ?_)
      (((((X.mul_const _).mul_const _).add ((Y.mul_const _).mul_const _)).add (Z.mul_const _)).congr_deriv ?_))
    · ring
    · rw [← hwd, k]
      generalize w ^ 3 = W
      generalize sin phi = s at *
      generalize cos phi = c at *
      linear_combination (-(e.a * (e.es * s * c) / W * c + (e.a * (1 - e.es * s ^ 2) / W + h0) * -s) * s) * hl +
        (h0 + e.a / W * (1 - e.es * (1 + s ^ 2))) * hp
    · rw [← hwd, k]
      generalize w ^ 3 = W
      generalize sin phi = s at *
      generalize cos phi = c at *
      linear_combination ((e.a * (e.es * s * c) / W * c + (e.a * (1 - e.es * s ^ 2) / W + h0) * -s) * c) * hl +
        (e.a * e.es * s * c / W) * hp

/-- The horizon: nothing of the solid ellipsoid is higher than the ground plane of the observer, at `-h0`. -/
theorem x3_topo_horizon (o : topocentric.Topo ℝ) (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h0 : ℝ) (ha : 0 < e.a)
    (h1 : 0 ≤ e.es) (h2 : e.es < 1) (hb : Observer o e lam phi h0) (q : V)
    (solid : (q.1 ^ 2 + q.2.1 ^ 2) / e.a ^ 2 + q.2.2 ^ 2 / (e.a ^ 2 * (1 - e.es)) ≤ 1) : (seen o q).2.2 ≤ -h0 := by
  obtain ⟨x, y, z⟩ := q
  have hl := sin_sq_add_cos_sq lam
  have hp := sin_sq_add_cos_sq phi
  have hE : 0 < 1 - e.es := by linarith
  have hw : 0 < 1 - e.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  obtain ⟨w, hwd⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hwd]; exact sqrt_pos.mpr hw
  have w2 : w ^ 2 = 1 - e.es * sin phi ^ 2 := by rw [hwd]; exact sq_sqrt hw.le
  have pl := hb.place
  change _ = above e lam phi h0 at pl
  rw [x3_o_above, ← hwd] at pl
  simp only [Prod.mk.injEq] at pl
  obtain ⟨p1, p2, p3⟩ := pl
  simp only at solid
  have solid' : (x ^ 2 + y ^ 2) * (1 - e.es) + z ^ 2 ≤ e.a ^ 2 * (1 - e.es) := by
    have := mul_le_mul_of_nonneg_right solid (by positivity : 0 ≤ e.a ^ 2 * (1 - e.es))
    rw [one_mul] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  obtain ⟨u, hu⟩ : ∃ u, u = x * cos lam + y * sin lam := ⟨_, rfl⟩
  have hu2 : u ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have : u ^ 2 + (x * sin lam - y * cos lam) ^ 2 = x ^ 2 + y ^ 2 := by
      rw [hu]; linear_combination (x ^ 2 + y ^ 2) * hl
    linarith [sq_nonneg (x * sin lam - y * cos lam)]
  have top : u * cos phi + z * sin phi ≤ e.a * w := by
    apply le_of_sq_le_sq _ (by positivity)
    have a1 : (1 - e.es) * (u * cos phi + z * sin phi) ^ 2 + ((1 - e.es) * u * sin phi - z * cos phi) ^ 2 =
        (u ^ 2 * (1 - e.es) + z ^ 2) * (cos phi ^ 2 + (1 - e.es) * sin phi ^ 2) := by ring
    have a2 : cos phi ^ 2 + (1 - e.es) * sin phi ^ 2 = w ^ 2 := by rw [w2]; linear_combination hp
    have a3 : (u ^ 2 * (1 - e.es) + z ^ 2) * w ^ 2 ≤ e.a ^ 2 * (1 - e.es) * w ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg w)
      linarith [mul_le_mul_of_nonneg_right hu2 hE.le]
    rw [a2] at a1
    have a4 : (1 - e.es) * (u * cos phi + z * sin phi) ^ 2 ≤ (1 - e.es) * (e.a * w) ^ 2 := by
      linarith [sq_nonneg ((1 - e.es) * u * sin phi - z * cos phi)]
    exact le_of_mul_le_mul_left a4 hE
  have foot : (e.a / w + h0) * cos phi * cos phi + (e.a / w * (1 - e.es) + h0) * sin phi * sin phi = h0 + e.a * w := by
    have : e.a / w * w ^ 2 = e.a * w := by field_simp
    rw [← this, w2]
    linear_combination (h0 + e.a / w) * hp
  have ex : (seen o (x, y, z)).2.2 = u * cos phi + z * sin phi -
      ((e.a / w + h0) * cos phi * cos phi + (e.a / w * (1 - e.es) + h0) * sin phi * sin phi) := by
    unfold seen
    simp only [hb.sinphi, hb.cosphi, hb.sinlam, hb.coslam, p1, p2, p3, hu]
    linear_combination (-(e.a / w + h0) * cos phi * cos phi) * hl
  rw [ex, foot]
  linarith

/-- `+proj=topocentric` given by `lon_0`, `lat_0` and `h_0`: every step built is that of an observer at this place, for
which the theorems above are true. -/
theorem x3_topo_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (hx : Gen.engine.Params.flag (α := ℝ) params "X_0" = false)
    (hb : topocentric.build "topocentric" params frame = .ok (some step)) :
    ∃ (o : topocentric.Topo ℝ) (h0 : ℝ), step = o.toStep ∧
      ((Gen.engine.Params.number (α := ℝ) params "h_0" = .ok none ∧ h0 = 0) ∨
        Gen.engine.Params.number (α := ℝ) params "h_0" = .ok (some h0)) ∧
      Observer o frame.earth frame.lam0 frame.phi0 h0 := by
  unfold topocentric.build at hb
  simp only [hx, ne_eq, not_true_eq_false, ite_false, Bool.false_eq_true, false_and, false_or, not_false_eq_true] at hb
  num_at hb
  split at hb
  · cases hb
  split at hb
  · cases hb
  split at hb
  · cases hb
  cases hn : Gen.engine.Params.number (α := ℝ) params "h_0" with
  | error e => rw [hn] at hb; cases hb
  | ok v =>
    rw [hn] at hb
    simp only [Except.ok.injEq, Option.some.injEq] at hb
    refine ⟨_, v.getD 0, hb.symm, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    cases v with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some h => exact Or.inr rfl

end

end ProjModel.X3Topo
