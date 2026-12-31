import ProjProofs.LemmasB
import ProjModel.Gen.engine.datum_ops.s01

/-! # `helmert`: a similarity, with the scale that was asked -/

namespace ProjModel.X3Helmert

noncomputable section

open Real LemmasB Gen.engine.datum_ops

def dist2 (p q : Gen.engine.Coord ℝ) : ℝ := (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2

def det (u v w : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) + u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

def minus (p q : Gen.engine.Coord ℝ) : ℝ × ℝ × ℝ := (p.x - q.x, p.y - q.y, p.z - q.z)

theorem x3_m_exact_cf (f t p : ℝ) : rotation_matrix f t p .Exact .CoordinateFrame =
    #[#[cos t * cos p, cos f * sin p + sin f * sin t * cos p, sin f * sin p - cos f * sin t * cos p],
      #[-cos t * sin p, cos f * cos p - sin f * sin t * sin p, sin f * cos p + cos f * sin t * sin p],
      #[sin t, -sin f * cos t, cos f * cos t]] := rfl
theorem x3_m_exact_pv (f t p : ℝ) : rotation_matrix f t p .Exact .PositionVector =
    #[#[cos t * cos p, -cos t * sin p, sin t],
      #[cos f * sin p + sin f * sin t * cos p, cos f * cos p - sin f * sin t * sin p, -sin f * cos t],
      #[sin f * sin p - cos f * sin t * cos p, sin f * cos p + cos f * sin t * sin p, cos f * cos t]] := rfl
theorem x3_m_linear_cf (f t p : ℝ) : rotation_matrix f t p .Linear .CoordinateFrame =
    #[#[1, p, -t], #[-p, 1, f], #[t, -f, 1]] := by rw [← lit1]; rfl
theorem x3_m_linear_pv (f t p : ℝ) : rotation_matrix f t p .Linear .PositionVector =
    #[#[1, -p, t], #[p, 1, -f], #[-t, f, 1]] := by rw [← lit1]; rfl

/-- The columns `(a, d, g)`, `(b, e, h)`, `(c, f, i)` are those of a rotation. -/
structure Rot (a b c d e f g h i : ℝ) : Prop where
  aa : a ^ 2 + d ^ 2 + g ^ 2 = 1
  bb : b ^ 2 + e ^ 2 + h ^ 2 = 1
  cc : c ^ 2 + f ^ 2 + i ^ 2 = 1
  ab : a * b + d * e + g * h = 0
  ac : a * c + d * f + g * i = 0
  bc : b * c + e * f + h * i = 0
  one : a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) = 1

theorem Rot.x3_length {a b c d e f g h i : ℝ} (r : Rot a b c d e f g h i) (u v w : ℝ) :
    (a * u + b * v + c * w) ^ 2 + (d * u + e * v + f * w) ^ 2 + (g * u + h * v + i * w) ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
  linear_combination u ^ 2 * r.aa + v ^ 2 * r.bb + w ^ 2 * r.cc + 2 * u * v * r.ab + 2 * u * w * r.ac + 2 * v * w * r.bc

theorem Rot.x3_volume {a b c d e f g h i : ℝ} (r : Rot a b c d e f g h i) (u v w u' v' w' u'' v'' w'' : ℝ) :
    det (a * u + b * v + c * w, d * u + e * v + f * w, g * u + h * v + i * w)
      (a * u' + b * v' + c * w', d * u' + e * v' + f * w', g * u' + h * v' + i * w')
      (a * u'' + b * v'' + c * w'', d * u'' + e * v'' + f * w'', g * u'' + h * v'' + i * w'') =
      det (u, v, w) (u', v', w') (u'', v'', w'') := by
  unfold det
  linear_combination (u * (v' * w'' - w' * v'') - v * (u' * w'' - w' * u'') + w * (u' * v'' - v' * u'')) * r.one

theorem x3_m_rot_cf (f t p : ℝ) : Rot (cos t * cos p) (cos f * sin p + sin f * sin t * cos p)
    (sin f * sin p - cos f * sin t * cos p) (-cos t * sin p) (cos f * cos p - sin f * sin t * sin p)
    (sin f * cos p + cos f * sin t * sin p) (sin t) (-sin f * cos t) (cos f * cos t) := by
  have hf := sin_sq_add_cos_sq f
  have ht := sin_sq_add_cos_sq t
  have hp := sin_sq_add_cos_sq p
  constructor <;> grind

theorem x3_m_rot_pv (f t p : ℝ) : Rot (cos t * cos p) (-cos t * sin p) (sin t)
    (cos f * sin p + sin f * sin t * cos p) (cos f * cos p - sin f * sin t * sin p) (-sin f * cos t)
    (sin f * sin p - cos f * sin t * cos p) (sin f * cos p + cos f * sin t * sin p) (cos f * cos t) := by
  have hf := sin_sq_add_cos_sq f
  have ht := sin_sq_add_cos_sq t
  have hp := sin_sq_add_cos_sq p
  constructor <;> grind

/-- What the kernel does, with the nine numbers of the matrix. -/
theorem x3_m_kernel (now : SpatialNow ℝ) : ∃ m : Fin 3 → Fin 3 → ℝ,
    (∀ x y z, spatial_kernel now x y z .Forward =
      ((1 + now.ppm * 1.0e-6) * (m 0 0 * (x - now.px) + m 0 1 * (y - now.py) + m 0 2 * (z - now.pz)) + now.tx,
       (1 + now.ppm * 1.0e-6) * (m 1 0 * (x - now.px) + m 1 1 * (y - now.py) + m 1 2 * (z - now.pz)) + now.ty,
       (1 + now.ppm * 1.0e-6) * (m 2 0 * (x - now.px) + m 2 1 * (y - now.py) + m 2 2 * (z - now.pz)) + now.tz)) ∧
    (now.angles = .Exact → ∀ u v w u' v' w' u'' v'' w'' : ℝ,
      (m 0 0 * u + m 0 1 * v + m 0 2 * w) ^ 2 + (m 1 0 * u + m 1 1 * v + m 1 2 * w) ^ 2 +
        (m 2 0 * u + m 2 1 * v + m 2 2 * w) ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 ∧
      det (m 0 0 * u + m 0 1 * v + m 0 2 * w, m 1 0 * u + m 1 1 * v + m 1 2 * w, m 2 0 * u + m 2 1 * v + m 2 2 * w)
        (m 0 0 * u' + m 0 1 * v' + m 0 2 * w', m 1 0 * u' + m 1 1 * v' + m 1 2 * w', m 2 0 * u' + m 2 1 * v' + m 2 2 * w')
        (m 0 0 * u'' + m 0 1 * v'' + m 0 2 * w'', m 1 0 * u'' + m 1 1 * v'' + m 1 2 * w'',
          m 2 0 * u'' + m 2 1 * v'' + m 2 2 * w'') = det (u, v, w) (u', v', w') (u'', v'', w'')) ∧
    (now.angles = .Linear → ∀ u v w : ℝ,
      (m 0 0 * u + m 0 1 * v + m 0 2 * w) ^ 2 + (m 1 0 * u + m 1 1 * v + m 1 2 * w) ^ 2 +
        (m 2 0 * u + m 2 1 * v + m 2 2 * w) ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 +
          ((now.ry * w - now.rz * v) ^ 2 + (now.rz * u - now.rx * w) ^ 2 + (now.rx * v - now.ry * u) ^ 2)) := by
  refine ⟨fun i j => Rs.idx (Rs.idx (rotation_matrix now.rx now.ry now.rz now.angles now.convention) (i : ℕ)) (j : ℕ),
    ?_, ?_, ?_⟩
  · intro x y z
    unfold spatial_kernel matvec
    num_goal
    rfl
  · intro ha u v w u' v' w' u'' v'' w''
    cases hc : now.convention
    · have r := x3_m_rot_pv now.rx now.ry now.rz
      simp only [ha, x3_m_exact_pv]
      exact ⟨r.x3_length u v w, r.x3_volume u v w u' v' w' u'' v'' w''⟩
    · have r := x3_m_rot_cf now.rx now.ry now.rz
      simp only [ha, x3_m_exact_cf]
      exact ⟨r.x3_length u v w, r.x3_volume u v w u' v' w' u'' v'' w''⟩
  · intro ha u v w
    cases hc : now.convention
    · simp only [ha, x3_m_linear_pv]
      show (1 * u + -now.rz * v + now.ry * w) ^ 2 + (now.rz * u + 1 * v + -now.rx * w) ^ 2 +
        (-now.ry * u + now.rx * v + 1 * w) ^ 2 = _
      ring
    · simp only [ha, x3_m_linear_cf]
      show (1 * u + now.rz * v + -now.ry * w) ^ 2 + (-now.rz * u + 1 * v + now.rx * w) ^ 2 +
        (now.ry * u + -now.rx * v + 1 * w) ^ 2 = _
      ring

/-! ## The step -/

/-- The scale of the transformation at the time `t`: `s` and its rate `ds` are in parts per million. -/
def scaleAt (o : EpochShift ℝ) (ppm dppm t : ℝ) : ℝ := 1 + (ppm + dppm * (t - o.t_epoch)) * 1.0e-6

/-- `helmert +exact`, 3, 7 or 15 parameters, both conventions, any epoch, and `molobadekas +exact`: a similarity. All
distances between points of the same time are multiplied by the scale asked for that time (and by the unit), and
volumes keep their sign: no image is a mirror image when the scale is positive. -/
theorem x3_helmert_exact_similarity (o : EpochShift ℝ) (c : Convention)
    (ppm dppm rx ry rz drx dry drz px py pz : ℝ)
    (law : o.law = .Spatial .Exact c ppm dppm rx ry rz drx dry drz px py pz) (p q r s p' q' r' s' : Gen.engine.Coord ℝ)
    (tq : q.t = p.t) (tr : r.t = p.t) (ts : s.t = p.t) (hp : o.forward p = .ok p') (hq : o.forward q = .ok q')
    (hr : o.forward r = .ok r') (hs : o.forward s = .ok s') :
    let k := o.frame.fr_meter * scaleAt o ppm dppm p.t
    √(dist2 p' q') = |k| * √(dist2 p q) ∧
      det (minus q' p') (minus r' p') (minus s' p') = k ^ 3 * det (minus q p) (minus r p) (minus s p) := by
  intro k
  obtain ⟨m, h1, h2, -⟩ := x3_m_kernel (⟨o.tx + o.dtx * (p.t - o.t_epoch),
    o.ty + o.dty * (p.t - o.t_epoch), o.tz + o.dtz * (p.t - o.t_epoch), ppm + dppm * (p.t - o.t_epoch),
    rx + drx * (p.t - o.t_epoch), ry + dry * (p.t - o.t_epoch), rz + drz * (p.t - o.t_epoch), px, py, pz, .Exact, c⟩ :
    SpatialNow ℝ)
  have h2 := h2 rfl
  have one : ∀ a a' : Gen.engine.Coord ℝ, a.t = p.t → o.forward a = .ok a' →
      a'.x = o.frame.fr_meter * (scaleAt o ppm dppm p.t * (m 0 0 * (a.x - px) + m 0 1 * (a.y - py) + m 0 2 * (a.z - pz)) +
        (o.tx + o.dtx * (p.t - o.t_epoch))) ∧
      a'.y = o.frame.fr_meter * (scaleAt o ppm dppm p.t * (m 1 0 * (a.x - px) + m 1 1 * (a.y - py) + m 1 2 * (a.z - pz)) +
        (o.ty + o.dty * (p.t - o.t_epoch))) ∧
      a'.z = o.frame.fr_meter * (scaleAt o ppm dppm p.t * (m 2 0 * (a.x - px) + m 2 1 * (a.y - py) + m 2 2 * (a.z - pz)) +
        (o.tz + o.dtz * (p.t - o.t_epoch))) := by
    intro a a' ta ok
    unfold EpochShift.forward EpochShift.apply EpochShift.observed_dt at ok
    simp only [law] at ok
    num_at ok
    simp only [Except.ok.injEq, ta, one_mul, h1] at ok
    rw [← ok]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨px', py', pz'⟩ := one p p' rfl hp
  obtain ⟨qx', qy', qz'⟩ := one q q' tq hq
  obtain ⟨rx', ry', rz'⟩ := one r r' tr hr
  obtain ⟨sx', sy', sz'⟩ := one s s' ts hs
  have diff : ∀ a a' : Gen.engine.Coord ℝ, a.t = p.t → o.forward a = .ok a' → minus a' p' =
      (k * (m 0 0 * (a.x - p.x) + m 0 1 * (a.y - p.y) + m 0 2 * (a.z - p.z)),
        k * (m 1 0 * (a.x - p.x) + m 1 1 * (a.y - p.y) + m 1 2 * (a.z - p.z)),
        k * (m 2 0 * (a.x - p.x) + m 2 1 * (a.y - p.y) + m 2 2 * (a.z - p.z))) := by
    intro a a' ta ok
    obtain ⟨e1, e2, e3⟩ := one a a' ta ok
    simp only [minus, e1, e2, e3, px', py', pz', k, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  constructor
  · have e : dist2 p' q' = k ^ 2 * dist2 p q := by
      have d := diff q q' tq hq
      simp only [minus, Prod.mk.injEq] at d
      have l := (h2 (q.x - p.x) (q.y - p.y) (q.z - p.z) 0 0 0 0 0 0).1
      unfold dist2
      rw [← neg_sub q'.x, ← neg_sub q'.y, ← neg_sub q'.z, d.1, d.2.1, d.2.2]
      linear_combination k ^ 2 * l
    rw [e, sqrt_mul (sq_nonneg k), sqrt_sq_eq_abs]
  · rw [diff q q' tq hq, diff r r' tr hr, diff s s' ts hs]
    have v := (h2 (q.x - p.x) (q.y - p.y) (q.z - p.z) (r.x - p.x) (r.y - p.y) (r.z - p.z) (s.x - p.x) (s.y - p.y)
      (s.z - p.z)).2
    have scale : ∀ a b c d e f g h i : ℝ, det (k * a, k * b, k * c) (k * d, k * e, k * f) (k * g, k * h, k * i) =
        k ^ 3 * det (a, b, c) (d, e, f) (g, h, i) := by
      intros; unfold det; ring
    rw [scale, v]
    rfl

/-- `helmert` without `+exact`, 7 or 15 parameters, both conventions, any epoch: almost a similarity. Distances are
multiplied by at least the scale asked for the time, and by at most this scale times `√(1 + |r|²)`, `r` being the three
angles in radians at that time: half a millionth of a millionth more for an angle of `0.2` second of arc. -/
theorem x3_helmert_small_angles (o : EpochShift ℝ) (c : Convention)
    (ppm dppm rx ry rz drx dry drz px py pz : ℝ)
    (law : o.law = .Spatial .Linear c ppm dppm rx ry rz drx dry drz px py pz) (p q p' q' : Gen.engine.Coord ℝ)
    (tq : q.t = p.t) (hp : o.forward p = .ok p') (hq : o.forward q = .ok q') :
    let k := o.frame.fr_meter * scaleAt o ppm dppm p.t
    let u := p.t - o.t_epoch
    |k| * √(dist2 p q) ≤ √(dist2 p' q') ∧ √(dist2 p' q') ≤
      |k| * √(1 + ((rx + drx * u) ^ 2 + (ry + dry * u) ^ 2 + (rz + drz * u) ^ 2)) * √(dist2 p q) := by
  intro k u
  obtain ⟨m, h1, -, h3⟩ := x3_m_kernel (⟨o.tx + o.dtx * (p.t - o.t_epoch),
    o.ty + o.dty * (p.t - o.t_epoch), o.tz + o.dtz * (p.t - o.t_epoch), ppm + dppm * (p.t - o.t_epoch),
    rx + drx * (p.t - o.t_epoch), ry + dry * (p.t - o.t_epoch), rz + drz * (p.t - o.t_epoch), px, py, pz, .Linear, c⟩ :
    SpatialNow ℝ)
  have h3 := h3 rfl (q.x - p.x) (q.y - p.y) (q.z - p.z)
  simp only at h3
  have one : ∀ a a' : Gen.engine.Coord ℝ, a.t = p.t → o.forward a = .ok a' →
      a'.x = o.frame.fr_meter * (scaleAt o ppm dppm p.t * (m 0 0 * (a.x - px) + m 0 1 * (a.y - py) + m 0 2 * (a.z - pz)) +
        (o.tx + o.dtx * (p.t - o.t_epoch))) ∧
      a'.y = o.frame.fr_meter * (scaleAt o ppm dppm p.t * (m 1 0 * (a.x - px) + m 1 1 * (a.y - py) + m 1 2 * (a.z - pz)) +
        (o.ty + o.dty * (p.t - o.t_epoch))) ∧
      a'.z = o.frame.fr_meter * (scaleAt o ppm dppm p.t * (m 2 0 * (a.x - px) + m 2 1 * (a.y - py) + m 2 2 * (a.z - pz)) +
        (o.tz + o.dtz * (p.t - o.t_epoch))) := by
    intro a a' ta ok
    unfold EpochShift.forward EpochShift.apply EpochShift.observed_dt at ok
    simp only [law] at ok
    num_at ok
    simp only [Except.ok.injEq, ta, one_mul, h1] at ok
    rw [← ok]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨px', py', pz'⟩ := one p p' rfl hp
  obtain ⟨qx', qy', qz'⟩ := one q q' tq hq
  set X := q.x - p.x with hX
  set Y := q.y - p.y with hY
  set Z := q.z - p.z with hZ
  set A := rx + drx * u with hA
  set B := ry + dry * u with hB
  set C := rz + drz * u with hC
  have e0 : dist2 p q = X ^ 2 + Y ^ 2 + Z ^ 2 := by unfold dist2; rw [hX, hY, hZ]; ring
  have e : dist2 p' q' = k ^ 2 * (X ^ 2 + Y ^ 2 + Z ^ 2 + ((B * Z - C * Y) ^ 2 + (C * X - A * Z) ^ 2 + (A * Y - B * X) ^ 2)) := by
    rw [← h3]
    unfold dist2
    rw [px', py', pz', qx', qy', qz']
    simp only [k, hX, hY, hZ]
    ring
  have hk : √(k ^ 2) = |k| := sqrt_sq_eq_abs k
  rw [e, e0, ← hk, ← sqrt_mul (sq_nonneg k), ← sqrt_mul (sq_nonneg k), ← sqrt_mul (by positivity)]
  constructor
  · apply sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
    linarith [sq_nonneg (B * Z - C * Y), sq_nonneg (C * X - A * Z), sq_nonneg (A * Y - B * X)]
  · apply sqrt_le_sqrt
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
    linarith [sq_nonneg (A * X + B * Y + C * Z)]

/-- `helmert +theta` (4 parameters, 2 dimensions), any epoch: a similarity of the plane. Distances between points of the
same time are multiplied by the scale for that time (and by the unit), and areas keep their sign. -/
theorem x3_helmert_plane_similarity (o : EpochShift ℝ) (scale dscale theta dtheta : ℝ)
    (law : o.law = .Planar scale dscale theta dtheta) (p q r p' q' r' : Gen.engine.Coord ℝ)
    (tq : q.t = p.t) (tr : r.t = p.t) (hp : o.forward p = .ok p') (hq : o.forward q = .ok q') (hr : o.forward r = .ok r') :
    let k := o.frame.fr_meter * (scale + dscale * (p.t - o.t_epoch))
    √((p'.x - q'.x) ^ 2 + (p'.y - q'.y) ^ 2) = |k| * √((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) ∧
      (q'.x - p'.x) * (r'.y - p'.y) - (q'.y - p'.y) * (r'.x - p'.x) =
        k ^ 2 * ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)) := by
  intro k
  simp only [k]
  clear k
  have hs := sin_sq_add_cos_sq (theta + dtheta * (p.t - o.t_epoch))
  have one : ∀ a a' : Gen.engine.Coord ℝ, a.t = p.t → o.forward a = .ok a' →
      a'.x = o.frame.fr_meter * (cos (theta + dtheta * (p.t - o.t_epoch)) * (scale + dscale * (p.t - o.t_epoch)) * a.x +
        sin (theta + dtheta * (p.t - o.t_epoch)) * (scale + dscale * (p.t - o.t_epoch)) * a.y + o.tx + o.frame.x0) ∧
      a'.y = o.frame.fr_meter * (-(sin (theta + dtheta * (p.t - o.t_epoch)) * (scale + dscale * (p.t - o.t_epoch))) * a.x +
        cos (theta + dtheta * (p.t - o.t_epoch)) * (scale + dscale * (p.t - o.t_epoch)) * a.y + o.ty + o.frame.y0) := by
    intro a a' ta ok
    unfold EpochShift.forward EpochShift.apply EpochShift.observed_dt planar_kernel at ok
    simp only [law] at ok
    num_at ok
    simp only [Except.ok.injEq, ta] at ok
    rw [← ok]
    exact ⟨rfl, rfl⟩
  obtain ⟨px', py'⟩ := one p p' rfl hp
  obtain ⟨qx', qy'⟩ := one q q' tq hq
  obtain ⟨rx', ry'⟩ := one r r' tr hr
  generalize cos (theta + dtheta * (p.t - o.t_epoch)) = c at *
  generalize sin (theta + dtheta * (p.t - o.t_epoch)) = s at *
  generalize scale + dscale * (p.t - o.t_epoch) = w at *
  obtain ⟨k, hk⟩ : ∃ k, k = o.frame.fr_meter * w := ⟨_, rfl⟩
  rw [← hk]
  constructor
  · have e : (p'.x - q'.x) ^ 2 + (p'.y - q'.y) ^ 2 = k ^ 2 * ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) := by
      rw [px', py', qx', qy', hk]
      linear_combination (o.frame.fr_meter * w) ^ 2 * ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) * hs
    rw [e, sqrt_mul (sq_nonneg k), sqrt_sq_eq_abs]
  · rw [px', py', qx', qy', rx', ry', hk]
    linear_combination (o.frame.fr_meter * w) ^ 2 * ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)) * hs

end

end ProjModel.X3Helmert
