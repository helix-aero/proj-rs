import ProjProofs.LemmasB
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.nsper.s02

/-! # `nsper +ellipsoidal`: what the ellipsoid hides from the observer -/

namespace ProjModel.X3Eye

set_option maxHeartbeats 1000000

noncomputable section

open Real LemmasB ProjModel.Gen.projections

abbrev V := ℝ × ℝ × ℝ

/-- The point `h` above the place `(lam, phi)` of the ellipsoid. -/
def above (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h : ℝ) : V := Gen.engine.geodetic_to_cartesian e lam phi h

/-- Inside the solid ellipsoid, its surface left out. -/
def Inside (e : Gen.ellipsoid.Ellipsoid ℝ) (p : V) : Prop :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / (1 - e.es) < e.a ^ 2

/-- Going from `p` to the eye, one meets the inside of the ellipsoid. -/
def Hides (e : Gen.ellipsoid.Ellipsoid ℝ) (eye p : V) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Inside e (p + t • (eye - p))

/-- How much the line from `p` to the eye rises, on the vertical of the place. -/
def rise (lam phi : ℝ) (eye p : V) : ℝ :=
  cos phi * cos lam * (eye.1 - p.1) + cos phi * sin lam * (eye.2.1 - p.2.1) + sin phi * (eye.2.2 - p.2.2)

def eyeOf (o : nsper.Perspective ℝ) : V := (Rs.idx o.viewpoint 0, Rs.idx o.viewpoint 1, Rs.idx o.viewpoint 2)

theorem x3_e_above (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h : ℝ) :
    above e lam phi h = ((e.a / √(1 - e.es * sin phi ^ 2) + h) * cos phi * cos lam,
      (e.a / √(1 - e.es * sin phi ^ 2) + h) * cos phi * sin lam,
      (e.a / √(1 - e.es * sin phi ^ 2) * (1 - e.es) + h) * sin phi) := by
  simp only [above, Gen.engine.geodetic_to_cartesian, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a']
  num_goal
  split_ifs with h0
  · simp [h0]
  · rw [show e.es * sin phi * sin phi = e.es * sin phi ^ 2 by ring]

/-- The observer built is `h_0 + h` above the origin of the map, on its vertical. -/
theorem x3_perspective_eye (frame : Gen.engine.Frame ℝ) (h h0 : ℝ) (o : nsper.Perspective ℝ)
    (hb : nsper.Perspective.new frame h h0 = .ok o) :
    0 < h ∧ o.frame = frame ∧ eyeOf o = above frame.earth 0 frame.phi0 (h0 + h) := by
  unfold nsper.Perspective.new at hb
  num_at hb
  split at hb
  · cases hb
  rename_i hh
  simp only [Except.ok.injEq] at hb
  subst hb
  refine ⟨not_not.mp hh, rfl, ?_⟩
  have g := x3_e_above frame.earth 0 frame.phi0 h0
  unfold above at g
  rw [x3_e_above]
  unfold eyeOf nsper.Perspective.viewpoint nsper.Perspective.geocentric
  num_goal
  rw [g]
  have i0 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 0 = u := fun _ _ _ => rfl
  have i1 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 1 = v := fun _ _ _ => rfl
  have i2 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 2 = w := fun _ _ _ => rfl
  simp only [Id.run, cos_zero, sin_zero, mul_zero, mul_one, i0, i1, i2, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- How high `p` is above the plane tangent at the origin of the map, whose vertical is the one of the eye. -/
def level (o : nsper.Perspective ℝ) (p : V) : ℝ := (p.1 - Rs.idx o.origin 0) * o.cos_phi0 + (p.2.2 - Rs.idx o.origin 2) * o.sin_phi0

private theorem clampF_unit (x : ℝ) : Rs.clampF x (0 : ℝ) 1 = if x < 0 then 0 else if 1 < x then 1 else x := rfl

private theorem clamp_least {A B : ℝ} (hA : 0 ≤ A) (h0 : A = 0 → B = 0) (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    0 ≤ Rs.clampF (-B / A) (0 : ℝ) 1 ∧ Rs.clampF (-B / A) (0 : ℝ) 1 ≤ 1 ∧
      2 * B * Rs.clampF (-B / A) (0 : ℝ) 1 + A * Rs.clampF (-B / A) (0 : ℝ) 1 ^ 2 ≤ 2 * B * s + A * s ^ 2 := by
  rcases hA.eq_or_lt with z | pos
  · have b := h0 z.symm
    subst b
    rw [← z, clampF_unit]
    norm_num
  · obtain ⟨v, hv⟩ : ∃ v, v = -B / A := ⟨_, rfl⟩
    have hB : B = -(v * A) := by rw [hv]; field_simp
    rw [← hv, hB, clampF_unit]
    split_ifs with l r
    · refine ⟨le_rfl, zero_le_one, ?_⟩
      nlinarith [mul_nonneg hA (mul_nonneg s0 s0), mul_nonneg hA (mul_nonneg s0 (neg_nonneg.mpr l.le))]
    · refine ⟨zero_le_one, le_rfl, ?_⟩
      nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr r.le)),
        mul_nonneg hA (mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr s1))]
    · refine ⟨not_lt.mp l, not_lt.mp r, ?_⟩
      nlinarith [mul_nonneg hA (sq_nonneg (s - v))]

/-- A place is seen when the eye is above its horizontal plane, or when it is under the one of the eye and no point of the segment between the
two is inside the ellipsoid. -/
theorem x3_e_sees (o : nsper.Perspective ℝ) (ha : 0 < o.frame.earth.a) (h1 : o.frame.earth.es < 1)
    (hf : (1 - o.frame.earth.f) ^ 2 = 1 - o.frame.earth.es) (lam phi : ℝ) (p : V) :
    o.sees #[p.1, p.2.1, p.2.2] (nsper.vertical lam phi) = true ↔
      0 < rise lam phi (eyeOf o) p ∨
        level o p < o.h ∧ ¬ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Inside o.frame.earth (p + t • (eyeOf o - p)) := by
  have i0 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 0 = u := fun _ _ _ => rfl
  have i1 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 1 = v := fun _ _ _ => rfl
  have i2 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 2 = w := fun _ _ _ => rfl
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have z1 : (1.0 : ℝ) = 1 := by norm_num
  obtain ⟨x, y, z⟩ := p
  have hE : 0 < 1 - o.frame.earth.es := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = o.frame.earth.a * (1 - o.frame.earth.f) := ⟨_, rfl⟩
  have b2 : b ^ 2 = o.frame.earth.a ^ 2 * (1 - o.frame.earth.es) := by rw [hb, mul_pow, hf]
  have b0 : b ≠ 0 := fun h => by rw [h] at b2; nlinarith [mul_pos (pow_pos ha 2) hE]
  have bE : o.frame.earth.b = b := by rw [hb]; unfold Gen.ellipsoid.Ellipsoid.b; num_goal
  unfold nsper.Perspective.sees nsper.dot nsper.vertical nsper.Perspective.up
  simp only [bE, Gen.ellipsoid.Ellipsoid.a', i0, i1, i2, Id.run, pure, z0, z1]
  num_goal
  have rw1 : cos phi * cos lam * (Rs.idx o.viewpoint 0 - x) + cos phi * sin lam * (Rs.idx o.viewpoint 1 - y) +
      sin phi * (Rs.idx o.viewpoint 2 - z) = rise lam phi (eyeOf o) (x, y, z) := rfl
  rw [rw1]
  by_cases hr : 0 < rise lam phi (eyeOf o) (x, y, z)
  · simp [hr]
  simp only [hr, if_false, false_or, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  unfold eyeOf
  generalize Rs.idx o.viewpoint 0 = q1
  generalize Rs.idx o.viewpoint 1 = q2
  generalize Rs.idx o.viewpoint 2 = q3
  generalize o.frame.earth = E at *
  obtain ⟨a, fl, es, ec, en, er⟩ := E
  simp only at ha h1 hf hE hb b2 bE ⊢
  have a0 : a ≠ 0 := ha.ne'
  obtain ⟨A, hA⟩ : ∃ A, A = (x / a - q1 / a) * (x / a - q1 / a) + (y / a - q2 / a) * (y / a - q2 / a) +
    (z / b - q3 / b) * (z / b - q3 / b) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = q1 / a * (x / a - q1 / a) + q2 / a * (y / a - q2 / a) + q3 / b * (z / b - q3 / b) := ⟨_, rfl⟩
  have along (t : ℝ) : (q1 / a + t * (x / a - q1 / a)) * (q1 / a + t * (x / a - q1 / a)) +
      (q2 / a + t * (y / a - q2 / a)) * (q2 / a + t * (y / a - q2 / a)) +
      (q3 / b + t * (z / b - q3 / b)) * (q3 / b + t * (z / b - q3 / b)) =
      (q1 / a) ^ 2 + (q2 / a) ^ 2 + (q3 / b) ^ 2 + (2 * B * t + A * t ^ 2) := by rw [hA, hB]; ring
  have inside (t : ℝ) : Inside ⟨a, fl, es, ec, en, er⟩
      ((x, y, z) + (1 - t) • ((q1, q2, q3) - (x, y, z))) ↔
      (q1 / a) ^ 2 + (q2 / a) ^ 2 + (q3 / b) ^ 2 + (2 * B * t + A * t ^ 2) < 1 := by
    rw [← along t]
    unfold Inside
    simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have e : (x + (1 - t) * (q1 - x)) ^ 2 + (y + (1 - t) * (q2 - y)) ^ 2 + (z + (1 - t) * (q3 - z)) ^ 2 / (1 - es) =
        a ^ 2 * ((q1 / a + t * (x / a - q1 / a)) * (q1 / a + t * (x / a - q1 / a)) +
          (q2 / a + t * (y / a - q2 / a)) * (q2 / a + t * (y / a - q2 / a)) +
          (q3 / b + t * (z / b - q3 / b)) * (q3 / b + t * (z / b - q3 / b))) := by
      have : (z + (1 - t) * (q3 - z)) ^ 2 / (1 - es) = a ^ 2 * ((q3 / b + t * (z / b - q3 / b)) * (q3 / b + t * (z / b - q3 / b))) := by
        rw [div_eq_iff hE.ne', show a ^ 2 * ((q3 / b + t * (z / b - q3 / b)) * (q3 / b + t * (z / b - q3 / b))) * (1 - es) =
          (a ^ 2 * (1 - es)) * ((q3 / b + t * (z / b - q3 / b)) * (q3 / b + t * (z / b - q3 / b))) by ring, ← b2]
        field_simp
        ring
      rw [this]
      field_simp
      ring
    rw [e]
    exact mul_lt_iff_lt_one_right (pow_pos ha 2)
  rw [← hA, ← hB, along, ← not_lt]
  refine not_congr ?_
  have A0 : 0 ≤ A := by rw [hA]; nlinarith [mul_self_nonneg (x / a - q1 / a), mul_self_nonneg (y / a - q2 / a), mul_self_nonneg (z / b - q3 / b)]
  have AB : A = 0 → B = 0 := by
    intro h
    have u1 := mul_self_nonneg (x / a - q1 / a)
    have u2 := mul_self_nonneg (y / a - q2 / a)
    have u3 := mul_self_nonneg (z / b - q3 / b)
    have v1 : x / a - q1 / a = 0 := mul_self_eq_zero.mp (by linarith)
    have v2 : y / a - q2 / a = 0 := mul_self_eq_zero.mp (by linarith)
    have v3 : z / b - q3 / b = 0 := mul_self_eq_zero.mp (by linarith)
    rw [hB, v1, v2, v3]; ring
  constructor
  · intro h
    obtain ⟨m0, m1, -⟩ := clamp_least A0 AB 0 le_rfl zero_le_one
    exact ⟨1 - Rs.clampF (-B / A) (0 : ℝ) 1, by linarith, by linarith, (inside _).mpr h⟩
  · rintro ⟨t, t0, t1, hin⟩
    have g := (inside (1 - t)).mp (by rwa [sub_sub_cancel])
    have l := (clamp_least A0 AB (1 - t) (by linarith) (by linarith)).2.2
    linarith

theorem x3_e_drawn (o : nsper.Perspective ℝ) (c : Gen.engine.Coord ℝ) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward o.frame c.x c.y = .ok (lam, phi)) :
    (∃ c', o.forward c = .ok c') ↔ o.sees #[(above o.frame.earth lam phi c.z).1, (above o.frame.earth lam phi c.z).2.1,
      (above o.frame.earth lam phi c.z).2.2] (nsper.vertical lam phi) = true := by
  unfold nsper.Perspective.forward
  simp only [hp, bind, Except.bind]
  unfold above
  split
  · rename_i h
    exact ⟨fun ⟨_, x⟩ => (nomatch x), fun x => absurd x h⟩
  · rename_i h
    exact ⟨fun _ => not_not.mp h, fun _ => ⟨_, rfl⟩⟩

theorem x3_e_w {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (phi : ℝ) : 0 < 1 - es * sin phi ^ 2 := by
  nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]

/-- No point of the ellipsoid, inside or on its surface, is above the plane of the horizon. -/
theorem x3_e_support (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi : ℝ) (p : V)
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / (1 - e.es) ≤ e.a ^ 2) : cos phi * cos lam * p.1 + cos phi * sin lam * p.2.1 + sin phi * p.2.2 ≤
      e.a * √(1 - e.es * sin phi ^ 2) := by
  obtain ⟨x, y, z⟩ := p
  simp only at hp ⊢
  have hE : 0 < 1 - e.es := by linarith
  obtain ⟨w, hwd⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  have w2 : w ^ 2 = 1 - e.es * sin phi ^ 2 := by rw [hwd]; exact sq_sqrt (x3_e_w h0 h1 phi).le
  have w0 : 0 ≤ w := by rw [hwd]; exact sqrt_nonneg _
  rw [← hwd]
  have hl := sin_sq_add_cos_sq lam
  have hs := sin_sq_add_cos_sq phi
  obtain ⟨u, hu⟩ : ∃ u, u = x * cos lam + y * sin lam := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = z / (1 - e.es) := ⟨_, rfl⟩
  have hz : z = q * (1 - e.es) := by rw [hq]; field_simp
  have hu2 : u ^ 2 + (x * sin lam - y * cos lam) ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hu]; linear_combination (x ^ 2 + y ^ 2) * hl
  have hp' : x ^ 2 + y ^ 2 + q ^ 2 * (1 - e.es) ≤ e.a ^ 2 := by
    have : z ^ 2 / (1 - e.es) = q ^ 2 * (1 - e.es) := by rw [hz]; field_simp
    rwa [this] at hp
  rw [show cos phi * cos lam * x + cos phi * sin lam * y + sin phi * z = u * cos phi + q * (1 - e.es) * sin phi by
    rw [hu, hz]; ring]
  apply le_of_sq_le_sq _ (by positivity)
  have a1 : (u * cos phi + q * (1 - e.es) * sin phi) ^ 2 + (1 - e.es) * (u * sin phi - q * cos phi) ^ 2 =
      (u ^ 2 + q ^ 2 * (1 - e.es)) * w ^ 2 := by
    rw [w2]; linear_combination (u ^ 2 + q ^ 2 * (1 - e.es)) * hs
  have a2 : (u ^ 2 + q ^ 2 * (1 - e.es)) * w ^ 2 ≤ e.a ^ 2 * w ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg w)
    linarith [sq_nonneg (x * sin lam - y * cos lam)]
  rw [mul_pow]
  linarith [mul_nonneg hE.le (sq_nonneg (u * sin phi - q * cos phi))]

theorem x3_e_level (e : Gen.ellipsoid.Ellipsoid ℝ) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h : ℝ) :
    cos phi * cos lam * (above e lam phi h).1 + cos phi * sin lam * (above e lam phi h).2.1 +
      sin phi * (above e lam phi h).2.2 = h + e.a * √(1 - e.es * sin phi ^ 2) := by
  have hw := x3_e_w h0 h1 phi
  have hr := sqrt_pos.mpr hw
  have w2 : √(1 - e.es * sin phi ^ 2) ^ 2 = 1 - e.es * sin phi ^ 2 := sq_sqrt hw.le
  rw [x3_e_above]
  generalize √(1 - e.es * sin phi ^ 2) = w at *
  have : e.a * w = e.a / w * w ^ 2 := by field_simp
  rw [this, w2]
  linear_combination (e.a / w + h) * cos phi ^ 2 * sin_sq_add_cos_sq lam + (e.a / w + h) * sin_sq_add_cos_sq phi

/-- A point at the height 0 or above is not inside the ellipsoid. -/
theorem x3_e_outside (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h : ℝ) (hh : 0 ≤ h) :
    ¬ Inside e (above e lam phi h) := by
  intro hin
  unfold Inside at hin
  have hw := x3_e_w h0 h1 phi
  have hr := sqrt_pos.mpr hw
  have w2 : √(1 - e.es * sin phi ^ 2) ^ 2 = 1 - e.es * sin phi ^ 2 := sq_sqrt hw.le
  have hE : 0 < 1 - e.es := by linarith
  have hl := sin_sq_add_cos_sq lam
  have hs := sin_sq_add_cos_sq phi
  rw [x3_e_above] at hin
  simp only at hin
  generalize √(1 - e.es * sin phi ^ 2) = w at *
  obtain ⟨n, hn⟩ : ∃ n, n = e.a / w := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; positivity
  have na : n ^ 2 * (1 - e.es * sin phi ^ 2) = e.a ^ 2 := by rw [← w2, hn]; field_simp
  rw [← hn] at hin
  have k : ((n + h) * cos phi * cos lam) ^ 2 + ((n + h) * cos phi * sin lam) ^ 2 + ((n * (1 - e.es) + h) * sin phi) ^ 2 / (1 - e.es) =
      e.a ^ 2 + 2 * n * h + h ^ 2 * (cos phi ^ 2 + sin phi ^ 2 / (1 - e.es)) := by
    rw [← na]
    field_simp
    linear_combination (1 - e.es) * (n + h) ^ 2 * cos phi ^ 2 * hl + (1 - e.es) * (n ^ 2 + 2 * n * h) * hs
  rw [k] at hin
  have : 0 ≤ h ^ 2 * (cos phi ^ 2 + sin phi ^ 2 / (1 - e.es)) := by positivity
  nlinarith [mul_nonneg n0.le hh]

theorem x3_e_ground (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (l p : ℝ) :
    (above e l p 0).1 ^ 2 + (above e l p 0).2.1 ^ 2 + (above e l p 0).2.2 ^ 2 / (1 - e.es) ≤ e.a ^ 2 := by
  have hw := x3_e_w h0 h1 p
  have w2 : √(1 - e.es * sin p ^ 2) ^ 2 = 1 - e.es * sin p ^ 2 := sq_sqrt hw.le
  have hr := sqrt_pos.mpr hw
  have hE : 0 < 1 - e.es := by linarith
  rw [x3_e_above]
  simp only [add_zero]
  generalize √(1 - e.es * sin p ^ 2) = w at *
  obtain ⟨n, hn⟩ : ∃ n, n = e.a / w := ⟨_, rfl⟩
  have na : n ^ 2 * (1 - e.es * sin p ^ 2) = e.a ^ 2 := by rw [← w2, hn]; field_simp
  rw [← hn, ← na]
  have d : (n * (1 - e.es) * sin p) ^ 2 / (1 - e.es) = n ^ 2 * (1 - e.es) * sin p ^ 2 := by field_simp
  rw [d]
  apply le_of_eq
  linear_combination n ^ 2 * cos p ^ 2 * sin_sq_add_cos_sq l + n ^ 2 * sin_sq_add_cos_sq p

/-- The height above the ellipsoid is a convex function: a place above the horizontal plane of the eye has the eye below its own. -/
theorem x3_e_monotone (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h lam' phi' h' : ℝ)
    (hh : 0 ≤ h) (hh' : 0 ≤ h') : rise lam phi (above e lam' phi' h') (above e lam phi h) ≤
      -rise lam' phi' (above e lam phi h) (above e lam' phi' h') := by
  have s1 := x3_e_support e ha h0 h1 lam phi _ (x3_e_ground e ha h0 h1 lam' phi')
  have s2 := x3_e_support e ha h0 h1 lam' phi' _ (x3_e_ground e ha h0 h1 lam phi)
  have l1 := x3_e_level e h0 h1 lam phi h
  have l2 := x3_e_level e h0 h1 lam' phi' h'
  have l3 := x3_e_level e h0 h1 lam phi 0
  have l4 := x3_e_level e h0 h1 lam' phi' 0
  have up (l p v : ℝ) : above e l p v = ((above e l p 0).1 + v * (cos p * cos l), (above e l p 0).2.1 + v * (cos p * sin l),
      (above e l p 0).2.2 + v * sin p) := by
    rw [x3_e_above, x3_e_above]; simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  have cs : cos phi * cos lam * (cos phi' * cos lam') + cos phi * sin lam * (cos phi' * sin lam') + sin phi * sin phi' ≤ 1 := by
    nlinarith [sq_nonneg (cos phi * cos lam - cos phi' * cos lam'), sq_nonneg (cos phi * sin lam - cos phi' * sin lam'),
      sq_nonneg (sin phi - sin phi'), sin_sq_add_cos_sq phi, sin_sq_add_cos_sq phi', sin_sq_add_cos_sq lam, sin_sq_add_cos_sq lam',
      (by linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam : (cos phi * cos lam) ^ 2 + (cos phi * sin lam) ^ 2 = cos phi ^ 2),
      (by linear_combination cos phi' ^ 2 * sin_sq_add_cos_sq lam' : (cos phi' * cos lam') ^ 2 + (cos phi' * sin lam') ^ 2 = cos phi' ^ 2)]
  have e1 := mul_nonneg hh' (sub_nonneg.mpr cs)
  have e2 := mul_nonneg hh (sub_nonneg.mpr cs)
  rw [up lam phi h] at l1 ⊢
  rw [up lam' phi' h'] at l2 ⊢
  unfold rise
  simp only at l1 l2 ⊢
  generalize above e lam phi 0 = G at *
  generalize above e lam' phi' 0 = G' at *
  linarith

/-- What `new` keeps, for the height of a place above the tangent plane. -/
theorem x3_perspective_level (frame : Gen.engine.Frame ℝ) (h h0 : ℝ) (o : nsper.Perspective ℝ)
    (hb : nsper.Perspective.new frame h h0 = .ok o) (p : V) :
    o.h - level o p = -rise 0 frame.phi0 p (eyeOf o) := by
  have keep := hb
  unfold nsper.Perspective.new at hb
  num_at hb
  split at hb
  · cases hb
  simp only [Except.ok.injEq] at hb
  subst hb
  have i0 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 0 = u := fun _ _ _ => rfl
  have i1 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 1 = v := fun _ _ _ => rfl
  have i2 : ∀ u v w : ℝ, Rs.idx #[u, v, w] 2 = w := fun _ _ _ => rfl
  unfold level rise eyeOf nsper.Perspective.viewpoint nsper.Perspective.geocentric
  num_goal
  simp only [Id.run, cos_zero, sin_zero, mul_zero, zero_mul, mul_one, i0, i1, i2]
  linear_combination (-h) * sin_sq_add_cos_sq frame.phi0

/-- `nsper +ellipsoidal`, ellipsoid or sphere, `0 ≤ es < 1`, the eye and the place at the height 0 or above: a place is drawn exactly when it is
under the horizontal plane of the eye and the ellipsoid does not come between the two. A place in the air is drawn beyond its own horizon. -/
theorem x3_perspective_drawn_iff (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ)
    (hb : nsper.Perspective.new frame h h0' = .ok o) (ha : 0 < frame.earth.a) (h0 : 0 ≤ frame.earth.es) (h1 : frame.earth.es < 1)
    (hf : (1 - frame.earth.f) ^ 2 = 1 - frame.earth.es) (he : 0 ≤ h0' + h) (c : Gen.engine.Coord ℝ) (hz : 0 ≤ c.z) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward frame c.x c.y = .ok (lam, phi)) :
    (∃ c', o.forward c = .ok c') ↔
      level o (above frame.earth lam phi c.z) < h ∧ ¬ Hides frame.earth (eyeOf o) (above frame.earth lam phi c.z) := by
  obtain ⟨-, fr, eye⟩ := x3_perspective_eye frame h h0' o hb
  have oh : o.h = h := by
    unfold nsper.Perspective.new at hb
    num_at hb
    split at hb
    · cases hb
    simp only [Except.ok.injEq] at hb
    rw [← hb]
  have lev := x3_perspective_level frame h h0' o hb (above frame.earth lam phi c.z)
  have mono := x3_e_monotone frame.earth ha h0 h1 lam phi c.z 0 frame.phi0 (h0' + h) hz he
  rw [← eye] at mono
  rw [x3_e_drawn o c lam phi (by rw [fr]; exact hp), x3_e_sees o (by rw [fr]; exact ha) (by rw [fr]; exact h1) (by rw [fr]; exact hf), fr, oh]
  rw [oh] at lev
  have out := x3_e_outside frame.earth ha h0 h1 lam phi c.z hz
  have out' := x3_e_outside frame.earth ha h0 h1 0 frame.phi0 (h0' + h) he
  rw [← eye] at out'
  constructor
  · rintro (r | ⟨l, no⟩)
    · refine ⟨by linarith, ?_⟩
      rintro ⟨t, t0, -, hin⟩
      have top := x3_e_support _ ha h0 h1 lam phi _ hin.le
      have low := x3_e_level frame.earth h0 h1 lam phi c.z
      generalize above frame.earth lam phi c.z = p at *
      generalize eyeOf o = q at *
      unfold rise at r
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at top
      linarith [mul_pos t0 r]
    · exact ⟨l, fun ⟨t, t0, t1, hin⟩ => no ⟨t, t0.le, t1.le, hin⟩⟩
  · rintro ⟨l, no⟩
    refine Or.inr ⟨l, ?_⟩
    rintro ⟨t, t0, t1, hin⟩
    rcases t0.eq_or_lt with z | t0
    · rw [← z, zero_smul, add_zero] at hin
      exact out hin
    rcases t1.eq_or_lt with z | t1
    · rw [z, one_smul, add_sub_cancel] at hin
      exact out' hin
    exact no ⟨t, t0, t1, hin⟩

/-- A place at the height 0 or above that is drawn is seen: the ellipsoid does not come between it and the observer. -/
theorem x3_perspective_drawn_is_seen (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ)
    (hb : nsper.Perspective.new frame h h0' = .ok o) (ha : 0 < frame.earth.a) (h0 : 0 ≤ frame.earth.es) (h1 : frame.earth.es < 1)
    (hf : (1 - frame.earth.f) ^ 2 = 1 - frame.earth.es) (he : 0 ≤ h0' + h) (c c' : Gen.engine.Coord ℝ) (hz : 0 ≤ c.z) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward frame c.x c.y = .ok (lam, phi)) (ok : o.forward c = .ok c') :
    ¬ Hides frame.earth (eyeOf o) (above frame.earth lam phi c.z) :=
  ((x3_perspective_drawn_iff frame h h0' o hb ha h0 h1 hf he c hz lam phi hp).mp ⟨c', ok⟩).2

/-- The same on the ground: what the map leaves out there is what the ellipsoid hides, or what is not under the horizontal plane of the eye. -/
theorem x3_perspective_refused_on_ground (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ)
    (hb : nsper.Perspective.new frame h h0' = .ok o) (ha : 0 < frame.earth.a) (h0 : 0 ≤ frame.earth.es) (h1 : frame.earth.es < 1)
    (hf : (1 - frame.earth.f) ^ 2 = 1 - frame.earth.es) (he : 0 < h0' + h) (c : Gen.engine.Coord ℝ) (hz : c.z = 0) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward frame c.x c.y = .ok (lam, phi)) :
    (¬ ∃ c', o.forward c = .ok c') ↔ Hides frame.earth (eyeOf o) (above frame.earth lam phi 0) := by
  rw [x3_perspective_drawn_iff frame h h0' o hb ha h0 h1 hf he.le c (by rw [hz]) lam phi hp, hz, not_and, not_not]
  refine ⟨fun k => k ?_, fun k _ => k⟩
  obtain ⟨-, -, eye⟩ := x3_perspective_eye frame h h0' o hb
  have lev := x3_perspective_level frame h h0' o hb (above frame.earth lam phi 0)
  have g : (above frame.earth lam phi 0).1 ^ 2 + (above frame.earth lam phi 0).2.1 ^ 2 +
      (above frame.earth lam phi 0).2.2 ^ 2 / (1 - frame.earth.es) ≤ frame.earth.a ^ 2 := x3_e_ground frame.earth ha h0 h1 lam phi
  have top := x3_e_support _ ha h0 h1 0 frame.phi0 _ g
  have low := x3_e_level frame.earth h0 h1 0 frame.phi0 (h0' + h)
  rw [← eye] at low
  have oh : o.h = h := by
    unfold nsper.Perspective.new at hb
    num_at hb
    split at hb
    · cases hb
    simp only [Except.ok.injEq] at hb
    rw [← hb]
  rw [oh] at lev
  generalize above frame.earth lam phi 0 = p at *
  generalize eyeOf o = q at *
  unfold rise at lev
  linarith

end

end ProjModel.X3Eye
