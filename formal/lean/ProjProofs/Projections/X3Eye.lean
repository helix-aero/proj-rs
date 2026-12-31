import ProjProofs.LemmasB
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.nsper.s02

/-! # `nsper +ellipsoidal`: what the ellipsoid hides from the observer -/

namespace ProjModel.X3Eye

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

theorem x3_e_drawn (o : nsper.Perspective ℝ) (c : Gen.engine.Coord ℝ) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward o.frame c.x c.y = .ok (lam, phi)) :
    (∃ c', o.forward c = .ok c') ↔ 0 < rise lam phi (eyeOf o) (above o.frame.earth lam phi c.z) := by
  unfold nsper.Perspective.forward
  simp only [hp, bind, Except.bind]
  have d : nsper.dot (nsper.vertical lam phi) #[Rs.idx o.viewpoint 0 - (above o.frame.earth lam phi c.z).1,
      Rs.idx o.viewpoint 1 - (above o.frame.earth lam phi c.z).2.1,
      Rs.idx o.viewpoint 2 - (above o.frame.earth lam phi c.z).2.2] =
      rise lam phi (eyeOf o) (above o.frame.earth lam phi c.z) := rfl
  unfold above at d ⊢
  num_goal
  rw [d]
  split
  · rename_i h
    exact ⟨fun ⟨_, x⟩ => (nomatch x), fun x => absurd h (not_le.mpr x)⟩
  · rename_i h
    exact ⟨fun _ => not_le.mp h, fun _ => ⟨_, rfl⟩⟩

theorem x3_e_w {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (phi : ℝ) : 0 < 1 - es * sin phi ^ 2 := by
  nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]

/-- No point inside the ellipsoid is above the plane of the horizon. -/
theorem x3_e_support (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi : ℝ) (p : V)
    (hp : Inside e p) : cos phi * cos lam * p.1 + cos phi * sin lam * p.2.1 + sin phi * p.2.2 ≤
      e.a * √(1 - e.es * sin phi ^ 2) := by
  obtain ⟨x, y, z⟩ := p
  unfold Inside at hp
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
  have hp' : x ^ 2 + y ^ 2 + q ^ 2 * (1 - e.es) < e.a ^ 2 := by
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

/-- `nsper +ellipsoidal`, ellipsoid or sphere, `0 ≤ es < 1`, any place at the height 0 or above: a place that is drawn is
seen, the ellipsoid does not come between it and the observer. -/
theorem x3_perspective_drawn_is_seen (o : nsper.Perspective ℝ) (ha : 0 < o.frame.earth.a) (h0 : 0 ≤ o.frame.earth.es)
    (h1 : o.frame.earth.es < 1) (c c' : Gen.engine.Coord ℝ) (hz : 0 ≤ c.z) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward o.frame c.x c.y = .ok (lam, phi)) (ok : o.forward c = .ok c') :
    ¬ Hides o.frame.earth (eyeOf o) (above o.frame.earth lam phi c.z) := by
  have r := (x3_e_drawn o c lam phi hp).mp ⟨c', ok⟩
  rintro ⟨t, t0, -, hin⟩
  have top := x3_e_support _ ha h0 h1 lam phi _ hin
  have low := x3_e_level o.frame.earth h0 h1 lam phi c.z
  generalize above o.frame.earth lam phi c.z = p at *
  generalize eyeOf o = q at *
  unfold rise at r
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at top
  linarith [mul_pos t0 r]

/-- The same on the ground, height 0: refused exactly when the ellipsoid hides the place, or when the line of sight lies
in the plane of the horizon. -/
theorem x3_perspective_refused_on_ground (o : nsper.Perspective ℝ) (ha : 0 < o.frame.earth.a)
    (h0 : 0 ≤ o.frame.earth.es) (h1 : o.frame.earth.es < 1) (c : Gen.engine.Coord ℝ) (hz : c.z = 0) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward o.frame c.x c.y = .ok (lam, phi)) :
    (¬ ∃ c', o.forward c = .ok c') ↔ (Hides o.frame.earth (eyeOf o) (above o.frame.earth lam phi 0) ∨
      rise lam phi (eyeOf o) (above o.frame.earth lam phi 0) = 0) := by
  have seen := x3_e_drawn o c lam phi hp
  rw [hz] at seen
  constructor
  · intro no
    have le : rise lam phi (eyeOf o) (above o.frame.earth lam phi 0) ≤ 0 := not_lt.mp (fun x => no (seen.mpr x))
    rcases le.lt_or_eq with lt | eq
    · refine Or.inl ?_
      have hw := x3_e_w h0 h1 phi
      have hr := sqrt_pos.mpr hw
      have w2 : √(1 - o.frame.earth.es * sin phi ^ 2) ^ 2 = 1 - o.frame.earth.es * sin phi ^ 2 := sq_sqrt hw.le
      have hE : 0 < 1 - o.frame.earth.es := by linarith
      have hl := sin_sq_add_cos_sq lam
      have hs := sin_sq_add_cos_sq phi
      rw [x3_e_above] at lt ⊢
      unfold rise at lt
      simp only [add_zero] at lt ⊢
      generalize eyeOf o = q at *
      obtain ⟨q1, q2, q3⟩ := q
      simp only at lt
      generalize √(1 - o.frame.earth.es * sin phi ^ 2) = w at *
      obtain ⟨n, hn⟩ : ∃ n, n = o.frame.earth.a / w := ⟨_, rfl⟩
      have n0 : 0 < n := by rw [hn]; positivity
      have na : n ^ 2 * (1 - o.frame.earth.es * sin phi ^ 2) = o.frame.earth.a ^ 2 := by rw [← w2, hn]; field_simp
      rw [← hn] at lt ⊢
      generalize hd1 : q1 - n * cos phi * cos lam = d1 at lt
      generalize hd2 : q2 - n * cos phi * sin lam = d2 at lt
      generalize hd3 : q3 - n * (1 - o.frame.earth.es) * sin phi = d3 at lt
      generalize hR : cos phi * cos lam * d1 + cos phi * sin lam * d2 + sin phi * d3 = r at lt
      obtain ⟨N, hN⟩ : ∃ N, N = d1 ^ 2 + d2 ^ 2 + d3 ^ 2 / (1 - o.frame.earth.es) := ⟨_, rfl⟩
      have N0 : 0 ≤ N := by rw [hN]; positivity
      have k0 : 0 < -(n * r) := by nlinarith
      have D0 : 0 < N + 1 + -(n * r) := by linarith
      refine ⟨-(n * r) / (N + 1 + -(n * r)), by positivity, by rw [div_lt_one D0]; linarith, ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, t = -(n * r) / (N + 1 + -(n * r)) := ⟨_, rfl⟩
      have t0 : 0 < t := by rw [ht]; positivity
      have tN : t * N < -(n * r) := by
        rw [ht, div_mul_eq_mul_div, div_lt_iff₀ D0]
        nlinarith [mul_pos k0 k0]
      rw [← ht]
      unfold Inside
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hd1, hd2, hd3]
      have e : (n * cos phi * cos lam + t * d1) ^ 2 + (n * cos phi * sin lam + t * d2) ^ 2 +
          (n * (1 - o.frame.earth.es) * sin phi + t * d3) ^ 2 / (1 - o.frame.earth.es) =
          o.frame.earth.a ^ 2 + t * (2 * (n * r) + t * N) := by
        rw [← na, hN, ← hR]
        field_simp
        linear_combination (1 - o.frame.earth.es) * n ^ 2 * cos phi ^ 2 * hl + (1 - o.frame.earth.es) * n ^ 2 * hs
      rw [e]
      nlinarith [mul_pos t0 (by linarith : 0 < -(2 * (n * r) + t * N))]
    · exact Or.inr eq
  · rintro (hid | flat) ⟨c', ok⟩
    · have := x3_perspective_drawn_is_seen o ha h0 h1 c c' (by rw [hz]) lam phi hp ok
      rw [hz] at this
      exact this hid
    · exact absurd (seen.mp ⟨c', ok⟩) (by rw [flat]; exact lt_irrefl 0)

end

end ProjModel.X3Eye
