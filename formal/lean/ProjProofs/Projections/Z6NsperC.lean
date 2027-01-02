import ProjProofs.Projections.Z6NsperB

/-! # `nsper +ellipsoidal`: the line of sight near the surface of a height -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.X3Eye

open Real LemmasB X3Bowring

/-- How much a vector goes up, on the vertical of a place. -/
noncomputable def slope (lam phi : ℝ) (r : V) : ℝ := cos phi * cos lam * r.1 + cos phi * sin lam * r.2.1 + sin phi * r.2.2

/-- The square of the length of a vector. -/
def size (r : V) : ℝ := r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2

theorem z6_unit (lam phi : ℝ) : (cos phi * cos lam) ^ 2 + (cos phi * sin lam) ^ 2 + sin phi ^ 2 = 1 := by
  linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi

theorem z6_cauchy (a1 a2 a3 b1 b2 b3 : ℝ) :
    (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]

theorem z6_slope_le (lam phi : ℝ) (r : V) {d : ℝ} (d0 : 0 ≤ d) (hd : size r ≤ d ^ 2) : slope lam phi r ≤ d := by
  refine le_of_sq_le_sq ?_ d0
  have := z6_cauchy (cos phi * cos lam) (cos phi * sin lam) (sin phi) r.1 r.2.1 r.2.2
  rw [z6_unit, one_mul] at this
  exact this.trans hd

theorem z6_turn_le (lam phi lam' phi' : ℝ) : turn lam phi lam' phi' ≤ 1 := by
  unfold turn
  nlinarith [z6_unit lam phi, z6_unit lam' phi', sq_nonneg (cos phi * cos lam - cos phi' * cos lam'),
      sq_nonneg (cos phi * sin lam - cos phi' * sin lam'),
    sq_nonneg (sin phi - sin phi')]

theorem z6_up (e : Gen.ellipsoid.Ellipsoid ℝ) (l p v : ℝ) : above e l p v = ((above e l p 0).1 + v * (cos p * cos l),
    (above e l p 0).2.1 + v * (cos p * sin l), (above e l p 0).2.2 + v * sin p) := by
  rw [x3_e_above, x3_e_above]; simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- From a place to another the height does not grow by more than the distance. -/
theorem z6_climb (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h lam' phi' h' : ℝ) (hh : 0 ≤ h) {d : ℝ}
    (d0 : 0 ≤ d) (hd : size (above e lam' phi' h' - above e lam phi h) ≤ d ^ 2) : h' ≤ h + d := by
  have s1 := x3_e_support e ha h0 h1 lam' phi' _ (x3_e_ground e ha h0 h1 lam phi)
  have l1 := x3_e_level e h0 h1 lam' phi' h'
  have t := mul_le_mul_of_nonneg_left (z6_turn_le lam' phi' lam phi) hh
  have c := z6_slope_le lam' phi' _ d0 hd
  rw [z6_up e lam phi h] at c
  unfold turn at t
  unfold slope at c
  simp only [Prod.fst_sub, Prod.snd_sub] at c
  linarith

/-- A point of the closed surface of half-axes `a + z`, `b + z` is at the height `z` or under. -/
theorem z6_contained (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi H z B : ℝ) (hz : 0 ≤ z)
    (hB : B = e.a * √(1 - e.es) + z)
    (hin : ((above e lam phi H).1 ^ 2 + (above e lam phi H).2.1 ^ 2) / (e.a + z) ^ 2 + (above e lam phi H).2.2 ^ 2 / B ^ 2 ≤ 1) : H ≤ z := by
  have l1 := x3_e_level e h0 h1 lam phi H
  have b0 : 0 < √(1 - e.es) := sqrt_pos.mpr (by linarith)
  have b2 : √(1 - e.es) ^ 2 = 1 - e.es := sq_sqrt (by linarith)
  have w2 := sq_sqrt (x3_e_w h0 h1 phi).le
  have w0 := sqrt_nonneg (1 - e.es * sin phi ^ 2)
  generalize √(1 - e.es * sin phi ^ 2) = w at *
  generalize √(1 - e.es) = b at *
  generalize above e lam phi H = v at *
  obtain ⟨x, y, t⟩ := v
  simp only at l1 hin
  have hA : 0 < e.a + z := by linarith
  have hB0 : 0 < B := by rw [hB]; positivity
  have sc := sin_sq_add_cos_sq phi
  have sl := sin_sq_add_cos_sq lam
  obtain ⟨u, hu⟩ : ∃ u, u = x * cos lam + y * sin lam := ⟨_, rfl⟩
  have u2 : u ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have : u ^ 2 + (x * sin lam - y * cos lam) ^ 2 = x ^ 2 + y ^ 2 := by rw [hu]; linear_combination (x ^ 2 + y ^ 2) * sl
    linarith [sq_nonneg (x * sin lam - y * cos lam)]
  have q1 : (u / (e.a + z)) ^ 2 + (t / B) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow]
    have := div_le_div_of_nonneg_right u2 (sq_nonneg (e.a + z))
    linarith
  have e1 : cos phi * cos lam * x + cos phi * sin lam * y + sin phi * t = u / (e.a + z) * ((e.a + z) * cos phi) + t / B * (B * sin phi) := by
    rw [hu]; field_simp
  have c1 : (u / (e.a + z) * ((e.a + z) * cos phi) + t / B * (B * sin phi)) ^ 2 ≤ ((e.a + z) * cos phi) ^ 2 + (B * sin phi) ^ 2 := by
    have k := sq_nonneg (u / (e.a + z) * (B * sin phi) - t / B * ((e.a + z) * cos phi))
    have k2 := mul_le_mul_of_nonneg_right q1 (by positivity : 0 ≤ ((e.a + z) * cos phi) ^ 2 + (B * sin phi) ^ 2)
    linarith [show (u / (e.a + z) * ((e.a + z) * cos phi) + t / B * (B * sin phi)) ^ 2 +
      (u / (e.a + z) * (B * sin phi) - t / B * ((e.a + z) * cos phi)) ^ 2 =
      ((u / (e.a + z)) ^ 2 + (t / B) ^ 2) * (((e.a + z) * cos phi) ^ 2 + (B * sin phi) ^ 2) by ring]
  have j : cos phi ^ 2 + b * sin phi ^ 2 ≤ w := by
    refine le_of_sq_le_sq ?_ w0
    have : w ^ 2 - (cos phi ^ 2 + b * sin phi ^ 2) ^ 2 = (cos phi * sin phi) ^ 2 * (1 - b) ^ 2 := by
      rw [w2]; linear_combination (-(cos phi ^ 2 + b ^ 2 * sin phi ^ 2) - 1 + sin phi ^ 2 - b ^ 2 * sin phi ^ 2 + (cos phi ^ 2 +
          b ^ 2 * sin phi ^ 2) - (sin phi ^ 2 + cos phi ^ 2)) * sc -
        sin phi ^ 2 * b2
    linarith [show 0 ≤ (cos phi * sin phi) ^ 2 * (1 - b) ^ 2 by positivity]
  have r : ((e.a + z) * cos phi) ^ 2 + (B * sin phi) ^ 2 ≤ (e.a * w + z) ^ 2 := by
    have : (e.a * w + z) ^ 2 - (((e.a + z) * cos phi) ^ 2 + (B * sin phi) ^ 2) = 2 * e.a * z * (w - (cos phi ^ 2 + b * sin phi ^ 2)) := by
      rw [hB]; linear_combination e.a ^ 2 * w2 - e.a ^ 2 * sin phi ^ 2 * b2 - (e.a ^ 2 + z ^ 2) * sc
    linarith [show 0 ≤ 2 * e.a * z * (w - (cos phi ^ 2 + b * sin phi ^ 2)) from mul_nonneg (by positivity) (by linarith)]
  rw [l1] at e1
  rw [← e1] at c1
  have := le_of_sq_le_sq (c1.trans r) (by positivity)
  linarith

/-- The verticals of two places turn from one to the other towards it. -/
theorem z6_turn_pair (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h lam' phi' h' x : ℝ) (r : V)
    (line : above e lam' phi' h' - above e lam phi h = x • r) :
    x * (slope lam phi r - slope lam' phi' r) ≤ -((2 * (e.a * (1 - e.es)) + h + h') * (1 - turn lam phi lam' phi')) := by
  have t1 := z6_same_height_turn e ha h0 h1 lam phi lam' phi' h
  have t2 := z6_same_height_turn e ha h0 h1 lam' phi' lam phi h'
  have cm : turn lam' phi' lam phi = turn lam phi lam' phi' := by unfold turn; ring
  rw [cm] at t2
  have u0 := z6_unit lam phi
  have u1 := z6_unit lam' phi'
  rw [z6_up e lam' phi' h, z6_up e lam phi h] at t1
  rw [z6_up e lam phi h', z6_up e lam' phi' h'] at t2
  rw [z6_up e lam' phi' h', z6_up e lam phi h] at line
  obtain ⟨r1, r2, r3⟩ := r
  simp only [Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at line
  obtain ⟨l1, l2, l3⟩ := line
  unfold rise at t1 t2
  unfold slope turn at *
  simp only at *
  have k : x * (cos phi * cos lam * r1 + cos phi * sin lam * r2 + sin phi * r3 - (cos phi' * cos lam' * r1 + cos phi' * sin lam' * r2 +
      sin phi' * r3)) =
      (cos phi * cos lam - cos phi' * cos lam') * (x * r1) + (cos phi * sin lam - cos phi' * sin lam') * (x * r2) +
          (sin phi - sin phi') * (x * r3) := by ring
  rw [k, ← l1, ← l2, ← l3]
  generalize above e lam phi 0 = G at *
  generalize above e lam' phi' 0 = G' at *
  nlinarith

theorem z6_slope_turn (lam phi lam' phi' : ℝ) (r : V) {len nu : ℝ} (l0 : 0 ≤ len) (hl : size r = len ^ 2) (n0 : 0 ≤ nu)
    (hn : nu ^ 2 = 2 * (1 - turn lam phi lam' phi')) : |slope lam phi r - slope lam' phi' r| ≤ nu * len := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have c := z6_cauchy (cos phi * cos lam - cos phi' * cos lam') (cos phi * sin lam - cos phi' * sin lam') (sin phi - sin phi') r.1 r.2.1 r.2.2
  have u0 := z6_unit lam phi
  have u1 := z6_unit lam' phi'
  have k : (cos phi * cos lam - cos phi' * cos lam') ^ 2 + (cos phi * sin lam - cos phi' * sin lam') ^ 2 + (sin phi - sin phi') ^ 2 = nu ^ 2 := by
    rw [hn]; unfold turn; linear_combination u0 + u1
  rw [k] at c
  rw [mul_pow, ← hl]
  unfold slope size
  refine le_of_eq_of_le ?_ c
  ring

/-- Two places of one line that goes down, the first one seen from above at a sine of `k` or more: the other sees up the line at `k / 2` or more, even
when it is a little further, and the two are `2 / k` times the difference of their heights apart at most. -/
theorem z6_two_places (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (lam phi z lam' psi H x k len B : ℝ) (r : V) (hz : 0 ≤ z) (hH : 0 ≤ H)
    (k0 : 0 < k)
    (k2 : 2 * e.es ≤ k) (l0 : 0 < len) (hl : size r = len ^ 2) (B0 : 0 ≤ B) (hB : B ≤ e.a + z) (line : above e lam' psi H - above e lam phi z = x • r)
    (seen : k * len ≤ -slope lam phi r) (near : x * len ≤ 7 / 10 * e.es * B) :
    k / 2 * len ≤ -slope lam' psi r ∧ k / 2 * (|x| * len) ≤ |H - z| := by
  have a0 := hs.a
  have E0 := hs.es0
  have E1 := hs.es1
  have f1 : e.es < 1 := by linarith
  have deep : ∀ t, 0 ≤ t → -(e.a * (1 - e.es)) ≤ t := fun t t0 => by nlinarith
  have pair := z6_turn_pair e a0 E0 f1 lam phi z lam' psi H x r line
  have T := z6_turn_le lam phi lam' psi
  have m0 : 0 < 2 * (e.a * (1 - e.es)) + z + H := by nlinarith
  have back : above e lam phi z - above e lam' psi H = (-x) • r := by rw [neg_smul, ← line, neg_sub]
  have rs : ∀ l p (u v : V), rise l p u v = slope l p (u - v) := fun l p u v => rfl
  have sm : ∀ l p (t : ℝ), slope l p (t • r) = t * slope l p r := fun l p t => by
    unfold slope; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have o1 := z6_other_height e a0 E0 f1 lam phi z lam' psi H (deep _ hz)
  have o2 := z6_other_height e a0 E0 f1 lam' psi H lam phi z (deep _ hH)
  rw [rs, line, sm] at o1
  rw [rs, back, sm, abs_sub_comm] at o2
  have kl : 0 < k * len := by positivity
  rcases lt_or_ge x 0 with neg | pos
  · have : 0 ≤ slope lam phi r - slope lam' psi r := by
      by_contra q; push_neg at q
      have a := mul_pos_of_neg_of_neg neg q
      have b := mul_nonneg m0.le (sub_nonneg.mpr T)
      linarith
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_neg neg]
    have := mul_le_mul_of_nonneg_left seen (neg_pos.mpr neg).le
    nlinarith
  · obtain ⟨nu, hnu⟩ : ∃ nu, nu = √(2 * (1 - turn lam phi lam' psi)) := ⟨_, rfl⟩
    have n0 : 0 ≤ nu := hnu ▸ sqrt_nonneg _
    have n2 : nu ^ 2 = 2 * (1 - turn lam phi lam' psi) := by rw [hnu, sq_sqrt (by linarith)]
    have st := z6_slope_turn lam phi lam' psi r l0.le hl n0 n2
    have d0 : 0 ≤ x * len := by positivity
    have low : z ≤ H + x * len := z6_climb e a0 E0 f1 lam' psi H lam phi z hH d0 (by
      rw [back, mul_pow, ← hl]; unfold size; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; apply le_of_eq; ring)
    have m1 : 196 / 100 * B ≤ 2 * (e.a * (1 - e.es)) + z + H := by
      have : 7 / 10 * e.es * B ≤ 7 / 1000 * B := by nlinarith
      nlinarith
    generalize 2 * (e.a * (1 - e.es)) + z + H = m at *
    have n3 : nu ≤ k / 2 := by
      by_contra q; push_neg at q
      have np : 0 < nu := by linarith
      have h1 : m * nu ^ 2 / 2 ≤ x * len * nu := by
        rw [n2]
        have := mul_le_mul_of_nonneg_left (abs_le.mp st).1 pos
        nlinarith
      have h2 : m * nu ≤ 2 * (x * len) := by
        by_contra q'; push_neg at q'
        nlinarith [mul_lt_mul_of_pos_right q' np]
      have h3 : 196 / 100 * B * nu ≤ 7 / 5 * e.es * B := by
        have := mul_le_mul_of_nonneg_right m1 n0
        linarith
      rcases B0.eq_or_lt with hb | hb
      · rw [← hb] at near
        have : m * nu ≤ 0 := by linarith
        linarith [mul_pos m0 np]
      · have : 196 / 100 * nu ≤ 7 / 5 * e.es := by
          by_contra q'; push_neg at q'
          linarith [mul_lt_mul_of_pos_right q' hb]
        linarith
    have st2 := (abs_le.mp st).1
    have n4 := mul_le_mul_of_nonneg_right n3 l0.le
    have up : k / 2 * len ≤ -slope lam' psi r := by linarith
    refine ⟨up, ?_⟩
    rw [abs_of_nonneg pos]
    have := mul_le_mul_of_nonneg_left up pos
    linarith

/-- A place of height `z` and the surface of half-axes `a + z`, `b + z`, the unit being `a`: how far it is out of it (`first`), and how far the normal
of that surface is from the vertical (`second`). -/
theorem z6_near_form {E s c w b x y : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 1 / 100) (sc : s ^ 2 +
    c ^ 2 = 1) (w0 : 0 < w) (w2 : w ^ 2 = 1 - E * s ^ 2) (b0 : 0 < b)
    (b2 : b ^ 2 = 1 - E) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (yx : y ≤ x) (xy : x - y ≤ 51 / 100 * E) :
    let u := x * (1 / w - 1)
    let v := y * (1 - b / w)
    0 ≤ u ∧ u ≤ 51 / 100 * E ∧ 0 ≤ v ∧ v ≤ 52 / 100 * E ∧ (1 + u) ^ 2 * c ^ 2 + (1 - v) ^ 2 * s ^ 2 - 1 ≤ E ^ 2 := by
  intro u v
  have s0 := sq_nonneg s
  have c0 := sq_nonneg c
  have w1 : w ≤ 1 := le_of_sq_le_sq (by rw [w2]; nlinarith) zero_le_one
  have w3 : 1 - 51 / 100 * E ≤ w := le_of_sq_le_sq (by rw [w2]; nlinarith) w0.le
  have bw : b ≤ w := le_of_sq_le_sq (by rw [w2, b2]; nlinarith) w0.le
  have b3 : 1 - 51 / 100 * E ≤ b := le_of_sq_le_sq (by rw [b2]; nlinarith) b0.le
  obtain ⟨p, hp⟩ : ∃ p, p = 1 / w - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - b / w := ⟨_, rfl⟩
  have pw : p * w = 1 - w := by rw [hp]; field_simp
  have qw : q * w = w - b := by rw [hq]; field_simp
  have p0 : 0 ≤ p := by by_contra n; push_neg at n; linarith [mul_neg_of_neg_of_pos n w0]
  have q0 : 0 ≤ q := by by_contra n; push_neg at n; linarith [mul_neg_of_neg_of_pos n w0]
  have p1 : p ≤ E * s ^ 2 * (1 / 2 + 2 / 5 * E) := by
    have k1 : p * (w * (1 + w)) = E * s ^ 2 := by linear_combination (1 + w) * pw - w2
    have k2 : 2 - 153 / 100 * E ≤ w * (1 + w) := by nlinarith
    have k3 : 1 ≤ (1 / 2 + 2 / 5 * E) * (2 - 153 / 100 * E) := by nlinarith
    have k4 := mul_le_mul_of_nonneg_left k2 p0
    have k5 : p * 1 ≤ p * ((1 / 2 + 2 / 5 * E) * (2 - 153 / 100 * E)) := mul_le_mul_of_nonneg_left k3 p0
    have k6 : (1 / 2 + 2 / 5 * E) * (p * (2 - 153 / 100 * E)) ≤ (1 / 2 + 2 / 5 * E) * (E * s ^ 2) := by
      rw [← k1]; exact mul_le_mul_of_nonneg_left k4 (by positivity)
    linarith
  have q3 : q * (w * (w + b)) = E * c ^ 2 := by linear_combination (w + b) * qw + w2 - b2 - E * sc
  have q1 : E * c ^ 2 / 2 ≤ q := by
    have : q * (w * (w + b)) ≤ q * 2 := mul_le_mul_of_nonneg_left (by nlinarith) q0
    linarith
  have q2 : q ≤ 52 / 100 * (E * c ^ 2) := by
    have : q * (193 / 100) ≤ q * (w * (w + b)) := mul_le_mul_of_nonneg_left (by nlinarith) q0
    nlinarith
  have hu : u = x * p := by rw [hp]
  have hv : v = y * q := by rw [hq]
  have s1 : s ^ 2 ≤ 1 := by linarith
  have c1 : c ^ 2 ≤ 1 := by linarith
  have Es : E * s ^ 2 ≤ E := mul_le_of_le_one_right E0 s1
  have Ec : E * c ^ 2 ≤ E := mul_le_of_le_one_right E0 c1
  have Es0 : 0 ≤ E * s ^ 2 := by positivity
  have Ec0 : 0 ≤ E * c ^ 2 := by positivity
  have p4 : p ≤ 51 / 100 * (E * s ^ 2) := by nlinarith
  have u1 : u ≤ p := by rw [hu]; exact mul_le_of_le_one_left p0 x1
  have v1 : v ≤ q := by rw [hv]; exact mul_le_of_le_one_left q0 (yx.trans x1)
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have v0 : 0 ≤ v := by rw [hv]; positivity
  refine ⟨u0, by linarith, v0, by linarith, ?_⟩
  have m : (s * c) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (s ^ 2 - c ^ 2)]
  have e1 : u * c ^ 2 ≤ x * (E * (s * c) ^ 2 / 2) + 2 / 5 * E ^ 2 * (1 / 4) := by
    have k1 : u * c ^ 2 ≤ x * (E * s ^ 2 * (1 / 2 + 2 / 5 * E)) * c ^ 2 := by
      rw [hu]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p1 x0) c0
    have k2 : x * (2 / 5 * E ^ 2 * (s * c) ^ 2) ≤ 1 * (2 / 5 * E ^ 2 * (1 / 4)) :=
      mul_le_mul x1 (mul_le_mul_of_nonneg_left m (by positivity)) (by positivity) zero_le_one
    linarith
  have e2 : y * (E * (s * c) ^ 2 / 2) ≤ v * s ^ 2 := by
    have : y * (E * c ^ 2 / 2) * s ^ 2 ≤ v * s ^ 2 := by rw [hv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q1 y0) s0
    linarith
  have e3 : (x - y) * (E * (s * c) ^ 2) ≤ 51 / 100 * E * (E * (1 / 4)) :=
    mul_le_mul xy (mul_le_mul_of_nonneg_left m E0) (by positivity) (by positivity)
  have e4 : u ^ 2 * c ^ 2 ≤ (51 / 100) ^ 2 * E ^ 2 * (1 / 4) := by
    have k1 : u ^ 2 ≤ (51 / 100 * (E * s ^ 2)) ^ 2 := pow_le_pow_left₀ u0 (u1.trans p4) 2
    have k2 := mul_le_mul_of_nonneg_right k1 c0
    have k3 : s ^ 2 * (s * c) ^ 2 ≤ 1 * (1 / 4) := mul_le_mul s1 m (sq_nonneg _) zero_le_one
    have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ (51 / 100) ^ 2 * E ^ 2)
    linarith
  have e5 : v ^ 2 * s ^ 2 ≤ (52 / 100) ^ 2 * E ^ 2 * (1 / 4) := by
    have k1 : v ^ 2 ≤ (52 / 100 * (E * c ^ 2)) ^ 2 := pow_le_pow_left₀ v0 (v1.trans q2) 2
    have k2 := mul_le_mul_of_nonneg_right k1 s0
    have k3 : c ^ 2 * (s * c) ^ 2 ≤ 1 * (1 / 4) := mul_le_mul c1 m (sq_nonneg _) zero_le_one
    have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ (52 / 100) ^ 2 * E ^ 2)
    linarith
  have := sq_nonneg E
  linarith [show (1 + u) ^ 2 * c ^ 2 + (1 - v) ^ 2 * s ^ 2 - 1 = 2 * (u * c ^ 2) + u ^ 2 * c ^ 2 - 2 * (v * s ^ 2) +
      v ^ 2 * s ^ 2 by linear_combination sc]

/-- The product scaled by the half-axes `A`, `A`, `B`. -/
noncomputable def sc (A B : ℝ) (u v : V) : ℝ := (u.1 * v.1 + u.2.1 * v.2.1) / A ^ 2 + u.2.2 * v.2.2 / B ^ 2

/-- The same for the place itself and a line that goes down from it. -/
theorem z6_near_surface (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (lam phi z len k B : ℝ) (r : V) (hz : 0 ≤ z) (l0 : 0 < len)
    (hl : size r = len ^ 2) (hB : B = e.a * √(1 - e.es) + z) (seen : k * len ≤ -slope lam phi r) :
    sc (e.a + z) B (above e lam phi z) (above e lam phi z) - 1 ≤ e.es ^ 2 ∧
      sc (e.a + z) B (above e lam phi z) r * B ≤ -((k - 53 / 100 * e.es) * len) ∧ sc (e.a + z) B r r * B ^ 2 ≤ len ^ 2 := by
  have a0 := hs.a
  have E0 := hs.es0
  have E1 := hs.es1
  have b0 : 0 < √(1 - e.es) := sqrt_pos.mpr (by linarith)
  have b2 : √(1 - e.es) ^ 2 = 1 - e.es := sq_sqrt (by linarith)
  have w2 := sq_sqrt (x3_e_w E0 (by linarith : e.es < 1) phi).le
  have w0 := sqrt_pos.mpr (x3_e_w E0 (by linarith : e.es < 1) phi)
  rw [x3_e_above]
  obtain ⟨r1, r2, r3⟩ := r
  have hr := z6_cauchy (cos lam) (sin lam) 0 r1 r2 0
  have sl := sin_sq_add_cos_sq lam
  have sp := sin_sq_add_cos_sq phi
  unfold slope at seen
  unfold size at hl
  unfold sc
  simp only at *
  generalize √(1 - e.es * sin phi ^ 2) = w at *
  generalize √(1 - e.es) = b at *
  generalize sin phi = s at *
  generalize cos phi = c at *
  generalize sin lam = sl' at *
  generalize cos lam = cl at *
  have hA : 0 < e.a + z := by linarith
  have hB0 : 0 < B := by rw [hB]; positivity
  have b1 : b ≤ 1 := le_of_sq_le_sq (by rw [b2]; linarith) zero_le_one
  have b3 : 1 - 51 / 100 * e.es ≤ b := le_of_sq_le_sq (by rw [b2]; nlinarith) b0.le
  have BA : B ≤ e.a + z := by rw [hB]; nlinarith
  have az : e.a / (e.a + z) ≤ 1 := by rw [div_le_one hA]; linarith
  have xy : e.a / (e.a + z) - e.a * b / B = e.a * (1 - b) / (e.a + z) * (z / B) := by rw [hB]; field_simp; ring
  have zB : z / B ≤ 1 := by rw [div_le_one hB0, hB]; nlinarith
  have zB0 : 0 ≤ z / B := by positivity
  have ab : e.a * (1 - b) / (e.a + z) ≤ 51 / 100 * e.es := by
    rw [show e.a * (1 - b) / (e.a + z) = e.a / (e.a + z) * (1 - b) by ring]
    nlinarith [div_nonneg a0.le hA.le]
  have ab0 : 0 ≤ e.a * (1 - b) / (e.a + z) := div_nonneg (mul_nonneg a0.le (by linarith)) hA.le
  obtain ⟨u0, u1, v0, v1, q⟩ := z6_near_form (x := e.a / (e.a + z)) (y := e.a * b / B) E0 E1 sp w0 w2 b0 b2 (by positivity) az (by positivity)
    (by linarith [mul_nonneg ab0 zB0]) (by rw [xy]; nlinarith)
  have hu : (e.a / w + z) / (e.a + z) = 1 + e.a / (e.a + z) * (1 / w - 1) := by field_simp; ring
  have hv : (e.a / w * (1 - e.es) + z) / B = 1 - e.a * b / B * (1 - b / w) := by
    rw [← b2, hB]; field_simp; ring
  generalize e.a / (e.a + z) * (1 / w - 1) = u at *
  generalize e.a * b / B * (1 - b / w) = v at *
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ q
    rw [← hu, ← hv]
    generalize e.a / w = N
    field_simp
    linear_combination ((N + z) ^ 2 * c ^ 2 * B ^ 2) * sl
  · obtain ⟨X, hX⟩ : ∃ X, X = cl * r1 + sl' * r2 := ⟨_, rfl⟩
    have X2 : X ^ 2 ≤ r1 ^ 2 + r2 ^ 2 := by rw [hX]; nlinarith
    have form : (((e.a / w + z) * c * cl * r1 + (e.a / w + z) * c * sl' * r2) / (e.a + z) ^ 2 + (e.a / w * (1 - e.es) + z) * s * r3 / B ^ 2) * B =
        (1 + u) * (B / (e.a + z)) * (c * X) + (1 - v) * (s * r3) := by
      rw [← hu, ← hv, hX]; field_simp
    have slope' : c * cl * r1 + c * sl' * r2 + s * r3 = c * X + s * r3 := by rw [hX]; ring
    rw [form]
    rw [slope'] at seen
    have ratio : B / (e.a + z) = 1 - e.a * (1 - b) / (e.a + z) := by rw [hB]; field_simp; ring
    obtain ⟨t, ht⟩ : ∃ t, t = (1 + u) * (B / (e.a + z)) - 1 := ⟨_, rfl⟩
    have r0 : B / (e.a + z) ≤ 1 := by rw [ratio]; linarith
    have t1 : |t| ≤ 53 / 100 * e.es := by
      rw [abs_le, ht]
      constructor
      · rw [ratio]; nlinarith
      · nlinarith
    have yl : |c * X| + |s * r3| ≤ len := by
      refine le_of_sq_le_sq ?_ l0.le
      rw [← hl, abs_mul, abs_mul]
      have k := z6_cauchy |c| |s| 0 |X| |r3| 0
      simp only [sq_abs] at k
      nlinarith
    have g1 : t * (c * X) ≤ 53 / 100 * e.es * |c * X| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right t1 (abs_nonneg _))
    have g2 : -v * (s * r3) ≤ 53 / 100 * e.es * |s * r3| := (le_abs_self _).trans (by
      rw [abs_mul, abs_neg, abs_of_nonneg v0]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have g3 := mul_le_mul_of_nonneg_left yl (by positivity : 0 ≤ 53 / 100 * e.es)
    have : (1 + u) * (B / (e.a + z)) = 1 + t := by rw [ht]; ring
    rw [this]
    linarith
  · rw [← hl]
    have k : (r1 * r1 + r2 * r2) / (e.a + z) ^ 2 * B ^ 2 ≤ r1 * r1 + r2 * r2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le BA 2) (by nlinarith [mul_self_nonneg r1, mul_self_nonneg r2])
    have k' : r3 * r3 / B ^ 2 * B ^ 2 = r3 * r3 := by field_simp
    rw [add_mul, k']
    linarith

/-- A line that starts out of a surface and gets to it or in it at `t₁`: the discriminant is not negative, and the near root is the place where it
gets in. -/
theorem z6_near_root {m b c t₁ : ℝ} (m0 : 0 < m) (c0 : 0 < c) (t0 : 0 < t₁) (h : m * t₁ ^ 2 + 2 * b * t₁ + c ≤ 0) :
    0 ≤ b * b - m * c ∧ 0 < (-b - √(b * b - m * c)) / m ∧ (-b - √(b * b - m * c)) / m ≤ t₁ ∧
      ∀ t, t ≤ (-b - √(b * b - m * c)) / m → 0 ≤ m * t ^ 2 + 2 * b * t + c := by
  have sq' : ∀ t, m * (m * t ^ 2 + 2 * b * t + c) = (m * t + b) ^ 2 - (b * b - m * c) := fun t => by ring
  have b0 : b < 0 := by by_contra q; push_neg at q; nlinarith [mul_pos m0 (pow_pos t0 2), mul_nonneg q t0.le]
  have r0 : 0 ≤ b * b - m * c := by nlinarith [sq' t₁, mul_nonneg m0.le (neg_nonneg.mpr h), sq_nonneg (m * t₁ + b)]
  have r2 := sq_sqrt r0
  have s0 := sqrt_nonneg (b * b - m * c)
  have s1 : √(b * b - m * c) < -b := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [r2]; nlinarith [mul_pos m0 c0]
  have s2 : -(m * t₁ + b) ≤ √(b * b - m * c) := by
    apply le_sqrt_of_sq_le
    nlinarith [sq' t₁, mul_nonneg m0.le (neg_nonneg.mpr h)]
  refine ⟨r0, div_pos (by linarith) m0, by rw [div_le_iff₀ m0]; linarith, fun t ht => ?_⟩
  rw [le_div_iff₀ m0] at ht
  have : 0 ≤ m * (m * t ^ 2 + 2 * b * t + c) := by rw [sq', sub_nonneg, ← r2]; nlinarith
  exact nonneg_of_mul_nonneg_right this m0

end ProjModel.X3Eye
