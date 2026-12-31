import ProjProofs.LemmasB
import ProjModel.Gen.projections.gnom.s02
import ProjModel.Gen.projections.ortho.s02
import ProjModel.Gen.projections.nsper.s02

/-! # `gnom`, `ortho`, `nsper`, `tpers`: the drawn point is where the line of sight meets the plane -/

namespace ProjModel.X3View

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-! ## Vectors of space, places of the unit sphere -/

abbrev V := ℝ × ℝ × ℝ

def dot (u v : V) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def place (lam phi : ℝ) : V := (cos phi * cos lam, cos phi * sin lam, sin phi)

def east : V := (0, 1, 0)

def north (phi0 : ℝ) : V := (-sin phi0, 0, cos phi0)

def Hides (eye p : V) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ dot (p + t • (eye - p)) (p + t • (eye - p)) < 1

theorem x3_dot_place (lam phi phi0 : ℝ) :
    dot (place lam phi) (place 0 phi0) = sin phi0 * sin phi + cos phi0 * cos phi * cos lam := by
  simp only [dot, place, cos_zero, sin_zero]; ring

theorem x3_dot_east (lam phi : ℝ) : dot (place lam phi) east = cos phi * sin lam := by
  simp only [dot, place, east]; ring

theorem x3_dot_north (lam phi phi0 : ℝ) :
    dot (place lam phi) (north phi0) = cos phi0 * sin phi - sin phi0 * cos phi * cos lam := by
  simp only [dot, place, north]; ring

theorem x3_dot_self (lam phi : ℝ) : dot (place lam phi) (place lam phi) = 1 := by
  simp only [dot, place]
  linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi

theorem x3_split (phi0 : ℝ) (p : V) :
    p = dot p (place 0 phi0) • place 0 phi0 + dot p east • east + dot p (north phi0) • north phi0 := by
  obtain ⟨a, b, c⟩ := p
  have h := sin_sq_add_cos_sq phi0
  simp only [dot, place, east, north, cos_zero, sin_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -a * h
  · ring
  · linear_combination -c * h

theorem x3_dot_add (u v w : V) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

theorem x3_dot_smul (a : ℝ) (u v : V) : dot (a • u) v = a * dot u v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem x3_dot_comm (u v : V) : dot u v = dot v u := by simp only [dot]; ring

/-- The unit ball is between the eye and a point of the sphere exactly when the eye is below the horizon plane of
the point. -/
theorem x3_hides_iff (eye p : V) (hp : dot p p = 1) : Hides eye p ↔ dot p eye < 1 := by
  have key : ∀ t : ℝ, dot (p + t • (eye - p)) (p + t • (eye - p)) =
      1 + 2 * t * (dot p eye - 1) + t ^ 2 * dot (eye - p) (eye - p) := by
    intro t
    have : dot (p + t • (eye - p)) (p + t • (eye - p)) =
      dot p p + 2 * t * (dot p eye - dot p p) + t ^ 2 * dot (eye - p) (eye - p) := by
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [this, hp]
  have hn : 0 ≤ dot (eye - p) (eye - p) := by
    simp only [dot]
    linarith [mul_self_nonneg (eye - p).1, mul_self_nonneg (eye - p).2.1, mul_self_nonneg (eye - p).2.2]
  constructor
  · rintro ⟨t, h0, _, h⟩
    rw [key] at h
    by_contra hc
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr (not_lt.mp hc)), mul_nonneg (sq_nonneg t) hn]
  · intro h
    set N := dot (eye - p) (eye - p)
    set d := 1 - dot p eye with hd
    have hd0 : 0 < d := by linarith
    refine ⟨d / (N + d + 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
    rw [key]
    have e : 1 + 2 * (d / (N + d + 1)) * (dot p eye - 1) + (d / (N + d + 1)) ^ 2 * N =
        1 - d ^ 2 / (N + d + 1) ^ 2 * (N + 2 * d + 2) := by
      rw [show dot p eye - 1 = -d by rw [hd]; ring]; field_simp; ring
    rw [e]
    have : 0 < d ^ 2 / (N + d + 1) ^ 2 * (N + 2 * d + 2) := by positivity
    linarith

/-! ## `gnom` -/

def gnomCentre (self : gnom.Gnom ℝ) : ℝ :=
  match self.mode with
  | .North => π / 2
  | .South => -(π / 2)
  | .Equator => 0
  | .Oblique => self.phi0

structure GnomStored (o : gnom.Gnom ℝ) : Prop where
  sphere : o.geodesic = none
  sinph0 : o.sinph0 = sin o.phi0
  cosph0 : o.cosph0 = cos o.phi0

theorem x3_gnom_raw (self : gnom.Gnom ℝ) (hb : GnomStored self) (lam phi : ℝ) :
    self.forward lam phi = if dot (place lam phi) (place 0 (gnomCentre self)) ≤ 1.0e-10
      then .error Gen.engine.TransformError.OutsideDomain
      else .ok (dot (place lam phi) east / dot (place lam phi) (place 0 (gnomCentre self)),
        dot (place lam phi) (north (gnomCentre self)) / dot (place lam phi) (place 0 (gnomCentre self))) := by
  obtain ⟨h0, h1, h2⟩ := hb
  rw [x3_dot_place, x3_dot_east, x3_dot_north]
  unfold gnom.Gnom.forward gnomCentre gnom.EPS10
  cases hm : self.mode <;> simp only [h0, h1, h2] <;> num_goal <;>
    (try simp only [sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero, zero_mul, one_mul, zero_add, add_zero,
      zero_sub, sub_zero, neg_mul, neg_neg]) <;>
    split_ifs <;> first | rfl | (congr 2 <;> ring)

/-- `gnom` on the sphere, four modes: the half-line from the centre of the Earth through the place meets the plane
tangent at the origin of the map at the drawn point. -/
theorem x3_gnom_sight (self : gnom.Gnom ℝ) (hb : GnomStored self) (lam phi x y : ℝ)
    (ok : self.forward lam phi = .ok (x, y)) :
    ∃ s : ℝ, 0 < s ∧
      s • place lam phi = place 0 (gnomCentre self) + x • east + y • north (gnomCentre self) := by
  rw [x3_gnom_raw self hb] at ok
  split at ok
  · cases ok
  rename_i h
  have hD : 0 < dot (place lam phi) (place 0 (gnomCentre self)) := by
    have := not_le.mp h; norm_num at this; linarith
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  refine ⟨(dot (place lam phi) (place 0 (gnomCentre self)))⁻¹, by positivity, ?_⟩
  refine (congrArg (fun v => (dot (place lam phi) (place 0 (gnomCentre self)))⁻¹ • v)
    (x3_split (gnomCentre self) (place lam phi))).trans ?_
  simp only [smul_add, smul_smul]
  rw [inv_mul_cancel₀ hD.ne', one_smul, ← ok.1, ← ok.2, inv_mul_eq_div, inv_mul_eq_div]

/-- `gnom` on the sphere: every place whose angular distance `z` to the origin has `cos z > 1e-10` is drawn, any other
one is refused. -/
theorem x3_gnom_drawn (self : gnom.Gnom ℝ) (hb : GnomStored self) (lam phi : ℝ) :
    (∃ q, self.forward lam phi = .ok q) ↔ 1.0e-10 < dot (place lam phi) (place 0 (gnomCentre self)) := by
  rw [x3_gnom_raw self hb]
  split
  · rename_i h; simpa using h
  · rename_i h; simpa using h

theorem x3_gnom_plane (self : gnom.Gnom ℝ) (hb : GnomStored self) (n : V) (lam phi x y : ℝ)
    (ok : self.forward lam phi = .ok (x, y)) : dot n (place lam phi) = 0 ↔
      dot n east * x + dot n (north (gnomCentre self)) * y + dot n (place 0 (gnomCentre self)) = 0 := by
  obtain ⟨s, hs, e⟩ := x3_gnom_sight self hb lam phi x y ok
  have h := congrArg (dot n) e
  rw [x3_dot_comm n (s • _), x3_dot_smul, x3_dot_comm _ n, x3_dot_comm n (_ + _), x3_dot_add, x3_dot_add, x3_dot_smul,
    x3_dot_smul, x3_dot_comm _ n, x3_dot_comm _ n, x3_dot_comm _ n] at h
  constructor
  · intro h0; rw [h0] at h; linarith
  · intro h0
    have : s * dot n (place lam phi) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hs.ne'

/-- `gnom` on the sphere, four modes: drawn places lie on one great circle (they are all orthogonal to one vector that
is not null) exactly when their images lie on one straight line. -/
theorem x3_gnom_great_circles (self : gnom.Gnom ℝ) (hb : GnomStored self) (S : Set (ℝ × ℝ)) (hS : S.Nonempty)
    (F : ℝ × ℝ → ℝ × ℝ) (ok : ∀ p ∈ S, self.forward p.1 p.2 = .ok (F p)) :
    (∃ n : V, n ≠ 0 ∧ ∀ p ∈ S, dot n (place p.1 p.2) = 0) ↔
      ∃ a b c : ℝ, (a, b) ≠ (0, 0) ∧ ∀ p ∈ S, a * (F p).1 + b * (F p).2 + c = 0 := by
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨_, _, _, ?_, fun p hp => (x3_gnom_plane self hb n p.1 p.2 _ _ (ok p hp)).mp (h p hp)⟩
    intro h0
    obtain ⟨p, hp⟩ := hS
    have h1 := (x3_gnom_plane self hb n p.1 p.2 _ _ (ok p hp)).mp (h p hp)
    simp only [Prod.mk.injEq] at h0
    rw [h0.1, h0.2] at h1
    apply hn
    rw [x3_split (gnomCentre self) n, h0.1, h0.2, show dot n (place 0 (gnomCentre self)) = 0 by linarith]
    simp
  · rintro ⟨a, b, c, hab, h⟩
    have h2 := sin_sq_add_cos_sq (gnomCentre self)
    have e1 : dot (c • place 0 (gnomCentre self) + a • east + b • north (gnomCentre self)) east = a := by
      simp only [dot, place, east, north, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_zero]; ring
    have e2 : dot (c • place 0 (gnomCentre self) + a • east + b • north (gnomCentre self)) (north (gnomCentre self)) = b := by
      simp only [dot, place, east, north, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_zero]
      linear_combination b * h2
    have e3 : dot (c • place 0 (gnomCentre self) + a • east + b • north (gnomCentre self)) (place 0 (gnomCentre self)) = c := by
      simp only [dot, place, east, north, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_zero,
        sin_zero]
      linear_combination c * h2
    refine ⟨c • place 0 (gnomCentre self) + a • east + b • north (gnomCentre self), ?_, fun p hp =>
      (x3_gnom_plane self hb _ p.1 p.2 _ _ (ok p hp)).mpr (by rw [e1, e2, e3]; exact h p hp)⟩
    intro h0
    rw [h0] at e1 e2
    apply hab
    rw [← e1, ← e2]
    simp [dot]

/-- A plane at the distance `1` from the eye: the angle between two of its points is not more than their distance. -/
theorem x3_v_angle (x y x' y' : ℝ) :
    arccos ((1 + x * x' + y * y') / (√(1 + x ^ 2 + y ^ 2) * √(1 + x' ^ 2 + y' ^ 2))) ≤ √((x - x') ^ 2 + (y - y') ^ 2) := by
  obtain ⟨p, hp⟩ : ∃ p, p = √(1 + x ^ 2 + y ^ 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 + x' ^ 2 + y' ^ 2) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have q0 : 0 < q := by rw [hq]; positivity
  have p2 : p ^ 2 = 1 + x ^ 2 + y ^ 2 := by rw [hp]; exact sq_sqrt (by positivity)
  have q2 : q ^ 2 = 1 + x' ^ 2 + y' ^ 2 := by rw [hq]; exact sq_sqrt (by positivity)
  obtain ⟨g, hg⟩ : ∃ g, g = √((x - x') ^ 2 + (y - y') ^ 2) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; exact sqrt_nonneg _
  have g2 : g ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by rw [hg]; exact sq_sqrt (by positivity)
  rw [← hp, ← hq, ← hg]
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + x * x' + y * y') / (p * q) := ⟨_, rfl⟩
  have cpq : c * (p * q) = 1 + x * x' + y * y' := by rw [hc, div_mul_cancel₀ _ (by positivity)]
  rw [← hc]
  have cross : (p * q) ^ 2 - (c * (p * q)) ^ 2 = (x * y' - y * x') ^ 2 + g ^ 2 := by
    rw [cpq, mul_pow, p2, q2, g2]; ring
  have cc : c ^ 2 ≤ 1 := by
    have : 0 ≤ (p * q) ^ 2 * (1 - c ^ 2) := by
      rw [show (p * q) ^ 2 * (1 - c ^ 2) = (p * q) ^ 2 - (c * (p * q)) ^ 2 by ring, cross]; positivity
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  have cr := abs_le.mp ((sq_le_one_iff_abs_le_one c).mp cc)
  obtain ⟨h, hh⟩ : ∃ h, h = arccos c / 2 := ⟨_, rfl⟩
  have th : arccos c = 2 * h := by rw [hh]; ring
  have h0 : 0 ≤ h := by rw [hh]; have := arccos_nonneg c; positivity
  have hc2 : cos (2 * h) = c := by rw [← th]; exact cos_arccos cr.1 cr.2
  have hs2 : sin (2 * h) = √(1 - c ^ 2) := by rw [← th]; exact sin_arccos c
  rw [th]
  rcases g0.lt_or_eq with gp | gz
  · have area : g ≤ p * q * sin (2 * h) := by
      rw [hs2]
      refine (sq_le_sq₀ g0 (by positivity)).mp ?_
      rw [mul_pow, sq_sqrt (by linarith), show (p * q) ^ 2 * (1 - c ^ 2) = (p * q) ^ 2 - (c * (p * q)) ^ 2 by ring, cross]
      linarith [sq_nonneg (x * y' - y * x')]
    have sp : 0 < sin (2 * h) := by
      by_contra n
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p * q by positivity) (not_lt.mp n)
      linarith
    have hlt : 2 * h < π := by
      refine lt_of_le_of_ne (by rw [← th]; exact arccos_le_pi _) fun e => ?_
      rw [e, sin_pi] at sp; exact lt_irrefl _ sp
    have side : 2 * (p * q) * (1 - c) ≤ g ^ 2 := by
      have : g ^ 2 = p ^ 2 + q ^ 2 - 2 * (c * (p * q)) := by rw [cpq, p2, q2, g2]; ring
      linarith [sq_nonneg (p - q)]
    have c1 : 0 ≤ 1 - c := by linarith [cr.2]
    have k : 2 * (1 - c) ≤ g * sin (2 * h) := by
      have a := mul_le_mul_of_nonneg_right side sp.le
      have b := mul_le_mul_of_nonneg_left area (mul_nonneg two_pos.le c1)
      refine le_of_mul_le_mul_left ?_ gp
      linarith
    have ch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have sh : 0 < sin h := by
      rw [sin_two_mul] at sp
      by_contra n
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) ch.le
      linarith
    have k2 : 2 * sin h ≤ g * cos h := by
      rw [← hc2, sin_two_mul, cos_two_mul, cos_sq'] at k
      refine le_of_mul_le_mul_left ?_ (show 0 < 2 * sin h by linarith)
      linarith
    have t := le_tan h0 (by linarith : h < π / 2)
    have : 2 * tan h ≤ g := by rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ ch]; exact k2
    linarith
  · rw [← gz] at g2
    have a : x = x' := by nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
    have b : y = y' := by nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
    have : c = 1 := by
      have pq : p = q := by rw [hp, hq, a, b]
      rw [hc, div_eq_one_iff_eq (by positivity)]
      rw [← pq, ← a, ← b]; linear_combination -p2
    rw [← th, this, arccos_one]; exact g0

/-- `gnom` on the sphere, four aspects: two places drawn on the map are never closer there than their great-circle
distance. -/
theorem x3_gnom_never_closer (self : gnom.Gnom ℝ) (hb : GnomStored self) (lam phi lam' phi' x y x' y' : ℝ)
    (ok : self.forward lam phi = .ok (x, y)) (ok' : self.forward lam' phi' = .ok (x', y')) :
    arccos (dot (place lam phi) (place lam' phi')) ≤ √((x - x') ^ 2 + (y - y') ^ 2) := by
  obtain ⟨s, s0, h⟩ := x3_gnom_sight self hb lam phi x y ok
  obtain ⟨s', s0', h'⟩ := x3_gnom_sight self hb lam' phi' x' y' ok'
  have hc := sin_sq_add_cos_sq (gnomCentre self)
  have o1 := x3_dot_self lam phi
  have o2 := x3_dot_self lam' phi'
  have frame (x y x' y' : ℝ) : dot (place 0 (gnomCentre self) + x • east + y • north (gnomCentre self))
      (place 0 (gnomCentre self) + x' • east + y' • north (gnomCentre self)) = 1 + x * x' + y * y' := by
    simp only [dot, place, east, north, cos_zero, sin_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    linear_combination (1 + y * y') * hc
  have pull (a b : ℝ) (u v : V) : dot (a • u) (b • v) = a * b * dot u v := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have n1 : s = √(1 + x ^ 2 + y ^ 2) := by
    rw [show 1 + x ^ 2 + y ^ 2 = s ^ 2 by have := frame x y x y; rw [← h, pull, o1] at this; linarith, sqrt_sq s0.le]
  have n2 : s' = √(1 + x' ^ 2 + y' ^ 2) := by
    rw [show 1 + x' ^ 2 + y' ^ 2 = s' ^ 2 by have := frame x' y' x' y'; rw [← h', pull, o2] at this; linarith, sqrt_sq s0'.le]
  have d := frame x y x' y'
  rw [← h, ← h', pull] at d
  refine le_of_eq_of_le (congrArg arccos ?_) (x3_v_angle x y x' y')
  rw [← n1, ← n2, ← d]
  field_simp

/-! ## `ortho` -/

/-- The point of the ellipsoid of half-axes `1` and `√(1 - es)`, of latitude `phi`. -/
def spot (es lam phi : ℝ) : V :=
  (1 / √(1 - es * sin phi ^ 2) * cos phi * cos lam, 1 / √(1 - es * sin phi ^ 2) * cos phi * sin lam,
    1 / √(1 - es * sin phi ^ 2) * (1 - es) * sin phi)

def Inside (es : ℝ) (p : V) : Prop := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 / (1 - es) < 1

theorem x3_w_pos {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (phi : ℝ) : 0 < 1 - es * sin phi ^ 2 := by
  nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]

theorem x3_behind_iff {es : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (lam phi : ℝ) (d : V) :
    (∃ t : ℝ, 0 < t ∧ Inside es (spot es lam phi + t • d)) ↔ dot (place lam phi) d < 0 := by
  have hw := x3_w_pos h0 h1 phi
  have hb : 0 < 1 - es := by linarith
  obtain ⟨w, hwd⟩ : ∃ w, w = √(1 - es * sin phi ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwd]; exact sqrt_pos.mpr hw
  have hw2 : w ^ 2 = 1 - es * sin phi ^ 2 := by rw [hwd]; exact sq_sqrt hw.le
  set N := d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 / (1 - es) with hN
  have hN0 : 0 ≤ N := by positivity
  have key : ∀ t : ℝ, Inside es (spot es lam phi + t • d) ↔
      1 + 2 * t * (dot (place lam phi) d / w) + t ^ 2 * N < 1 := by
    intro t
    have : (spot es lam phi + t • d).1 ^ 2 + (spot es lam phi + t • d).2.1 ^ 2 +
        (spot es lam phi + t • d).2.2 ^ 2 / (1 - es) = 1 + 2 * t * (dot (place lam phi) d / w) + t ^ 2 * N := by
      simp only [spot, dot, place, hN, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← hwd]
      field_simp
      linear_combination (1 - es) * cos phi ^ 2 * sin_sq_add_cos_sq lam + (1 - es) * sin_sq_add_cos_sq phi -
        (1 - es) * hw2
    rw [Inside, this]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [key] at h
    by_contra hc
    have : 0 ≤ dot (place lam phi) d / w := div_nonneg (not_lt.mp hc) hw0.le
    nlinarith [mul_nonneg ht.le this, mul_nonneg (sq_nonneg t) hN0]
  · intro h
    set g := -(dot (place lam phi) d / w) with hg
    have hg0 : 0 < g := by rw [hg, neg_pos]; exact div_neg_of_neg_of_pos h hw0
    refine ⟨g / (N + 1), by positivity, ?_⟩
    rw [key, show dot (place lam phi) d / w = -g by rw [hg]; ring]
    have e : 1 + 2 * (g / (N + 1)) * -g + (g / (N + 1)) ^ 2 * N = 1 - g ^ 2 / (N + 1) ^ 2 * (N + 2) := by
      field_simp; ring
    rw [e]
    have : 0 < g ^ 2 / (N + 1) ^ 2 * (N + 2) := by positivity
    linarith

def orthoEs (self : ortho.Ortho ℝ) : ℝ := if self.ellips = true then self.es else 0

def orthoCentre (self : ortho.Ortho ℝ) : ℝ :=
  if self.ellips = true then self.phi0 else
  match self.mode with
  | .North => π / 2
  | .South => -(π / 2)
  | .Equator => 0
  | .Oblique => self.phi0

structure OrthoStored (o : ortho.Ortho ℝ) : Prop where
  sinph0 : o.sinph0 = sin o.phi0
  cosph0 : o.cosph0 = cos o.phi0
  nu0 : o.ellips = true → o.nu0 = 1 / √(1 - o.es * sin o.phi0 ^ 2)
  es0 : 0 ≤ o.es
  es1 : o.es < 1
  north : o.mode = .North → |o.phi0 - π / 2| ≤ 1.0e-10
  south : o.mode = .South → |o.phi0 + π / 2| ≤ 1.0e-10
  turn : o.sinalpha ^ 2 + o.cosalpha ^ 2 = 1

theorem x3_ortho_es (self : ortho.Ortho ℝ) (hb : OrthoStored self) : 0 ≤ orthoEs self ∧ orthoEs self < 1 := by
  unfold orthoEs; split
  · exact ⟨hb.es0, hb.es1⟩
  · norm_num

theorem x3_ortho_value (self : ortho.Ortho ℝ) (hb : OrthoStored self) (lam phi x y : ℝ)
    (ok : self.forward lam phi = .ok (x, y)) :
    (x, y) = self.rotate_fwd
      (dot (spot (orthoEs self) lam phi - spot (orthoEs self) 0 (orthoCentre self)) east)
      (dot (spot (orthoEs self) lam phi - spot (orthoEs self) 0 (orthoCentre self)) (north (orthoCentre self))) := by
  unfold ortho.Ortho.forward at ok
  by_cases hel : self.ellips = true
  · simp only [hel, orthoEs, orthoCentre, hb.nu0 hel, hb.sinph0, hb.cosph0] at ok ⊢
    num_at ok
    split at ok
    · cases ok
    simp only [Except.ok.injEq] at ok
    rw [← ok]
    simp only [spot, dot, east, north, ite_true, Prod.fst_sub, Prod.snd_sub, sin_zero, cos_zero]
    rw [show self.es * sin phi * sin phi = self.es * sin phi ^ 2 by ring]
    congr 1 <;> ring
  · rw [Bool.not_eq_true] at hel
    simp only [hel, Bool.false_eq_true, not_false_eq_true, ite_true, orthoEs, orthoCentre, ite_false] at ok ⊢
    unfold ortho.Ortho.sphere_forward at ok
    cases hm : self.mode <;> simp only [hm, hb.sinph0, hb.cosph0] at ok ⊢ <;> num_at ok <;> split at ok <;>
      first | (cases ok; done) | skip
    all_goals
      simp only [Except.ok.injEq] at ok
      rw [← ok]
      simp only [spot, dot, east, north, Prod.fst_sub, Prod.snd_sub, sin_zero, cos_zero, sin_neg, cos_neg,
        sin_pi_div_two, cos_pi_div_two, zero_mul, sub_zero, sqrt_one, div_one]
      congr 1 <;> ring

/-- `ortho`, ellipsoid and sphere, every aspect: seen from infinity above the origin of the map, the place goes along
the line of sight to the drawn point of the plane tangent there, whose axes are turned by `alpha`; the plane is
enlarged by `k_0`. -/
theorem x3_ortho_sight (self : ortho.Ortho ℝ) (hb : OrthoStored self) (lam phi x y : ℝ)
    (ok : self.forward lam phi = .ok (x, y)) :
    ∃ s : ℝ, self.k0 • (spot (orthoEs self) lam phi - spot (orthoEs self) 0 (orthoCentre self)) =
      s • place 0 (orthoCentre self)
        + x • (self.cosalpha • east - self.sinalpha • north (orthoCentre self))
        + y • (self.sinalpha • east + self.cosalpha • north (orthoCentre self)) := by
  have h := x3_ortho_value self hb lam phi x y ok
  unfold ortho.Ortho.rotate_fwd at h
  num_at h
  simp only [Prod.mk.injEq] at h
  generalize spot (orthoEs self) lam phi - spot (orthoEs self) 0 (orthoCentre self) = d at *
  refine ⟨self.k0 * dot d (place 0 (orthoCentre self)), ?_⟩
  refine (congrArg (fun v => self.k0 • v) (x3_split (orthoCentre self) d)).trans ?_
  generalize dot d east = u at *
  generalize dot d (north (orthoCentre self)) = v at *
  generalize dot d (place 0 (orthoCentre self)) = w at *
  have ht := hb.turn
  rw [h.1, h.2]
  simp only [place, east, north, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination self.k0 * v * sin (orthoCentre self) * ht
  · linear_combination -self.k0 * u * ht
  · linear_combination -self.k0 * v * cos (orthoCentre self) * ht

/-- `ortho`, ellipsoid and sphere, every aspect: two places drawn on the map are never farther apart there than the straight
line that joins them through the Earth, times `k_0`. -/
theorem x3_ortho_never_farther (self : ortho.Ortho ℝ) (hb : OrthoStored self) (lam phi lam' phi' x y x' y' : ℝ)
    (ok : self.forward lam phi = .ok (x, y)) (ok' : self.forward lam' phi' = .ok (x', y')) :
    √((x - x') ^ 2 + (y - y') ^ 2) ≤ |self.k0| * √(dot (spot (orthoEs self) lam phi - spot (orthoEs self) lam' phi')
      (spot (orthoEs self) lam phi - spot (orthoEs self) lam' phi')) := by
  obtain ⟨s, h⟩ := x3_ortho_sight self hb lam phi x y ok
  obtain ⟨s', h'⟩ := x3_ortho_sight self hb lam' phi' x' y' ok'
  have ht := hb.turn
  have hc := sin_sq_add_cos_sq (orthoCentre self)
  generalize spot (orthoEs self) lam phi = p at *
  generalize spot (orthoEs self) lam' phi' = q at *
  generalize spot (orthoEs self) 0 (orthoCentre self) = o at *
  generalize orthoCentre self = c at *
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨o1, o2, o3⟩ := o
  simp only [place, east, north, cos_zero, sin_zero, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq] at h h'
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  rw [← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _)]
  refine sqrt_le_sqrt ?_
  simp only [dot, Prod.mk_sub_mk]
  obtain ⟨X, hX⟩ : ∃ X, X = x - x' := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y - y' := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s - s' := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Y * self.cosalpha - X * self.sinalpha := ⟨_, rfl⟩
  have e1 : self.k0 * (p1 - q1) = S * cos c - N * sin c := by rw [hN, hX, hY, hS]; linear_combination a1 - b1
  have e2 : self.k0 * (p2 - q2) = X * self.cosalpha + Y * self.sinalpha := by rw [hX, hY]; linear_combination a2 - b2
  have e3 : self.k0 * (p3 - q3) = S * sin c + N * cos c := by rw [hN, hX, hY, hS]; linear_combination a3 - b3
  have all : self.k0 ^ 2 * ((p1 - q1) * (p1 - q1) + (p2 - q2) * (p2 - q2) + (p3 - q3) * (p3 - q3)) = S ^ 2 + (X ^ 2 + Y ^ 2) := by
    calc _ = (self.k0 * (p1 - q1)) ^ 2 + (self.k0 * (p2 - q2)) ^ 2 + (self.k0 * (p3 - q3)) ^ 2 := by ring
      _ = S ^ 2 + N ^ 2 + (X * self.cosalpha + Y * self.sinalpha) ^ 2 := by rw [e1, e2, e3]; linear_combination (S ^ 2 + N ^ 2) * hc
      _ = _ := by rw [hN]; linear_combination (X ^ 2 + Y ^ 2) * ht
  rw [← hX, ← hY, all]
  linarith [sq_nonneg S]

/-- `ortho`, ellipsoid and sphere, every aspect: a place that nothing hides from the observer is drawn. -/
theorem x3_ortho_visible (self : ortho.Ortho ℝ) (hb : OrthoStored self) (lam phi : ℝ) (hp : |phi| ≤ π / 2)
    (see : ¬ ∃ t : ℝ, 0 < t ∧ Inside (orthoEs self) (spot (orthoEs self) lam phi + t • place 0 (orthoCentre self))) :
    ∃ q, self.forward lam phi = .ok q := by
  obtain ⟨he0, he1⟩ := x3_ortho_es self hb
  rw [x3_behind_iff he0 he1, x3_dot_place, not_lt] at see
  have hp' := abs_le.mp hp
  have hE : (ortho.EPS10 : ℝ) = 1 / 10 ^ 10 := by show (1.0e-10 : ℝ) = _; norm_num
  have hE' : (0 : ℝ) < 1 / 10 ^ 10 := by norm_num
  unfold ortho.Ortho.forward
  by_cases hel : self.ellips = true
  · simp only [hel, orthoCentre, ite_true] at see
    simp only [hel, hb.sinph0, hb.cosph0]
    num_goal
    rw [ite_eq_right (by linarith)]
    exact ⟨_, rfl⟩
  · rw [Bool.not_eq_true] at hel
    simp only [hel, orthoCentre, Bool.false_eq_true, ite_false] at see
    unfold ortho.Ortho.sphere_forward
    cases hm : self.mode <;> simp only [hel, hm, hb.sinph0, hb.cosph0, sin_neg, cos_neg, sin_pi_div_two,
      cos_pi_div_two, sin_zero, cos_zero] at see ⊢ <;> num_goal
    · have hs : 0 ≤ phi := by
        by_contra hc
        have := sin_neg_of_neg_of_neg_pi_lt (not_le.mp hc) (by linarith [pi_pos])
        linarith
      have := abs_le.mp (hb.north hm)
      rw [ite_eq_right (by rw [not_lt, sub_le_iff_le_add, abs_le]; constructor <;> linarith [pi_pos])]
      exact ⟨_, rfl⟩
    · have hs : phi ≤ 0 := by
        by_contra hc
        have := sin_pos_of_pos_of_lt_pi (not_le.mp hc) (by linarith [pi_pos])
        linarith
      have := abs_le.mp (hb.south hm)
      rw [ite_eq_right (by rw [not_lt, sub_le_iff_le_add, abs_le]; constructor <;> linarith [pi_pos])]
      exact ⟨_, rfl⟩
    · split
      · linarith
      · exact ⟨_, rfl⟩
    · rw [ite_eq_right (by linarith)]
      exact ⟨_, rfl⟩

/-- `ortho`, ellipsoid and sphere, every aspect: a place below the horizon by more than `2e-10` radian is refused. -/
theorem x3_ortho_hidden (self : ortho.Ortho ℝ) (hb : OrthoStored self) (lam phi : ℝ) (hp : |phi| ≤ π / 2)
    (hid : dot (place lam phi) (place 0 (orthoCentre self)) < -2.0e-10) :
    self.forward lam phi = .error Gen.engine.TransformError.OutsideDomain := by
  have hE : (ortho.EPS10 : ℝ) = 1 / 10 ^ 10 := by show (1.0e-10 : ℝ) = _; norm_num
  rw [x3_dot_place] at hid
  have hp' := abs_le.mp hp
  unfold ortho.Ortho.forward
  by_cases hel : self.ellips = true
  · simp only [hel, orthoCentre, ite_true] at hid
    simp only [hel, hb.sinph0, hb.cosph0]
    num_goal
    rw [ite_eq_left (by norm_num at hE hid ⊢; linarith)]
  · rw [Bool.not_eq_true] at hel
    simp only [hel, orthoCentre, Bool.false_eq_true, ite_false] at hid
    unfold ortho.Ortho.sphere_forward
    cases hm : self.mode <;> simp only [hel, hm, hb.sinph0, hb.cosph0, sin_neg, cos_neg, sin_pi_div_two,
      cos_pi_div_two, sin_zero, cos_zero] at hid ⊢ <;> num_goal
    · have hs : phi < -2.0e-10 := by
        by_contra hc
        rcases le_total phi 0 with h | h
        · have := sin_le (neg_nonneg.mpr h)
          rw [sin_neg] at this
          linarith
        · have := sin_nonneg_of_nonneg_of_le_pi h (by linarith [pi_pos])
          norm_num at hid
          linarith
      have := abs_le.mp (hb.north hm)
      rw [ite_eq_left (by
        rw [abs_of_nonpos (by norm_num at hs this; linarith [pi_pos])]; norm_num at hE hs this ⊢; linarith)]
    · have hs : 2.0e-10 < phi := by
        by_contra hc
        rcases le_total 0 phi with h | h
        · have := sin_le h
          linarith
        · have := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by linarith [pi_pos])
          rw [sin_neg] at this
          norm_num at hid
          linarith
      have := abs_le.mp (hb.south hm)
      rw [ite_eq_left (by
        rw [abs_of_nonneg (by norm_num at hs this; linarith [pi_pos])]; norm_num at hE hs this ⊢; linarith)]
    · split
      · rfl
      · rename_i h; norm_num at hE hid h; linarith
    · rw [ite_eq_left (by norm_num at hE hid ⊢; linarith)]

/-! ## `nsper`, `tpers` -/

def nsperCentre (o : nsper.NsPer ℝ) : ℝ :=
  match o.mode with
  | .North => π / 2
  | .South => -(π / 2)
  | .Equator => 0
  | .Oblique => o.phi0

/-- What `finish` stores for the height `pn1 > 0`, in radii of the Earth. -/
structure NsperStored (o : nsper.NsPer ℝ) : Prop where
  pn1 : 0 < o.pn1
  p : o.p = 1 + o.pn1
  rp : o.rp = 1 / o.p
  h : o.h = 1 / o.pn1
  oblique : o.mode = .Oblique → o.sinph0 = sin o.phi0 ∧ o.cosph0 = cos o.phi0

/-- The place of the observer: on the vertical of the origin of the map, at the height `pn1` above the sphere. -/
def nsperEye (o : nsper.NsPer ℝ) : V := (1 + o.pn1) • place 0 (nsperCentre o)

theorem x3_dot_smul_right (a : ℝ) (u v : V) : dot u (a • v) = a * dot u v := by
  rw [x3_dot_comm, x3_dot_smul, x3_dot_comm]

theorem x3_dot_le_one (lam phi phi0 : ℝ) : dot (place lam phi) (place 0 phi0) ≤ 1 := by
  rw [x3_dot_place]
  nlinarith [sphere_sum phi0 phi lam, sq_nonneg (cos phi * sin lam),
    sq_nonneg (cos phi0 * sin phi - sin phi0 * cos phi * cos lam),
    sq_nonneg (sin phi0 * sin phi + cos phi0 * cos phi * cos lam - 1)]

theorem x3_nsper_raw (o : nsper.NsPer ℝ) (hb : NsperStored o) (lam phi : ℝ) :
    let D := dot (place lam phi) (place 0 (nsperCentre o))
    let X := o.pn1 / (1 + o.pn1 - D) * dot (place lam phi) east
    let Y := o.pn1 / (1 + o.pn1 - D) * dot (place lam phi) (north (nsperCentre o))
    let B := (Y * o.cg + X * o.sg) * o.sw * (1 / o.pn1) + o.cw
    o.forward lam phi = if D < 1 / (1 + o.pn1) then .error Gen.engine.TransformError.OutsideDomain
      else if o.tilt = true then .ok ((X * o.cg - Y * o.sg) * o.cw * (1 / B), (Y * o.cg + X * o.sg) * (1 / B))
      else .ok (X, Y) := by
  obtain ⟨hn, hp, hr, hh, ho⟩ := hb
  intro D X Y B
  have key : ∀ X' Y' : ℝ, X' = X → Y' = Y →
      (if o.tilt = true then (Except.ok ((X' * o.cg - Y' * o.sg) * o.cw *
        (1 / ((Y' * o.cg + X' * o.sg) * o.sw * (1 / o.pn1) + o.cw)),
        (Y' * o.cg + X' * o.sg) * (1 / ((Y' * o.cg + X' * o.sg) * o.sw * (1 / o.pn1) + o.cw))) :
          Except Gen.engine.TransformError (ℝ × ℝ)) else .ok (X', Y')) =
      if o.tilt = true then .ok ((X * o.cg - Y * o.sg) * o.cw * (1 / B), (Y * o.cg + X * o.sg) * (1 / B))
      else .ok (X, Y) := by
    rintro _ _ rfl rfl; rfl
  unfold nsper.NsPer.forward
  cases hm : o.mode
  all_goals
    try simp only [(ho hm).1, (ho hm).2]
    simp only [hh, hr, hp]
    num_goal
  · have e : D = sin phi := by simp only [D, x3_dot_place, nsperCentre, hm, sin_pi_div_two, cos_pi_div_two]; ring
    rw [e]
    congr 1
    refine key _ _ ?_ ?_
    · simp only [X, e, x3_dot_east]; ring
    · simp only [Y, e, x3_dot_north, nsperCentre, hm, sin_pi_div_two, cos_pi_div_two]; ring
  · have e : D = -sin phi := by
      simp only [D, x3_dot_place, nsperCentre, hm, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two]; ring
    rw [e]
    congr 1
    refine key _ _ ?_ ?_
    · simp only [X, e, x3_dot_east]; ring
    · simp only [Y, e, x3_dot_north, nsperCentre, hm, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two]; ring
  · have e : D = cos phi * cos lam := by simp only [D, x3_dot_place, nsperCentre, hm, sin_zero, cos_zero]; ring
    rw [e]
    congr 1
    refine key _ _ ?_ ?_
    · simp only [X, e, x3_dot_east]; ring
    · simp only [Y, e, x3_dot_north, nsperCentre, hm, sin_zero, cos_zero]; ring
  · have e : D = sin o.phi0 * sin phi + cos o.phi0 * cos phi * cos lam := by
      simp only [D, x3_dot_place, nsperCentre, hm]
    rw [e]
    congr 1
    refine key _ _ ?_ ?_
    · simp only [X, e, x3_dot_east]; ring
    · simp only [Y, e, x3_dot_north, nsperCentre, hm]

/-- `nsper` and `tpers` on the sphere, four aspects: a place is refused exactly when the Earth is between it and the
observer. -/
theorem x3_nsper_refused (o : nsper.NsPer ℝ) (hb : NsperStored o) (lam phi : ℝ) :
    o.forward lam phi = .error Gen.engine.TransformError.OutsideDomain ↔ Hides (nsperEye o) (place lam phi) := by
  rw [x3_hides_iff _ _ (x3_dot_self lam phi), x3_nsper_raw o hb, nsperEye, x3_dot_smul_right]
  have hn := hb.pn1
  have e : dot (place lam phi) (place 0 (nsperCentre o)) < 1 / (1 + o.pn1) ↔
      (1 + o.pn1) * dot (place lam phi) (place 0 (nsperCentre o)) < 1 := by
    rw [lt_div_iff₀ (by positivity), mul_comm]
  rw [← e]
  constructor
  · intro h
    by_contra hc
    rw [ite_eq_right hc] at h
    split at h <;> cases h
  · intro h; rw [ite_eq_left h]

theorem x3_nsper_ray (n : ℝ) (hn : 0 < n) (phi0 : ℝ) (P : V) (hD : 0 < 1 + n - dot P (place 0 phi0)) (k : ℝ) :
    k • (n / (1 + n - dot P (place 0 phi0))) • (P - (1 + n) • place 0 phi0) =
      (-(k * n)) • place 0 phi0 + (k * (n / (1 + n - dot P (place 0 phi0)) * dot P east)) • east +
        (k * (n / (1 + n - dot P (place 0 phi0)) * dot P (north phi0))) • north phi0 := by
  have h := x3_split phi0 P
  generalize dot P (place 0 phi0) = d at *
  generalize dot P east = u at *
  generalize dot P (north phi0) = v at *
  have hr : n / (1 + n - d) * (d - (1 + n)) = -n := by field_simp; ring
  generalize n / (1 + n - d) = r at *
  rw [h]
  simp only [place, east, north, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination k * cos phi0 * cos 0 * hr
  · linear_combination k * cos phi0 * sin 0 * hr
  · linear_combination k * sin phi0 * hr

/-- `nsper` on the sphere, four aspects: the half-line from the observer through the place meets the plane tangent at
the origin of the map at the drawn point. -/
theorem x3_nsper_sight (o : nsper.NsPer ℝ) (hb : NsperStored o) (ht : o.tilt = false) (lam phi x y : ℝ)
    (ok : o.forward lam phi = .ok (x, y)) :
    ∃ s : ℝ, 0 < s ∧ nsperEye o + s • (place lam phi - nsperEye o) =
      place 0 (nsperCentre o) + x • east + y • north (nsperCentre o) := by
  have hn := hb.pn1
  have hD : 0 < 1 + o.pn1 - dot (place lam phi) (place 0 (nsperCentre o)) := by
    linarith [x3_dot_le_one lam phi (nsperCentre o)]
  rw [x3_nsper_raw o hb] at ok
  simp only [ht] at ok
  split at ok
  · cases ok
  simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok
  refine ⟨o.pn1 / (1 + o.pn1 - dot (place lam phi) (place 0 (nsperCentre o))), by positivity, ?_⟩
  have h := x3_nsper_ray o.pn1 hn (nsperCentre o) (place lam phi) hD 1
  rw [one_smul, one_mul, one_mul, one_mul, ok.1, ok.2] at h
  rw [nsperEye, h]
  module

/-- `tpers` on the sphere, four aspects: the line from the observer through the place meets at the drawn point the plane
that passes through the origin of the map and is inclined by the tilt, `cw` and `sw` being its cosine and sine, towards
the azimuth of cosine `cg` and sine `sg`. The x axis is horizontal, the y axis goes up the slope. Left out: a line of
sight parallel to that plane. -/
theorem x3_tpers_sight (o : nsper.NsPer ℝ) (hb : NsperStored o) (ht : o.tilt = true) (hc : o.cg ^ 2 + o.sg ^ 2 = 1)
    (lam phi x y : ℝ) (ok : o.forward lam phi = .ok (x, y))
    (meet : dot (place lam phi - nsperEye o)
      (o.cw • place 0 (nsperCentre o) - o.sw • (o.sg • east + o.cg • north (nsperCentre o))) ≠ 0) :
    ∃ s : ℝ, nsperEye o + s • (place lam phi - nsperEye o) =
      place 0 (nsperCentre o) + x • (o.cg • east - o.sg • north (nsperCentre o)) +
        y • (o.cw • (o.sg • east + o.cg • north (nsperCentre o)) + o.sw • place 0 (nsperCentre o)) := by
  have hn := hb.pn1
  have hD : 0 < 1 + o.pn1 - dot (place lam phi) (place 0 (nsperCentre o)) := by
    linarith [x3_dot_le_one lam phi (nsperCentre o)]
  rw [x3_nsper_raw o hb] at ok
  simp only [ht] at ok
  split at ok
  · cases ok
  simp only [ite_true, Except.ok.injEq, Prod.mk.injEq] at ok
  have h1 := x3_nsper_ray o.pn1 hn (nsperCentre o) (place lam phi) hD 1
  simp only [one_smul, one_mul] at h1
  have h := x3_nsper_ray o.pn1 hn (nsperCentre o) (place lam phi) hD
  have hs : 0 < o.pn1 / (1 + o.pn1 - dot (place lam phi) (place 0 (nsperCentre o))) := by positivity
  generalize hX : o.pn1 / (1 + o.pn1 - dot (place lam phi) (place 0 (nsperCentre o))) * dot (place lam phi) east = X at *
  generalize hY : o.pn1 / (1 + o.pn1 - dot (place lam phi) (place 0 (nsperCentre o))) *
    dot (place lam phi) (north (nsperCentre o)) = Y at *
  generalize o.pn1 / (1 + o.pn1 - dot (place lam phi) (place 0 (nsperCentre o))) = r at *
  obtain ⟨B, hB⟩ : ∃ B, B = (Y * o.cg + X * o.sg) * o.sw * (1 / o.pn1) + o.cw := ⟨_, rfl⟩
  have hB0 : B ≠ 0 := by
    intro h0
    apply meet
    have h2 := congrArg (fun v => dot v (o.cw • place 0 (nsperCentre o) -
      o.sw • (o.sg • east + o.cg • north (nsperCentre o)))) h1
    rw [← nsperEye] at h2
    beta_reduce at h2
    rw [x3_dot_smul] at h2
    have h3 : dot (-o.pn1 • place 0 (nsperCentre o) + X • east + Y • north (nsperCentre o)) (o.cw • place 0 (nsperCentre o) -
      o.sw • (o.sg • east + o.cg • north (nsperCentre o))) = -(o.pn1 * B) := by
      rw [hB]
      simp only [dot, place, east, north, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, cos_zero, sin_zero]
      field_simp
      linear_combination (-o.pn1 * o.cw - Y * o.sw * o.cg) * sin_sq_add_cos_sq (nsperCentre o)
    rw [h3, h0] at h2
    have : r * dot (place lam phi - nsperEye o) (o.cw • place 0 (nsperCentre o) -
      o.sw • (o.sg • east + o.cg • north (nsperCentre o))) = 0 := by rw [h2]; ring
    exact (mul_eq_zero.mp this).resolve_left hs.ne'
  rw [← hB] at ok
  refine ⟨o.cw * (1 / B) * r, ?_⟩
  have h2 := h (o.cw * (1 / B))
  rw [← nsperEye, smul_smul] at h2
  rw [h2, ← ok.1, ← ok.2, nsperEye]
  have e : 1 + o.pn1 - o.cw * (1 / B) * o.pn1 = 1 + (Y * o.cg + X * o.sg) * (1 / B) * o.sw := by
    have : o.pn1 * B = (Y * o.cg + X * o.sg) * o.sw + o.pn1 * o.cw := by rw [hB]; field_simp
    field_simp; linarith
  simp only [place, east, north, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination cos (nsperCentre o) * cos 0 * e + sin (nsperCentre o) * o.cw * (1 / B) * Y * hc
  · linear_combination cos (nsperCentre o) * sin 0 * e - o.cw * (1 / B) * X * hc
  · linear_combination sin (nsperCentre o) * e - cos (nsperCentre o) * o.cw * (1 / B) * Y * hc

/-! ## What `build` gives -/

theorem x3_near_pole {phi0 : ℝ} (hp : |phi0| ≤ π / 2) {e : ℝ} (h : |(|phi0|) - π / 2| ≤ e) :
    (phi0 < 0 → |phi0 + π / 2| ≤ e ∧ |-(π / 2) - phi0| ≤ e) ∧ (¬ phi0 < 0 → |phi0 - π / 2| ≤ e ∧ |π / 2 - phi0| ≤ e) := by
  have hb := abs_le.mp hp
  constructor
  · intro hs
    rw [abs_of_neg hs] at h
    have e1 : phi0 + π / 2 = -(-phi0 - π / 2) := by ring
    constructor
    · rwa [e1, abs_neg]
    · rwa [show -(π / 2) - phi0 = -phi0 - π / 2 by ring]
  · intro hs
    rw [abs_of_nonneg (not_lt.mp hs)] at h
    exact ⟨h, by rwa [abs_sub_comm]⟩

/-- `+proj=gnom` on a sphere: the step built holds constants for which the theorems above are true, around a centre that
is `lat_0` to `1e-10` radian. -/
theorem x3_gnom_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es = 0)
    (hp : |frame.phi0| ≤ π / 2) : ∃ o : gnom.Gnom ℝ,
      gnom.build "gnom" params frame = .ok (some (Gen.engine.classic_step frame o.toKernel)) ∧ GnomStored o ∧
        |gnomCentre o - frame.phi0| ≤ 1.0e-10 := by
  have z : Gen.ellipsoid.Ellipsoid.es' frame.earth = (0 : ℝ) := hes
  have e0 : |frame.phi0 - frame.phi0| ≤ (1.0e-10 : ℝ) := by rw [sub_self, abs_zero]; norm_num
  unfold gnom.build gnom.EPS10
  simp only [ne_eq, not_true_eq_false, ite_false, pure, Except.pure]
  num_goal
  simp only [z, ite_true]
  refine ⟨_, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  unfold gnomCentre
  simp only
  by_cases c1 : |(|frame.phi0|) - π / 2| < 1.0e-10
  · have n := x3_near_pole hp c1.le
    by_cases c2 : frame.phi0 < 0
    · simp only [c1, c2, ite_true]; exact (n.1 c2).2
    · simp only [c1, c2, ite_true, ite_false]; exact (n.2 c2).2
  · by_cases c2 : |frame.phi0| < 1.0e-10
    · simp only [c1, c2, ite_true, ite_false]; rw [zero_sub, abs_neg]; exact c2.le
    · simp only [c1, c2, ite_false]; exact e0

/-- `+proj=ortho`, ellipsoid or sphere: the same. -/
theorem x3_ortho_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (h0 : 0 ≤ frame.earth.es) (h1 : frame.earth.es < 1) (hp : |frame.phi0| ≤ π / 2)
    (hb : ortho.build params frame = .ok step) : ∃ o : ortho.Ortho ℝ,
      step = Gen.engine.classic_step frame o.toKernel ∧ OrthoStored o ∧ orthoEs o = frame.earth.es ∧
        o.k0 = frame.k0 ∧ |orthoCentre o - frame.phi0| ≤ 1.0e-10 := by
  have e0 : |frame.phi0 - frame.phi0| ≤ (1.0e-10 : ℝ) := by rw [sub_self, abs_zero]; norm_num
  unfold ortho.build ortho.EPS10 at hb
  cases ha : Gen.engine.Params.radians (α := ℝ) params "alpha" with
  | error e => rw [ha] at hb; cases hb
  | ok alpha =>
    rw [ha] at hb
    simp only [Gen.ellipsoid.Ellipsoid.es'] at hb
    num_at hb
    simp only [Except.ok.injEq] at hb
    refine ⟨_, hb.symm, ⟨rfl, rfl, ?_, h0, h1, ?_, ?_, sin_sq_add_cos_sq _⟩, ?_, rfl, ?_⟩
    · intro h
      simp only at h ⊢
      rw [ite_eq_left h, show frame.earth.es * sin frame.phi0 * sin frame.phi0 = frame.earth.es * sin frame.phi0 ^ 2 by ring]
    · intro h
      simp only at h ⊢
      by_cases c1 : |(|frame.phi0|) - π / 2| ≤ 1.0e-10
      · by_cases c2 : frame.phi0 < 0
        · simp [c1, c2] at h
        · exact ((x3_near_pole hp c1).2 c2).1
      · by_cases c2 : 1.0e-10 < |frame.phi0| <;> simp [c1, c2] at h
    · intro h
      simp only at h ⊢
      by_cases c1 : |(|frame.phi0|) - π / 2| ≤ 1.0e-10
      · by_cases c2 : frame.phi0 < 0
        · exact ((x3_near_pole hp c1).1 c2).1
        · simp [c1, c2] at h
      · by_cases c2 : 1.0e-10 < |frame.phi0| <;> simp [c1, c2] at h
    · unfold orthoEs
      simp only
      split
      · rfl
      · rename_i h; simp at h; linarith
    · unfold orthoCentre
      simp only
      split
      · exact e0
      · by_cases c1 : |(|frame.phi0|) - π / 2| ≤ 1.0e-10
        · have n := x3_near_pole hp c1
          by_cases c2 : frame.phi0 < 0
          · simp only [c1, c2, ite_true]; exact (n.1 c2).2
          · simp only [c1, c2, ite_true, ite_false]; exact (n.2 c2).2
        · by_cases c2 : 1.0e-10 < |frame.phi0|
          · simp only [c1, c2, ite_true, ite_false]; exact e0
          · simp only [c1, c2, ite_false]; rw [zero_sub, abs_neg]; exact not_lt.mp c2

/-- `finish`, for `+proj=nsper` without `+ellipsoidal` and `+proj=tpers`: accepted exactly for a height above zero and at
most `1e10` radii, and the step built holds constants for which the theorems above are true. -/
theorem x3_nsper_finish (frame : Gen.engine.Frame ℝ) (height : ℝ) (tilt : Bool) (cg sg cw sw : ℝ)
    (hp : |frame.phi0| ≤ π / 2) (step : Gen.engine.Step ℝ)
    (hb : nsper.finish frame height tilt cg sg cw sw = .ok step) : ∃ o : nsper.NsPer ℝ,
      step = Gen.engine.classic_step frame o.toKernel ∧ NsperStored o ∧ o.pn1 = height / frame.earth.a ∧
        o.tilt = tilt ∧ o.cg = cg ∧ o.sg = sg ∧ o.cw = cw ∧ o.sw = sw ∧ |nsperCentre o - frame.phi0| ≤ 1.0e-10 := by
  have e0 : |frame.phi0 - frame.phi0| ≤ (1.0e-10 : ℝ) := by rw [sub_self, abs_zero]; norm_num
  unfold nsper.finish nsper.EPS10 at hb
  simp only [Gen.ellipsoid.Ellipsoid.a'] at hb
  num_at hb
  split at hb
  · cases hb
  rename_i hh
  have hh' := not_le.mp (not_or.mp hh).1
  simp only [Except.ok.injEq] at hb
  refine ⟨_, hb.symm, ⟨hh', rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro h
    simp only at h ⊢
    simp only [h, ite_true, and_self]
  · unfold nsperCentre
    simp only
    by_cases c1 : |(|frame.phi0|) - π / 2| < 1.0e-10
    · have n := x3_near_pole hp c1.le
      by_cases c2 : frame.phi0 < 0
      · simp only [c1, c2, ite_true]; exact (n.1 c2).2
      · simp only [c1, c2, ite_true, ite_false]; exact (n.2 c2).2
    · by_cases c2 : |frame.phi0| < 1.0e-10
      · simp only [c1, c2, ite_true, ite_false]; rw [zero_sub, abs_neg]; exact c2.le
      · simp only [c1, c2, ite_false]; exact e0

end

end ProjModel.X3View
