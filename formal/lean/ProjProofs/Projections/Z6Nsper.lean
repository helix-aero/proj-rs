import ProjProofs.Projections.X3Eye
import ProjProofs.Projections.PaPerspective
import ProjProofs.Core.X3Bowring
import ProjProofs.Core.Ellipsoid
import ProjProofs.Core.Z2WrapFrame

/-! # `nsper +ellipsoidal`, there and back, for every longitude -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.X3Eye

open Real LemmasB ProjModel.Gen.projections

/-- The square of the distance between two points of space. -/
def apart (p q : V) : ℝ := (q.1 - p.1) ^ 2 + (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2

private theorem cauchy (a1 a2 a3 b1 b2 b3 : ℝ) :
    (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]

/-- No place of a height is above the horizontal plane of another place of the same height, down to `a (1 - es)` under the ellipsoid. -/
theorem z6_same_height (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi lam' phi' z : ℝ)
    (hz : -(e.a * (1 - e.es)) ≤ z) : rise lam phi (above e lam' phi' z) (above e lam phi z) ≤ 0 := by
  have v2 := sq_sqrt (x3_e_w h0 h1 phi).le
  have v0 := sqrt_pos.mpr (x3_e_w h0 h1 phi)
  have w2 := sq_sqrt (x3_e_w h0 h1 phi').le
  have w0 := sqrt_pos.mpr (x3_e_w h0 h1 phi')
  rw [x3_e_above, x3_e_above]
  unfold rise
  simp only
  obtain ⟨C, hC⟩ : ∃ C, C = cos lam' * cos lam + sin lam' * sin lam := ⟨_, rfl⟩
  have C1 : C ^ 2 ≤ 1 := by rw [hC, ← cos_sub]; exact cos_sq_le_one _
  have l1 := sin_sq_add_cos_sq lam
  have p1 := sin_sq_add_cos_sq phi
  have p2 := sin_sq_add_cos_sq phi'
  generalize √(1 - e.es * sin phi ^ 2) = v at *
  generalize √(1 - e.es * sin phi' ^ 2) = w at *
  generalize sin phi = s at *
  generalize cos phi = c at *
  generalize sin phi' = s' at *
  generalize cos phi' = c' at *
  generalize e.es = E at *
  generalize e.a = a at *
  have hE : 0 < 1 - E := by linarith
  have w1 : w ≤ 1 := by nlinarith [mul_nonneg h0 (sq_nonneg s')]
  have v1 : 1 - E ≤ v := by
    have : (1 - E) ^ 2 ≤ v ^ 2 := by rw [v2]; nlinarith [mul_nonneg h0 (sq_nonneg c)]
    exact le_of_sq_le_sq this v0.le
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / w - (1 - E) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (1 - E) / w - (1 - E) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB, sub_nonneg, le_div_iff₀ w0]; nlinarith
  have A0 : 0 ≤ A := by
    have : B ≤ A := by rw [hA, hB]; gcongr; linarith
    linarith
  have t1 : A * c' ^ 2 + B * s' ^ 2 = w - (1 - E) := by
    have : w * (A * c' ^ 2 + B * s' ^ 2) = w * (w - (1 - E)) := by
      rw [hA, hB]; field_simp; linear_combination (1 - w * (1 - E)) * p2 - w2
    exact mul_left_cancel₀ w0.ne' this
  have t2 : A * c ^ 2 + B * s ^ 2 = v ^ 2 / w - (1 - E) := by
    rw [hA, hB, v2]; field_simp; linear_combination (1 - w * (1 - E)) * p1
  have T : A * (c * c' * C) + B * (s * s') ≤ v - (1 - E) := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have c1 : (A * (c * c' * C) + B * (s * s')) ^ 2 ≤ (A * c ^ 2 + B * s ^ 2) * (A * c' ^ 2 + B * s' ^ 2) := by
      have : (A * c ^ 2 + B * s ^ 2) * (A * c' ^ 2 + B * s' ^ 2) - (A * (c * c' * C) + B * (s * s')) ^ 2 =
          (A * (c * c')) ^ 2 * (1 - C ^ 2) + A * B * ((c * s' * C - c' * s) ^ 2 + (c * s') ^ 2 * (1 - C ^ 2)) := by ring
      have q := sub_nonneg.mpr C1
      have : 0 ≤ (A * (c * c')) ^ 2 * (1 - C ^ 2) + A * B * ((c * s' * C - c' * s) ^ 2 + (c * s') ^ 2 * (1 - C ^ 2)) := by positivity
      linarith
    refine c1.trans ?_
    rw [t1, t2]
    have : (v - (1 - E)) ^ 2 - (v ^ 2 / w - (1 - E)) * (w - (1 - E)) = (1 - E) * (v - w) ^ 2 / w := by field_simp; ring
    have : 0 ≤ (1 - E) * (v - w) ^ 2 / w := by positivity
    linarith
  have K1 : c * c' * C + s * s' ≤ 1 := by
    nlinarith [sq_nonneg (c * s' * C - c' * s), sq_nonneg (c * c' * C + s * s' - 1), mul_nonneg (sq_nonneg (c * s')) (sub_nonneg.mpr C1),
      mul_nonneg (sq_nonneg (c * c')) (sub_nonneg.mpr C1)]
  have key : c * cos lam * ((a / w + z) * c' * cos lam' - (a / v + z) * c * cos lam) +
      c * sin lam * ((a / w + z) * c' * sin lam' - (a / v + z) * c * sin lam) +
      s * ((a / w * (1 - E) + z) * s' - (a / v * (1 - E) + z) * s) =
      a * ((A * (c * c' * C) + B * (s * s')) - (v - (1 - E))) - (a * (1 - E) + z) * (1 - (c * c' * C + s * s')) := by
    have r : a / v * (c ^ 2 + (1 - E) * s ^ 2) = a * v := by
      rw [show c ^ 2 + (1 - E) * s ^ 2 = v ^ 2 by rw [v2]; linear_combination p1]; field_simp
    rw [hA, hB, hC]
    linear_combination (-(a / v + z) * c ^ 2) * l1 - r - z * p1
  rw [key]
  have := mul_nonneg ha.le (sub_nonneg.mpr T)
  have := mul_nonneg (by linarith : 0 ≤ a * (1 - E) + z) (sub_nonneg.mpr K1)
  linarith

/-- Two verticals make a cosine of at most 1. -/
private theorem verticals (lam phi lam' phi' : ℝ) :
    |cos phi * cos lam * (cos phi' * cos lam') + cos phi * sin lam * (cos phi' * sin lam') + sin phi * sin phi'| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have h := cauchy (cos phi * cos lam) (cos phi * sin lam) (sin phi) (cos phi' * cos lam') (cos phi' * sin lam') (sin phi')
  have u : ∀ a b : ℝ, (cos b * cos a) ^ 2 + (cos b * sin a) ^ 2 + sin b ^ 2 = 1 := fun a b => by
    linear_combination cos b ^ 2 * sin_sq_add_cos_sq a + sin_sq_add_cos_sq b
  rw [u, u, one_mul] at h
  exact h

/-- A place of another height rises above the horizontal plane of a place by the difference of the heights at most. -/
theorem z6_other_height (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h lam' phi' h' : ℝ)
    (hz : -(e.a * (1 - e.es)) ≤ h) : rise lam phi (above e lam' phi' h') (above e lam phi h) ≤ |h' - h| := by
  have s := z6_same_height e ha h0 h1 lam phi lam' phi' h hz
  have v := abs_le.mp (verticals lam phi lam' phi')
  have m : rise lam phi (above e lam' phi' h') (above e lam phi h) = rise lam phi (above e lam' phi' h) (above e lam phi h) +
      (h' - h) * (cos phi * cos lam * (cos phi' * cos lam') + cos phi * sin lam * (cos phi' * sin lam') + sin phi * sin phi') := by
    rw [x3_e_above, x3_e_above, x3_e_above]; unfold rise; simp only; ring
  have : (h' - h) * (cos phi * cos lam * (cos phi' * cos lam') + cos phi * sin lam * (cos phi' * sin lam') + sin phi * sin phi') ≤ |h' - h| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (verticals _ _ _ _)
  linarith

/-- Two places on one line of sight, whose heights differ by `|h' - h|`, and which both see the eye at a height above their horizon of sine `k` or
more, are at most `|h' - h| / k` apart. -/
theorem z6_one_sight (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (lam phi h lam' phi' h' s k : ℝ) (eye : V)
    (hz : -(e.a * (1 - e.es)) ≤ h) (hz' : -(e.a * (1 - e.es)) ≤ h') (k0 : 0 < k)
    (line : above e lam' phi' h' - above e lam phi h = s • (eye - above e lam phi h))
    (s1 : k * √(apart (above e lam phi h) eye) ≤ rise lam phi eye (above e lam phi h))
    (s2 : k * √(apart (above e lam' phi' h') eye) ≤ rise lam' phi' eye (above e lam' phi' h')) :
    √(apart (above e lam phi h) (above e lam' phi' h')) ≤ |h' - h| / k := by
  have o1 := z6_other_height e ha h0 h1 lam phi h lam' phi' h' hz
  have o2 := z6_other_height e ha h0 h1 lam' phi' h' lam phi h hz'
  rw [abs_sub_comm] at o2
  generalize above e lam phi h = p at *
  generalize above e lam' phi' h' = q at *
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨e1, e2, e3⟩ := eye
  simp only [Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at line
  obtain ⟨l1, l2, l3⟩ := line
  rw [le_div_iff₀ k0]
  unfold apart rise at *
  simp only at *
  rcases le_total 0 s with hs | hs
  · have r : √((q1 - p1) ^ 2 + (q2 - p2) ^ 2 + (q3 - p3) ^ 2) = s * √((e1 - p1) ^ 2 + (e2 - p2) ^ 2 + (e3 - p3) ^ 2) := by
      rw [l1, l2, l3, show (s * (e1 - p1)) ^ 2 + (s * (e2 - p2)) ^ 2 + (s * (e3 - p3)) ^ 2 =
        s ^ 2 * ((e1 - p1) ^ 2 + (e2 - p2) ^ 2 + (e3 - p3) ^ 2) by ring, sqrt_mul (sq_nonneg s), sqrt_sq hs]
    rw [r]
    rw [l1, l2, l3] at o1
    have := mul_le_mul_of_nonneg_left s1 hs
    linarith
  · have pos : 0 < 1 - s := by linarith
    have g1 : p1 - q1 = -s / (1 - s) * (e1 - q1) := by field_simp; linear_combination (-1 : ℝ) * l1
    have g2 : p2 - q2 = -s / (1 - s) * (e2 - q2) := by field_simp; linear_combination (-1 : ℝ) * l2
    have g3 : p3 - q3 = -s / (1 - s) * (e3 - q3) := by field_simp; linear_combination (-1 : ℝ) * l3
    have t0 : 0 ≤ -s / (1 - s) := div_nonneg (by linarith) pos.le
    generalize -s / (1 - s) = t at *
    have r : √((q1 - p1) ^ 2 + (q2 - p2) ^ 2 + (q3 - p3) ^ 2) = t * √((e1 - q1) ^ 2 + (e2 - q2) ^ 2 + (e3 - q3) ^ 2) := by
      rw [show (q1 - p1) ^ 2 + (q2 - p2) ^ 2 + (q3 - p3) ^ 2 = (p1 - q1) ^ 2 + (p2 - q2) ^ 2 + (p3 - q3) ^ 2 by ring, g1, g2, g3,
        show (t * (e1 - q1)) ^ 2 + (t * (e2 - q2)) ^ 2 + (t * (e3 - q3)) ^ 2 =
        t ^ 2 * ((e1 - q1) ^ 2 + (e2 - q2) ^ 2 + (e3 - q3) ^ 2) by ring, sqrt_mul (sq_nonneg t), sqrt_sq t0]
    rw [r]
    rw [g1, g2, g3] at o2
    have := mul_le_mul_of_nonneg_left s2 t0
    linarith

/-- Every point that is not inside the ellipsoid, off its axis, is some height `h ≥ 0` above a place. -/
theorem z6_foot (e : Gen.ellipsoid.Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es ≤ 1 / 2) (p : V) (out : ¬ Inside e p)
    (axis : p.1 ≠ 0 ∨ p.2.1 ≠ 0) : ∃ lam phi h, -π < lam ∧ lam ≤ π ∧ |phi| < π / 2 ∧ 0 ≤ h ∧ p = above e lam phi h := by
  obtain ⟨x, y, z⟩ := p
  simp only at axis
  have n0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h; rw [Complex.ext_iff] at h; simp at h; rcases axis with a | a <;> simp_all
  obtain ⟨r, hr⟩ : ∃ r, r = ‖(⟨x, y⟩ : ℂ)‖ := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact norm_pos_iff.mpr n0
  have hx : x = r * cos (Complex.arg ⟨x, y⟩) := by rw [hr, Complex.norm_mul_cos_arg]
  have hy : y = r * sin (Complex.arg ⟨x, y⟩) := by rw [hr, Complex.norm_mul_sin_arg]
  have l1 := Complex.neg_pi_lt_arg (⟨x, y⟩ : ℂ)
  have l2 := Complex.arg_le_pi (⟨x, y⟩ : ℂ)
  generalize Complex.arg ⟨x, y⟩ = lam at *
  have w0 : ∀ t, 0 < √(1 - e.es * sin t ^ 2) := fun t => sqrt_pos.mpr (x3_e_w h0 (by linarith) t)
  have cont : ContinuousOn (fun t : ℝ => r * sin t - z * cos t - e.es * e.a * sin t * cos t / √(1 - e.es * sin t ^ 2)) (Set.Icc (-(π / 2)) (π / 2)) := by
    refine Continuous.continuousOn ?_
    refine ((continuous_const.mul continuous_sin).sub (continuous_const.mul continuous_cos)).sub (Continuous.div (by fun_prop) (by fun_prop) fun t => (w0 t).ne')
  have ivt := intermediate_value_Ioo (by linarith [pi_pos] : -(π / 2) ≤ π / 2) cont
  obtain ⟨phi, hphi, root⟩ := ivt (show (0 : ℝ) ∈ _ by
    simp only [sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, Set.mem_Ioo]
    constructor <;> simp <;> linarith)
  have c0 : 0 < cos phi := cos_pos_of_mem_Ioo hphi
  have w := w0 phi
  have w2 : √(1 - e.es * sin phi ^ 2) ^ 2 = 1 - e.es * sin phi ^ 2 := sq_sqrt (x3_e_w h0 (by linarith) phi).le
  obtain ⟨H, hH⟩ : ∃ H, H = r / cos phi - e.a / √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  have e1 : (e.a / √(1 - e.es * sin phi ^ 2) + H) * cos phi = r := by rw [hH]; field_simp; ring
  have e2 : (e.a / √(1 - e.es * sin phi ^ 2) * (1 - e.es) + H) * sin phi = z := by
    refine mul_right_cancel₀ c0.ne' ?_
    have := root
    simp only at this
    rw [show e.es * e.a * sin phi * cos phi / √(1 - e.es * sin phi ^ 2) = e.es * (e.a / √(1 - e.es * sin phi ^ 2)) * sin phi * cos phi by ring] at this
    linear_combination sin phi * e1 + this
  refine ⟨lam, phi, H, l1, l2, abs_lt.mpr ⟨hphi.1, hphi.2⟩, ?_, ?_⟩
  · by_contra neg
    push_neg at neg
    apply out
    obtain ⟨N, hN⟩ : ∃ N, N = e.a / √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
    have N0 : 0 < N := by rw [hN]; positivity
    have Nw : N ^ 2 * (1 - e.es * sin phi ^ 2) = e.a ^ 2 := by rw [hN, div_pow, w2]; have := x3_e_w h0 (by linarith : e.es < 1) phi; field_simp
    rw [← hN] at e1 e2
    have NH : 0 < N + H := by by_contra q; push_neg at q; linarith [mul_nonpos_of_nonpos_of_nonneg q c0.le]
    have hE : 0 < 1 - e.es := by linarith
    have a1 : (N + H) ^ 2 < N ^ 2 := by nlinarith
    have a2 : (N * (1 - e.es) + H) ^ 2 ≤ (N * (1 - e.es)) ^ 2 := by
      refine sq_le_sq' ?_ (by linarith)
      nlinarith
    unfold Inside
    simp only
    rw [hx, hy, ← e2]
    have b1 : (r * cos lam) ^ 2 + (r * sin lam) ^ 2 = (N + H) ^ 2 * cos phi ^ 2 := by
      rw [← e1]; linear_combination ((N + H) * cos phi) ^ 2 * sin_sq_add_cos_sq lam
    have b2 : ((N * (1 - e.es) + H) * sin phi) ^ 2 / (1 - e.es) ≤ N ^ 2 * (1 - e.es) * sin phi ^ 2 := by
      rw [div_le_iff₀ hE]
      have := mul_le_mul_of_nonneg_right a2 (sq_nonneg (sin phi))
      nlinarith
    have b3 := mul_lt_mul_of_pos_right a1 (pow_pos c0 2)
    have b4 : N ^ 2 * cos phi ^ 2 + N ^ 2 * (1 - e.es) * sin phi ^ 2 = e.a ^ 2 := by
      rw [← Nw]; linear_combination N ^ 2 * sin_sq_add_cos_sq phi
    linarith
  · rw [x3_e_above, e1, e2, ← hx, ← hy]

private theorem earthlike {e : Gen.ellipsoid.Ellipsoid ℝ} (v : e.Valid) (h : e.es ≤ 1 / 100) : X3Bowring.Earthlike e := by
  have f : 1 - e.es = (1 - e.f) ^ 2 := by rw [v.es_f]; ring
  refine ⟨v.a, by rw [v.es]; exact sq_nonneg _, h, ?_, eq_one_div_of_mul_eq_one_left v.ra⟩
  rw [f, sqrt_sq (by linarith [v.f1])]; ring

/-- `nsper +ellipsoidal`, `0 ≤ es ≤ 1/100`, the eye and the place at the height 0 or above, whatever `+lon_0`, `+pm`, `+over` and `+lon_wrap`: the way back
of a drawn place answers the place of a point `q` of the line of sight of the place, at the same height within `1e-7` m, with the height and the time exact.
When `q` is not inside the ellipsoid and is off its axis, the longitude answered is the one of `q`, the latitude is within `es³ h² a / (a + h)³` rad of it, and
if `q` and the place both see the eye at a height above their horizon of sine `k` or more, they are at most `(1e-7 + 4 es³ h² a / (a + h)²) / k` metres apart:
there is no other place to answer. For `k = 0.01` and `h ≤ 10` km, 2 mm on the Earth. -/
theorem z6_perspective_back (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ) (hb : nsper.Perspective.new frame h h0' = .ok o)
    (v : frame.earth.Valid) (small : frame.earth.es ≤ 1 / 100) (hm : frame.to_meter * frame.fr_meter = 1) (hv : frame.vto_meter * frame.vfr_meter = 1)
    (he : 0 ≤ h0' + h) (c d e : Gen.engine.Coord ℝ) (hz : 0 ≤ c.z) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward frame c.x c.y = .ok (lam, phi)) (ok : o.forward c = .ok d) (back : o.inverse d = .ok e) :
    ∃ (q : V) (lam' phi' found s : ℝ), q - above frame.earth lam phi c.z = s • (eyeOf o - above frame.earth lam phi c.z) ∧
      Gen.engine.cartesian_to_geodetic frame.earth q.1 q.2.1 q.2.2 = (lam', phi', found) ∧ |found - c.z| < 1e-7 ∧
      (e.x, e.y) = Gen.engine.finish_angular frame lam' phi' ∧ e.z = c.z ∧ e.t = c.t ∧
      (¬ Inside frame.earth q → (q.1 ≠ 0 ∨ q.2.1 ≠ 0) → ∃ psi hq, q = above frame.earth lam' psi hq ∧ 0 ≤ hq ∧
        |phi' - psi| ≤ frame.earth.es ^ 3 * hq ^ 2 * frame.earth.a / (frame.earth.a + hq) ^ 3 ∧
        ∀ k, 0 < k → 2.0e-6 ≤ cos psi → k * √(apart (above frame.earth lam phi c.z) (eyeOf o)) ≤ rise lam phi (eyeOf o) (above frame.earth lam phi c.z) →
          k * √(apart q (eyeOf o)) ≤ rise lam' psi (eyeOf o) q →
          √(apart (above frame.earth lam phi c.z) q) ≤
            (1e-7 + 4 * frame.earth.es ^ 3 * hq ^ 2 * frame.earth.a / (frame.earth.a + hq) ^ 2) / k) := by
  have E := earthlike v small
  have f1 : frame.earth.es < 1 := by linarith
  obtain ⟨-, fr, -⟩ := x3_perspective_eye frame h h0' o hb
  obtain ⟨-, unit, -, -⟩ := nsper.Perspective.pa_new_unit frame h h0' o hb
  have oh : o.h = h := by
    have hb' := hb
    unfold nsper.Perspective.new at hb'
    num_at hb'
    split at hb'
    · cases hb'
    simp only [Except.ok.injEq] at hb'
    rw [← hb']
  have low := ((x3_perspective_drawn_iff frame h h0' o hb v.a E.es0 f1 (by rw [v.es_f]; ring) he c hz lam phi hp).mp ⟨d, ok⟩).1
  have central := nsper.Perspective.pa_forward_central o unit (by rw [fr]; exact hm) c d lam phi (above frame.earth lam phi c.z).1
    (above frame.earth lam phi c.z).2.1 (above frame.earth lam phi c.z).2.2 (by rw [fr]; exact hp) (by rw [fr]; rfl) ok
  simp only at central
  have zt : frame.vto_meter * d.z - frame.z0 = c.z ∧ d.t = c.t := by
    have ok' := ok
    unfold nsper.Perspective.forward at ok'
    rw [fr] at ok'
    simp only [hp] at ok'
    num_at ok'
    split at ok'
    · cases ok'
    simp only [Except.ok.injEq] at ok'
    rw [← ok']
    exact ⟨by linear_combination (c.z + frame.z0) * hv, rfl⟩
  have ray := nsper.Perspective.pa_inverse_on_ray o d e back
  simp only [fr] at ray central
  rw [zt.1, zt.2] at ray
  obtain ⟨along, lam', phi', found, cart, near, out, ez, -, et⟩ := ray
  obtain ⟨c1, c2, c3⟩ := central (by unfold level at low; rw [oh]; exact low.ne)
  rw [c1, c2, c3] at cart
  generalize o.h / (o.h - (((above frame.earth lam phi c.z).1 - Rs.idx o.origin 0) * o.cos_phi0 +
    ((above frame.earth lam phi c.z).2.2 - Rs.idx o.origin 2) * o.sin_phi0)) = m at *
  obtain ⟨q, hq⟩ : ∃ q : V, q = above frame.earth lam phi c.z + (1 - along * m) • (eyeOf o - above frame.earth lam phi c.z) := ⟨_, rfl⟩
  have q1 : q.1 = Rs.idx o.viewpoint 0 + along * (Rs.idx o.viewpoint 0 + m * ((above frame.earth lam phi c.z).1 - Rs.idx o.viewpoint 0) - Rs.idx o.viewpoint 0) := by
    rw [hq]; simp only [eyeOf, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; ring
  have q2 : q.2.1 = Rs.idx o.viewpoint 1 + along * (Rs.idx o.viewpoint 1 + m * ((above frame.earth lam phi c.z).2.1 - Rs.idx o.viewpoint 1) - Rs.idx o.viewpoint 1) := by
    rw [hq]; simp only [eyeOf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
  have q3 : q.2.2 = Rs.idx o.viewpoint 2 + along * (Rs.idx o.viewpoint 2 + m * ((above frame.earth lam phi c.z).2.2 - Rs.idx o.viewpoint 2) - Rs.idx o.viewpoint 2) := by
    rw [hq]; simp only [eyeOf, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]; ring
  rw [← q1, ← q2, ← q3] at cart
  have line : q - above frame.earth lam phi c.z = (1 - along * m) • (eyeOf o - above frame.earth lam phi c.z) := by rw [hq, add_sub_cancel_left]
  refine ⟨q, lam', phi', found, _, line, cart, near, out, ez, et, fun outside axis => ?_⟩
  obtain ⟨l, psi, H, l1, l2, p1, H0, foot⟩ := z6_foot frame.earth v.a E.es0 (by linarith) q outside axis
  have b := X3Bowring.x3_cart_any_height frame.earth E l psi H l1 l2 p1 (by linarith [v.a])
  simp only at b
  rw [show Gen.engine.geodetic_to_cartesian frame.earth l psi H = q from foot.symm, cart] at b
  obtain ⟨b1, b2, b3⟩ := b
  simp only at b1 b2 b3
  subst b1
  refine ⟨psi, H, foot, H0, b2, fun k k0 away s1 s2 => ?_⟩
  have deep : ∀ t, 0 ≤ t → -(frame.earth.a * (1 - frame.earth.es)) ≤ t := fun t t0 => by nlinarith [v.a]
  rw [foot] at line s2 ⊢
  refine (z6_one_sight frame.earth v.a E.es0 f1 lam phi c.z lam' psi H _ k (eyeOf o) (deep _ hz) (deep _ H0) k0 line s1 s2).trans ?_
  gcongr
  have b3 := b3 away
  have t := abs_sub_le H found c.z
  rw [abs_sub_comm H found] at t
  linarith

end ProjModel.X3Eye
