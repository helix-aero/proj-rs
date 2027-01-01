import ProjProofs.Reals
import ProjProofs.LemmasA
import ProjModel.Gen.projections.airocean.s00
import ProjModel.Gen.projections.bipc.s01
import ProjModel.Gen.projections.interrupt.s02
import ProjModel.Gen.projections.interrupted.s01
import ProjModel.Gen.projections.polyhedral.s00
import ProjModel.Gen.projections.robin.s00
import ProjModel.Gen.projections.som.s01
import ProjModel.Gen.projections.sphere_ops.s00
import ProjModel.Gen.projections.sphere2.s00
import ProjModel.Gen.projections.col_urban.s01
import ProjModel.Gen.projections.col_urban.s02

/-! # Small pieces of the kernels, in the words of mathematics -/

namespace ProjModel.Gen.projections
open Real ProjModel.LotA

/-- The slope that the inverse of `robin` divides by is the derivative of the polynomial it solves. -/
theorem q6_robin_slope (c : robin.Coefs ℝ) (z : ℝ) : HasDerivAt (robin.poly c) (robin.slope c z) z := by
  have h : robin.poly c = fun z => c.c0 + z * (c.c1 + z * (c.c2 + z * c.c3)) := rfl
  have h1 : robin.slope c z = c.c1 + 2.0 * z * c.c2 + z * z * 3.0 * c.c3 := rfl
  rw [h, h1]
  have d := hasDerivAt_id' z
  have := (d.mul ((d.mul ((d.mul_const c.c3).const_add c.c2)).const_add c.c1)).const_add c.c0
  convert this using 1
  simp only [Pi.mul_apply]
  rw [lit2, lit3]; ring

/-- The other cone of `bipc` is the other one, and the other of the other is the first. -/
theorem q6_bipc_other (c : bipc.Cone) :
    bipc.Cone.other (α := ℝ) c ≠ c ∧ bipc.Cone.other (α := ℝ) (bipc.Cone.other (α := ℝ) c) = c := by
  cases c <;> simp [bipc.Cone.other]

/-- An inverse of `bipc` is refused only when neither of the two cones draws a point where it was asked, and an answer
is drawn there, within 1e-7 of the radius. -/
theorem q6_bipc_inverse (b : bipc.Bipc) (x y : ℝ) (hn : b.noskew = false) :
    (∀ r, bipc.Bipc.inverse b x y = .ok r → ∃ p, bipc.Bipc.forward b r.1 r.2 = .ok p ∧
      √((p.1 - x) ^ 2 + (p.2 - y) ^ 2) ≤ 1 / 10 ^ 7) ∧
    (∀ e, bipc.Bipc.inverse b x y = .error e → ∀ c : bipc.Cone, ∃ e',
      bipc.Bipc.checked b (bipc.Cone.unroll c x y) (x, y) = .error e') := by
  have chk : ∀ (o : Except engine.TransformError (ℝ × ℝ)) (r : ℝ × ℝ), bipc.Bipc.checked b o (x, y) = .ok r →
      ∃ p, bipc.Bipc.forward b r.1 r.2 = .ok p ∧ √((p.1 - x) ^ 2 + (p.2 - y) ^ 2) ≤ 1 / 10 ^ 7 := by
    intro o r h
    unfold bipc.Bipc.checked at h
    cases o with
    | error e => cases h
    | ok v =>
      dsimp only [bind, Except.bind] at h
      cases hf : bipc.Bipc.forward b v.1 v.2 with
      | error e => rw [hf] at h; cases h
      | ok p =>
        rw [hf] at h
        dsimp only at h
        split at h
        · next hd =>
          cases h
          refine ⟨p, hf, ?_⟩
          have : (bipc.SAME_POINT : ℝ) = 1 / 10 ^ 7 := by show (1.0e-7 : ℝ) = _; norm_num
          rw [this] at hd; exact hd
        · cases h
  have hi : bipc.Bipc.inverse b x y =
      (match bipc.Bipc.checked b (bipc.Cone.unroll (if x < (0.0 : ℝ) then .B else .A) x y) (x, y) with
        | .ok place => .ok place
        | .error _ => bipc.Bipc.checked b
            (bipc.Cone.unroll (bipc.Cone.other (α := ℝ) (if x < (0.0 : ℝ) then .B else .A)) x y) (x, y)) := by
    unfold bipc.Bipc.inverse
    rw [hn, ite_eq_right (by simp)]
    dsimp only
    generalize bipc.Bipc.checked b (bipc.Cone.unroll (if x < (0.0 : ℝ) then .B else .A) x y) (x, y) = v
    cases v <;> rfl
  rw [hi]
  generalize (if x < (0.0 : ℝ) then bipc.Cone.B else bipc.Cone.A) = near
  cases h1 : bipc.Bipc.checked b (bipc.Cone.unroll near x y) (x, y) with
  | ok v => exact ⟨fun r h => by cases h; exact chk _ _ h1, fun e h => by cases h⟩
  | error e1 =>
    refine ⟨fun r h => chk _ _ h, fun e h c => ?_⟩
    dsimp only at h
    cases near <;> cases c <;> first | exact ⟨_, h1⟩ | exact ⟨_, h⟩

/-- `imoll` and `imoll_o` draw every point, whatever its longitude: they never refuse one. -/
theorem q6_imoll_total (s : interrupt.Imoll ℝ) (t : interrupt.ImollO ℝ) (lam phi : ℝ) :
    (∃ p, interrupt.Imoll.forward s lam phi = .ok p) ∧ ∃ p, interrupt.ImollO.forward t lam phi = .ok p :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- `deg` turns degrees into radians to within 3e-18 of a radian for each degree. -/
theorem q6_interrupt_deg (v : ℝ) : |interrupt.deg v - v * (π / 180)| ≤ |v| * (3 / 10 ^ 18) := by
  have h : interrupt.deg v = v * 0.017453292519943296 := rfl
  rw [h, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- `som` never divides by the cosine of an orbit that crosses the pole, and its two bounds of the orbit are one turn
apart; on a sphere the terms of the flattening are all zero. -/
theorem q6_som_new (alf p22 rlm : ℝ) (fr : engine.Frame ℝ) :
    let s := som.Som.new alf p22 rlm fr
    s.ca ≠ 0 ∧ |s.ca - cos alf| ≤ 2 / 10 ^ 9 ∧ s.sa = sin alf ∧ s.p22 = p22 ∧ s.rlm = rlm ∧
    s.rlm2 = rlm + som.TWOPI ∧ s.xj = fr.earth.one_es ^ 3 ∧
    (fr.earth.es' = 0 → fr.earth.one_es = 1 → s.q = 0 ∧ s.t = 0 ∧ s.u = 0 ∧ s.w = 0 ∧ s.xj = 1) := by
  intro s
  have e9 : (1.0e-9 : ℝ) = 1 / 10 ^ 9 := by norm_num
  have one : (1.0 : ℝ) = 1 := lit1
  have two : (2.0 : ℝ) = 2 := lit2
  have hc : s.ca = if |cos alf| < (1.0e-9 : ℝ) then (1.0e-9 : ℝ) else cos alf := by
    show (som.Som.new alf p22 rlm fr).ca = _
    unfold som.Som.new
    by_cases h : |cos alf| < (1.0e-9 : ℝ)
    · rw [ite_eq_left h, ite_eq_left (show Num.abs (Num.cos alf) < (1.0e-9 : ℝ) from h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ Num.abs (Num.cos alf) < (1.0e-9 : ℝ) from h)]; rfl
  have fields : s.sa = sin alf ∧ s.p22 = p22 ∧ s.rlm = rlm ∧ s.rlm2 = rlm + som.TWOPI ∧
      s.xj = fr.earth.one_es * fr.earth.one_es * fr.earth.one_es ∧
      s.q = fr.earth.es' * sin alf * sin alf * (1.0 / fr.earth.one_es) ∧
      s.t = fr.earth.es' * sin alf * sin alf * (2.0 - fr.earth.es') * (1.0 / fr.earth.one_es) * (1.0 / fr.earth.one_es) ∧
      s.u = fr.earth.es' * s.ca * s.ca * (1.0 / fr.earth.one_es) ∧
      s.w = (1.0 - fr.earth.es' * s.ca * s.ca) * (1.0 / fr.earth.one_es) *
        ((1.0 - fr.earth.es' * s.ca * s.ca) * (1.0 / fr.earth.one_es)) - 1.0 := by
    rw [hc]
    show _ = _ ∧ _
    unfold s som.Som.new
    by_cases h : |cos alf| < (1.0e-9 : ℝ)
    · rw [ite_eq_left h, ite_eq_left (show Num.abs (Num.cos alf) < (1.0e-9 : ℝ) from h)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right h, ite_eq_right (show ¬ Num.abs (Num.cos alf) < (1.0e-9 : ℝ) from h)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fields
  refine ⟨?_, ?_, f1, f2, f3, f4, by rw [f5]; ring, fun h0 h1 => ?_⟩
  · rw [hc]
    split
    · rw [e9]; norm_num
    · next h => intro h0; rw [h0, abs_zero, e9] at h; norm_num at h
  · rw [hc]
    split
    · next h =>
      have := abs_lt.1 h
      rw [e9] at this ⊢
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · rw [sub_self, abs_zero]; norm_num
  · rw [f6, f7, f8, f9, f5, h0, h1, one]
    norm_num

/-- `Som::place` refuses exactly the points whose latitude on the oblique sphere has a sine beyond 1.00000000000001. -/
theorem q6_som_place (s : som.Som ℝ) (phi lamt lamdp : ℝ) :
    (∃ e, som.Som.place s phi lamt lamdp = .error e) ↔
      1.00000000000001 < |(s.one_es * s.ca * sin phi - s.sa * cos phi * sin lamt) / √(1 - s.es * sin phi * sin phi)| := by
  unfold som.Som.place
  dsimp only [num_sin, num_cos, num_sqrt]
  have one : (1.0 : ℝ) = 1 := lit1
  rw [show ((1.0 : ℝ) - s.es * sin phi * sin phi) = 1 - s.es * sin phi * sin phi by rw [one]]
  constructor
  · rintro ⟨e, h⟩
    by_contra hn
    rw [aasin_ok (not_lt.1 hn)] at h
    cases h
  · intro h
    rw [aasin_error h]
    exact ⟨_, rfl⟩

/-- `airocean +orient=horizontal` turns the map by a quarter turn, and the second matrix takes it back exactly. -/
theorem q6_airocean_turn (v : airocean.Xyz ℝ) :
    airocean.apply airocean.HORIZONTAL_INV (airocean.apply airocean.HORIZONTAL v) = v ∧
    airocean.apply airocean.HORIZONTAL (airocean.apply airocean.HORIZONTAL_INV v) = v ∧
    airocean.dot v v = v.x ^ 2 + v.y ^ 2 + v.z ^ 2 := by
  have h2 : ∀ w : airocean.Xyz ℝ, airocean.apply airocean.HORIZONTAL_INV w = ⟨w.y, -w.x + 5.78304223331047, w.z⟩ := by
    intro w
    show (⟨(0.0 : ℝ) * w.x + (1.0 : ℝ) * w.y + (0.0 : ℝ) * w.z + (0.0 : ℝ),
      (-1.0 : ℝ) * w.x + (-0.0) * w.y + (-0.0) * w.z + 5.78304223331047,
      (0.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (1.0 : ℝ) * w.z + (0.0 : ℝ)⟩ : airocean.Xyz ℝ) = _
    rw [airocean.Xyz.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> rw [lit0, lit1] <;> ring
  have h3 : ∀ w : airocean.Xyz ℝ, airocean.apply airocean.HORIZONTAL w = ⟨-w.y + 5.78304223331047, w.x, w.z⟩ := by
    intro w
    show (⟨(0.0 : ℝ) * w.x + (-1.0) * w.y + (0.0 : ℝ) * w.z + 5.78304223331047,
      (1.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (0.0 : ℝ) * w.z + (0.0 : ℝ),
      (0.0 : ℝ) * w.x + (0.0 : ℝ) * w.y + (1.0 : ℝ) * w.z + (0.0 : ℝ)⟩ : airocean.Xyz ℝ) = _
    rw [airocean.Xyz.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> rw [lit0, lit1] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, h2]; dsimp only
    rw [show -(-v.y + 5.78304223331047) + 5.78304223331047 = v.y by ring]
  · rw [h2, h3]; dsimp only
    rw [show -(-v.x + 5.78304223331047) + 5.78304223331047 = v.x by ring]
  · show v.x * v.x + v.y * v.y + v.z * v.z = _
    ring

/-- The scale of `eqearth` is half the root of three: the sine of 60 degrees. -/
theorem q6_equal_earth_m : (sphere_ops.equal_earth_m : ℝ) = sin (π / 3) := by
  rw [sin_pi_div_three]
  show √(3.0 : ℝ) / 2.0 = _
  rw [lit3, lit2]

/-- The latitude that sets the dodecahedron upright has the tangent `(3 + √5) / 4`, to 28 digits. -/
theorem q6_dodeca_orient :
    ∃ t : ℝ, (polyhedral.dodeca_orient_lat : ℝ) = arctan t * (180 / π) ∧ |t - (3 + √5) / 4| ≤ 1 / 10 ^ 28 := by
  refine ⟨(1.0 + 2.0 * 0.809016994374947424102293417183) / 2.0, ?_, ?_⟩
  · show arctan _ * ((180.0 : ℝ) / π) = _
    rw [show (180.0 : ℝ) = 180 by norm_num]
  · have h1 : √5 ≤ 2.236067977499789696409173668732 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : 2.236067977499789696409173668731 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- The base of an interrupted projection sees plain angles: a latitude of the globe and a longitude under 10 radians
reach it as they are, whatever the origin, the units and the meridian of the caller. The ellipsoid and the scale are
kept. -/
theorem q6_child_frame (fr : engine.Frame ℝ) (lam phi : ℝ) (hl : |lam| ≤ 10) (hp : |phi| ≤ π / 2) :
    engine.prepare_forward (interrupted.child_frame fr) lam phi = .ok (lam, phi) ∧
    (interrupted.child_frame fr).earth = fr.earth ∧ (interrupted.child_frame fr).k0 = fr.k0 := by
  refine ⟨?_, rfl, rfl⟩
  have zero : (0.0 : ℝ) = 0 := lit0
  have g : engine.latitude_gate phi = .ok phi := by
    unfold engine.latitude_gate
    rw [ite_eq_left (by rw [fracPi2_real]; exact hp)]; rfl
  have ge : (interrupted.child_frame fr).geoc = false := rfl
  have fg : (interrupted.child_frame fr).from_greenwich = 0 := zero
  have l0 : (interrupted.child_frame fr).lam0 = 0 := zero
  unfold engine.prepare_forward
  rw [ite_eq_right (by simp)]
  split
  · rfl
  · rw [g]
    simp only [ge, fg, l0, sub_zero]
    split
    · simp only [bind, Except.bind, pure, Except.pure, ite_false, reduceCtorEq]
      rw [ite_eq_right (show ¬ (Num.abs lam > (10.0 : ℝ)) from
        not_lt.2 (by rw [show (10.0 : ℝ) = 10 by norm_num]; exact hl))]
      rfl
    · rfl

end ProjModel.Gen.projections
