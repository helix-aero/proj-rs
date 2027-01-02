import ProjProofs.Projections.Z6NsperD

/-! # `nsper +ellipsoidal`, there and back: the answer, and how far it is -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.X3Eye

open Real LemmasB X3Bowring ProjModel.Gen.projections

private theorem earthlike {e : Gen.ellipsoid.Ellipsoid ℝ} (v : e.Valid) (h : e.es ≤ 1 / 100) : Earthlike e := by
  have f : 1 - e.es = (1 - e.f) ^ 2 := by rw [v.es_f]; ring
  refine ⟨v.a, by rw [v.es]; exact sq_nonneg _, h, ?_, eq_one_div_of_mul_eq_one_left v.ra⟩
  rw [f, sqrt_sq (by linarith [v.f1])]; ring

/-- What the constructor keeps. -/
theorem z6_kept (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ) (hb : nsper.Perspective.new frame h h0' = .ok o) :
    o.h = h ∧ o.eye_height = h0' + h := by
  unfold nsper.Perspective.new at hb
  num_at hb
  split at hb
  · cases hb
  simp only [Except.ok.injEq] at hb
  rw [← hb]
  exact ⟨rfl, rfl⟩

/-- The line of sight, as a vector of space. -/
noncomputable def rayOf (o : nsper.Perspective ℝ) (d : Gen.engine.Coord ℝ) : V := (Rs.idx (o.ray d) 0, Rs.idx (o.ray d) 1, Rs.idx (o.ray d) 2)

theorem z6_dot (v : Array ℝ) : nsper.dot v v = size (Rs.idx v 0, Rs.idx v 1, Rs.idx v 2) := by
  unfold nsper.dot size
  num_goal
  ring

theorem z6_b {e : Gen.ellipsoid.Ellipsoid ℝ} (hs : Earthlike e) (z : ℝ) : e.b + z = e.a * √(1 - e.es) + z := by
  have : e.b = e.a * (1 - e.f) := by unfold Gen.ellipsoid.Ellipsoid.b; num_goal
  rw [this, hs.f]; ring

/-- What the forward draws and what the inverse then follows: the height and the time are kept, and the line of sight goes through the place. -/
theorem z6_drawn (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ) (hb : nsper.Perspective.new frame h h0' = .ok o)
    (hs : Earthlike frame.earth) (hf : (1 - frame.earth.f) ^ 2 = 1 - frame.earth.es) (hm : frame.to_meter * frame.fr_meter = 1)
    (hv : frame.vto_meter * frame.vfr_meter = 1) (he : 0 ≤ h0' + h) (c d : Gen.engine.Coord ℝ) (hz : 0 ≤ c.z) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward frame c.x c.y = .ok (lam, phi)) (ok : o.forward c = .ok d) :
    frame.vto_meter * d.z - frame.z0 = c.z ∧ d.t = c.t ∧ ∃ m : ℝ, 0 < m ∧ rayOf o d = m • (above frame.earth lam phi c.z - eyeOf o) := by
  have f1 : frame.earth.es < 1 := by linarith [hs.es1]
  obtain ⟨h0, fr, -⟩ := x3_perspective_eye frame h h0' o hb
  obtain ⟨-, unit, -, -⟩ := nsper.Perspective.pa_new_unit frame h h0' o hb
  have oh := (z6_kept frame h h0' o hb).1
  have low := ((x3_perspective_drawn_iff frame h h0' o hb hs.a hs.es0 f1 hf he c hz lam phi hp).mp ⟨d, ok⟩).1
  have central := nsper.Perspective.pa_forward_central o unit (by rw [fr]; exact hm) c d lam phi (above frame.earth lam phi c.z).1
    (above frame.earth lam phi c.z).2.1 (above frame.earth lam phi c.z).2.2 (by rw [fr]; exact hp) (by rw [fr]; rfl) ok
  simp only at central
  have low' : ((above frame.earth lam phi c.z).1 - Rs.idx o.origin 0) * o.cos_phi0 +
      ((above frame.earth lam phi c.z).2.2 - Rs.idx o.origin 2) * o.sin_phi0 < o.h := by
    unfold level at low; rw [oh]; exact low
  obtain ⟨c1, c2, c3⟩ := central low'.ne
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
  have oh0 : 0 < o.h := by rw [oh]; exact h0
  refine ⟨zt.1, zt.2, _, div_pos oh0 (sub_pos.mpr low'), ?_⟩
  have r0 : Rs.idx (o.ray d) 0 = _ - Rs.idx o.viewpoint 0 := rfl
  have r1 : Rs.idx (o.ray d) 1 = _ - Rs.idx o.viewpoint 1 := rfl
  have r2 : Rs.idx (o.ray d) 2 = _ - Rs.idx o.viewpoint 2 := rfl
  unfold rayOf eyeOf
  rw [r0, r1, r2, c1, c2, c3]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring

/-- `nsper +ellipsoidal`, `0 ≤ es ≤ 1/100`, the eye and the place at the height 0 or above, whatever `+lon_0`, `+pm`, `+over` and `+lon_wrap`: a place
that has the eye at a height above its horizon of sine more than `k`, with `k ≥ 2 es`, is drawn, and the way back always answers. The height and the
time answered are exact, and the place answered is at most `7 / 2 slack / k` metres from the one given, where `slack` is `1e-7 + 1.1e-12 (a + z) + 5
es³ z² a / (a + z)²`. On the Earth, for `k = 0.0134` (the eye `0.77°` above the horizon): 2 mm on the ground, 9 mm at 10 km. The semi-major axis is 1
m or more, and it is at most `7e18` m with the height of the eye added. -/
theorem z6_perspective_answers (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ) (hb : nsper.Perspective.new frame h h0' = .ok o)
    (v : frame.earth.Valid) (small : frame.earth.es ≤ 1 / 100) (hm : frame.to_meter * frame.fr_meter = 1) (hv : frame.vto_meter * frame.vfr_meter = 1)
    (he : 0 ≤ h0' + h) (a1 : 1 ≤ frame.earth.a) (far : frame.earth.a + (h0' + h) ≤ 7e18) (c : Gen.engine.Coord ℝ) (hz : 0 ≤ c.z) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward frame c.x c.y = .ok (lam, phi)) (k : ℝ) (k0 : 0 < k) (k2 : 2 * frame.earth.es ≤ k)
    (seen : k * √(apart (above frame.earth lam phi c.z) (eyeOf o)) < rise lam phi (eyeOf o) (above frame.earth lam phi c.z)) :
    ∃ (d e : Gen.engine.Coord ℝ) (lam' phi' : ℝ), o.forward c = .ok d ∧ o.inverse d = .ok e ∧
      (e.x, e.y) = Gen.engine.finish_angular frame lam' phi' ∧ e.z = c.z ∧ e.t = c.t ∧
      √(apart (above frame.earth lam phi c.z) (above frame.earth lam' phi' c.z)) ≤ 7 / 2 * slack frame.earth c.z / k := by
  have hs := earthlike v small
  have a0 := hs.a
  have E0 := hs.es0
  have f1 : frame.earth.es < 1 := by linarith
  have hf : (1 - frame.earth.f) ^ 2 = 1 - frame.earth.es := by rw [v.es_f]; ring
  obtain ⟨h0, fr, eye⟩ := x3_perspective_eye frame h h0' o hb
  obtain ⟨-, unit, -, -⟩ := nsper.Perspective.pa_new_unit frame h h0' o hb
  obtain ⟨oh, ohe⟩ := z6_kept frame h h0' o hb
  have r0 : 0 < rise lam phi (eyeOf o) (above frame.earth lam phi c.z) := lt_of_le_of_lt (mul_nonneg k0.le (sqrt_nonneg _)) seen
  have sees := fun l p q => x3_e_sees o (by rw [fr]; exact a0) (by rw [fr]; exact f1) (by rw [fr]; exact hf) l p q
  obtain ⟨d, ok⟩ := (x3_e_drawn o c lam phi (by rw [fr]; exact hp)).mpr ((sees lam phi _).mpr (.inl (by rw [fr]; exact r0)))
  obtain ⟨dz, dt, m, m0, hr⟩ := z6_drawn frame h h0' o hb hs hf hm hv he c d hz lam phi hp ok
  have hB := z6_b hs c.z
  have bb : 0 < √(1 - frame.earth.es) := sqrt_pos.mpr (by linarith)
  have hA : 0 < frame.earth.a + c.z := by linarith
  have hB0 : 0 < frame.earth.b + c.z := by rw [hB]; positivity
  have BA : frame.earth.b + c.z ≤ frame.earth.a + c.z := by
    have : √(1 - frame.earth.es) ≤ 1 := le_of_sq_le_sq (by rw [sq_sqrt (by linarith)]; linarith) zero_le_one
    rw [hB]; nlinarith
  obtain ⟨hh, l0, down, real, low0, out, hlow, hline⟩ := z6_descent frame.earth hs hz he eye m0 hr k0 k2 hB seen
  have elow : o.low (o.ray d) c.z = (-sc (frame.earth.a + c.z) (frame.earth.b + c.z) (eyeOf o) (rayOf o d) -
      √(sc (frame.earth.a + c.z) (frame.earth.b + c.z) (eyeOf o) (rayOf o d) * sc (frame.earth.a + c.z) (frame.earth.b + c.z) (eyeOf o) (rayOf o d) -
        sc (frame.earth.a + c.z) (frame.earth.b + c.z) (rayOf o d) (rayOf o d) * (sc (frame.earth.a + c.z) (frame.earth.b +
            c.z) (eyeOf o) (eyeOf o) - 1))) /
      sc (frame.earth.a + c.z) (frame.earth.b + c.z) (rayOf o d) (rayOf o d) := by
    unfold nsper.Perspective.low
    simp only
    rw [ohe, ite_eq_left hh, fr]
    rfl
  have etop : o.top (o.ray d) c.z = 0 := by unfold nsper.Perspective.top; rw [ohe, ite_eq_left hh]
  rw [← elow] at low0 out hlow hline
  have elen : √(nsper.dot (o.ray d) (o.ray d)) = √(size (rayOf o d)) := by rw [z6_dot]; rfl
  have real' : 0 ≤ nsper.root (o.frame.earth.a + c.z) (o.frame.earth.b + c.z) o.viewpoint (o.ray d) := by rw [fr]; exact real
  have inv := o.pa_inverse_iff d
  simp only at inv
  rw [fr, dz] at inv
  have way := o.pa_way (o.ray d) c.z (by rw [fr]; exact hA) (by rw [fr]; exact hB0)
    (o.pa_ray_pos unit (by rw [oh]; exact h0) d (by rw [fr]; exact hA) (by rw [fr]; exact hB0)) real'
  have T : √(nsper.dot o.viewpoint o.viewpoint) ≤ frame.earth.a + (h0' + h) := by
    rw [z6_dot, show (Rs.idx o.viewpoint 0, Rs.idx o.viewpoint 1, Rs.idx o.viewpoint 2) = eyeOf o from rfl, eye]
    exact (sqrt_le_sqrt (z6_far _ a0 E0 f1 _ _ _ he)).trans (sqrt_sq (by linarith)).le
  rw [fr] at way
  have met := o.pa_meet o.viewpoint (o.ray d) c.z (o.low (o.ray d) c.z) (o.top (o.ray d) c.z) (fun t => 0 < t ∧ t ≤ o.low (o.ray d) c.z)
    (way.trans (by norm_num at far ⊢; linarith)) ⟨low0, le_rfl⟩ (by
      rintro u w s ⟨u0, u1⟩ hw s0 s1
      have w0 : 0 ≤ w ∧ w ≤ o.low (o.ray d) c.z := by
        rcases hw with rfl | hw
        · rw [etop]; exact ⟨le_rfl, low0.le⟩
        · exact ⟨hw.1.le, hw.2⟩
      have k1 := mul_nonneg (sub_nonneg.mpr s1) w0.1
      have k2 := mul_pos s0 u0
      have k3 := mul_le_mul_of_nonneg_left w0.2 (sub_nonneg.mpr s1)
      have k4 := mul_le_mul_of_nonneg_left u1 s0.le
      constructor <;> linarith)
  generalize o.meet o.viewpoint (o.ray d) c.z (o.low (o.ray d) c.z) (o.top (o.ray d) c.z) = r at *
  obtain ⟨⟨rpos, rlow⟩, near⟩ := met
  rw [elen, fr] at near
  obtain ⟨len, hlen⟩ : ∃ len, len = √(size (rayOf o d)) := ⟨_, rfl⟩
  rw [← hlen] at l0 down hline near
  have len2 : size (rayOf o d) = len ^ 2 := by rw [hlen, sq_sqrt (by unfold size; positivity)]
  have htop : ∀ l psi H, 0 ≤ H → eyeOf o + o.top (o.ray d) c.z • rayOf o d = above frame.earth l psi H → c.z ≤ H := by
    intro l psi H H0 hq
    rw [etop, zero_smul, add_zero, eye] at hq
    have := z6_climb frame.earth a0 E0 f1 l psi H 0 frame.phi0 (h0' + h) H0 le_rfl (by rw [hq]; unfold size; simp)
    linarith
  have outr := out r rlow
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + t • rayOf o d).1 (eyeOf o + t • rayOf o d).2.1
    (eyeOf o + t • rayOf o d).2.2).2.2 := ⟨_, rfl⟩
  have near : |F r - c.z| < 1e-7 ∨ ∃ t, |r - t| * len < 1e-7 ∧ (F r ≤ c.z ∧ (t = o.top (o.ray d) c.z ∨ (0 < t ∧ t ≤ o.low (o.ray d) c.z) ∧
      c.z < F t) ∨
      c.z < F r ∧ (0 < t ∧ t ≤ o.low (o.ray d) c.z) ∧ (t = o.low (o.ray d) c.z ∨ F t ≤ c.z)) := by rw [hF]; exact near
  obtain ⟨t, outt, near'⟩ : ∃ t, ¬ Inside frame.earth (eyeOf o + t • rayOf o d) ∧ (|F r - c.z| < 1e-7 ∨ |r - t| * len < 1e-7 ∧
      (F r ≤ c.z ∧ (t = o.top (o.ray d) c.z ∨ c.z < F t) ∨ c.z < F r ∧ (t = o.low (o.ray d) c.z ∨ F t ≤ c.z))) := by
    rcases near with n | ⟨t, n1, n2⟩
    · exact ⟨r, outr, .inl n⟩
    · refine ⟨t, ?_, .inr ⟨n1, ?_⟩⟩
      · rcases n2 with ⟨-, h | ⟨g, -⟩⟩ | ⟨-, g, -⟩
        · exact out _ (by rw [h, etop]; exact low0.le)
        · exact out t g.2
        · exact out t g.2
      · exact n2.imp (And.imp_right (Or.imp_right And.right)) (And.imp_right And.right)
  obtain ⟨psi, H, p1, H0, foot, near3, near4, near5⟩ := z6_settle frame.earth hs a1 (len :=
      len) hz l0.le len2 (fun t => by rw [hF]) outr outt hlow htop near'
  have inv := inv ⟨(Gen.engine.finish_angular frame (Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + r • rayOf o d).1 (eyeOf o +
      r • rayOf o d).2.1
      (eyeOf o + r • rayOf o d).2.2).1 (Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + r • rayOf o d).1 (eyeOf o + r • rayOf o d).2.1
      (eyeOf o + r • rayOf o d).2.2).2.1).1, (Gen.engine.finish_angular frame (Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o +
          r • rayOf o d).1
      (eyeOf o + r • rayOf o d).2.1 (eyeOf o + r • rayOf o d).2.2).1 (Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + r • rayOf o d).1
      (eyeOf o + r • rayOf o d).2.1 (eyeOf o + r • rayOf o d).2.2).2.1).2, c.z, d.t⟩
  have inv := inv.mpr
  have step : ∀ g : ℝ × ℝ × ℝ, g = Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + r • rayOf o d).1 (eyeOf o +
      r • rayOf o d).2.1 (eyeOf o + r • rayOf o d).2.2 →
      o.sees #[(eyeOf o + r • rayOf o d).1, (eyeOf o + r • rayOf o d).2.1, (eyeOf o + r • rayOf o d).2.2] (nsper.vertical g.1 g.2.1) = true →
      o.inverse d = .ok ⟨(Gen.engine.finish_angular frame g.1 g.2.1).1, (Gen.engine.finish_angular frame g.1 g.2.1).2, c.z, d.t⟩ := by
    rintro _ rfl hg
    exact inv ⟨real, hg, rfl⟩
  clear inv
  generalize hg : Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + r • rayOf o d).1 (eyeOf o + r • rayOf o d).2.1 (eyeOf o +
      r • rayOf o d).2.2 = g at *
  obtain ⟨line, close⟩ := hline r rlow
  rw [foot] at line
  obtain ⟨up, dist⟩ := z6_two_places frame.earth hs lam phi c.z g.1 psi H (r - 1 / m) k len (frame.earth.b +
      c.z) (rayOf o d) hz H0 k0 k2 l0 len2 hB0.le BA line down close
  obtain ⟨K0, K1⟩ := z6_cube hs
  have AH : 0 < frame.earth.a + H := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |g.2.1 - psi| := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ abs_nonneg _
  have sl := z6_slope_slide g.1 psi g.2.1 (rayOf o d) l0.le len2
  have sd := z6_slide frame.earth hs g.1 psi g.2.1 H H0
  rw [← hδ] at near3 sl sd
  have δ1 : δ ≤ k / 20000 := by
    have k1 : frame.earth.es ^ 3 * H ^ 2 * frame.earth.a / (frame.earth.a + H) ^ 3 ≤ frame.earth.es ^ 3 := by
      rw [div_le_iff₀ (pow_pos AH 3), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ K0
      have : 0 ≤ H ^ 3 := by positivity
      have : 0 ≤ frame.earth.a ^ 3 := by positivity
      have : 0 ≤ H ^ 2 * frame.earth.a := by positivity
      have : 0 ≤ frame.earth.a ^ 2 * H := by positivity
      linarith
    have k3 : frame.earth.es ^ 3 ≤ 1 / 10000 * frame.earth.es := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ E0 small 2) E0
      linarith
    linarith
  have δ2 : (frame.earth.a + H) * δ ≤ blur frame.earth H / 4 := by
    have k1 := mul_le_mul_of_nonneg_left near3 AH.le
    have k2 : (frame.earth.a + H) * (frame.earth.es ^ 3 * H ^ 2 * frame.earth.a / (frame.earth.a + H) ^ 3) =
        (4 * frame.earth.es ^ 3 * H ^ 2 * frame.earth.a / (frame.earth.a + H) ^ 2) / 4 := by field_simp
    have : 0 ≤ 1e-12 * (frame.earth.a + H) := by positivity
    unfold blur
    linarith
  have toward : slope g.1 g.2.1 (rayOf o d) < 0 := by
    have := mul_le_mul_of_nonneg_right δ1 l0.le
    have : 0 < k * len := by positivity
    linarith
  have seeing : 0 < rise g.1 g.2.1 (eyeOf o) (eyeOf o + r • rayOf o d) := by
    have : rise g.1 g.2.1 (eyeOf o) (eyeOf o + r • rayOf o d) = r * -slope g.1 g.2.1 (rayOf o d) := by
      unfold rise slope; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this]
    exact mul_pos rpos (by linarith)
  refine ⟨d, _, g.1, g.2.1, ok, step g rfl ((sees g.1 g.2.1 _).mpr (.inl seeing)), rfl, rfl, dt, ?_⟩
  have k1 : k ≤ 1 := by
    have s := z6_slope_le lam phi ((-1 : ℝ) • rayOf o d) l0.le (by rw [z6_size_smul, len2]; norm_num)
    have : slope lam phi ((-1 : ℝ) • rayOf o d) = -slope lam phi (rayOf o d) := by
      unfold slope; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this] at s
    exact le_of_mul_le_mul_right (by linarith) l0
  have S0 := z6_slack_pos hs hz
  generalize slack frame.earth c.z = S at *
  have S1 : 0 ≤ S := by norm_num at S0; linarith
  have j1 : size (above frame.earth g.1 psi H - above frame.earth lam phi c.z) ≤ (2 * S / k) ^ 2 := by
    rw [line, z6_size_smul, len2, ← sq_abs (r - 1 / m), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_div_iff₀ k0]
    linarith
  have j2 : size (above frame.earth g.1 g.2.1 H - above frame.earth g.1 psi H) ≤ (3 / 8 * S) ^ 2 := by
    refine sd.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    norm_num at near5
    linarith
  have j3 : size (above frame.earth g.1 g.2.1 c.z - above frame.earth g.1 g.2.1 H) ≤ S ^ 2 := by
    rw [z6_up frame.earth _ _ c.z, z6_up frame.earth _ _ H]
    have : size (((above frame.earth g.1 g.2.1 0).1 + c.z * (cos g.2.1 * cos g.1), (above frame.earth g.1 g.2.1 0).2.1 + c.z * (cos g.2.1 * sin g.1),
        (above frame.earth g.1 g.2.1 0).2.2 + c.z * sin g.2.1) - ((above frame.earth g.1 g.2.1 0).1 + H * (cos g.2.1 * cos g.1),
        (above frame.earth g.1 g.2.1 0).2.1 + H * (cos g.2.1 * sin g.1), (above frame.earth g.1 g.2.1 0).2.2 + H * sin g.2.1)) = (H - c.z) ^ 2 := by
      unfold size
      simp only [Prod.mk_sub_mk]
      linear_combination (H - c.z) ^ 2 * z6_unit g.1 g.2.1
    rw [this, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) near4 2
  have j := z6_triangle (by positivity) S1 (z6_triangle (by positivity) (by positivity) j1 j2) j3
  have join : above frame.earth g.1 psi H - above frame.earth lam phi c.z + (above frame.earth g.1 g.2.1 H - above frame.earth g.1 psi H) +
      (above frame.earth g.1 g.2.1 c.z - above frame.earth g.1 g.2.1 H) = above frame.earth g.1 g.2.1 c.z - above frame.earth lam phi c.z := by abel
  rw [join] at j
  have bound : 2 * S / k + 3 / 8 * S + S ≤ 7 / 2 * S / k := by
    have : S ≤ S / k := by rw [le_div_iff₀ k0]; exact mul_le_of_le_one_right S1 k1
    rw [show 2 * S / k = 2 * (S / k) by ring, show 7 / 2 * S / k = 7 / 2 * (S / k) by ring]
    linarith
  exact (sqrt_le_sqrt j).trans ((sqrt_sq (by positivity)).le.trans bound)

/-- `slack` on an ellipsoid of the size of the Earth: 8 µm on the ground, 33 µm up to 10 km, 36 mm up to 400 km. -/
theorem z6_slack_earth (e : Gen.ellipsoid.Ellipsoid ℝ) (h0 : 0 ≤ e.es) (h1 : e.es ≤ 0.0068) (a1 : 6.3e6 ≤ e.a) (a2 : e.a ≤ 6.4e6) (z : ℝ)
    (hz : 0 ≤ z) :
    slack e 0 ≤ 8e-6 ∧ (z ≤ 10000 → slack e z ≤ 3.3e-5) ∧ (z ≤ 400000 → slack e z ≤ 0.036) := by
  have K0 : 0 ≤ e.es ^ 3 := pow_nonneg h0 3
  have K1 : e.es ^ 3 ≤ 315 / 1000000000 := (pow_le_pow_left₀ h0 h1 3).trans (by norm_num)
  norm_num at a1 a2
  have a0 : 0 < e.a := by linarith
  have big : ∀ q, 0 ≤ q → z / (e.a + z) ≤ q → 5 * e.es ^ 3 * z ^ 2 * e.a / (e.a + z) ^ 2 ≤ 5 * (315 / 1000000000) * q ^ 2 * 6400000 :=
      fun q q0 hq => by
    rw [show 5 * e.es ^ 3 * z ^ 2 * e.a / (e.a + z) ^ 2 = 5 * e.es ^ 3 * (z / (e.a + z)) ^ 2 * e.a by rw [div_pow]; ring]
    have g0 : 0 ≤ z / (e.a + z) := by positivity
    have g1 := pow_le_pow_left₀ g0 hq 2
    have g2 : 5 * e.es ^ 3 * (z / (e.a + z)) ^ 2 ≤ 5 * (315 / 1000000000) * q ^ 2 := mul_le_mul (by linarith) g1 (by positivity) (by norm_num)
    exact mul_le_mul g2 a2 a0.le (by positivity)
  unfold slack
  refine ⟨by norm_num; linarith, fun h => ?_, fun h => ?_⟩
  · have := big (1 / 630) (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
    norm_num at this ⊢
    linarith
  · have := big (4 / 67) (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
    norm_num at this ⊢
    linarith

/-- `nsper +ellipsoidal`, `0 ≤ es ≤ 1/100`, the eye and the place at the height 0 or above, whatever `+lon_0`, `+pm`, `+over` and `+lon_wrap`, for any
place that is drawn, however low the eye is above its horizon: the answer of the way back, when there is one, is the place of a point `q` of the line
of sight of the place, with the height and the time exact. There is a point `q₂` at most `1e-7` m from `q` (it can be `q`) such that, when neither is
inside the ellipsoid, the height of `q` is the one asked within `slack`, the longitude answered is the one of `q`, the latitude is within `es³ H² a /
(a + H)³` rad of it, and if `q` and the place both see the eye at a height above their horizon of sine `k` or more, they are at most `slack / k`
metres apart. -/
theorem z6_perspective_back (frame : Gen.engine.Frame ℝ) (h h0' : ℝ) (o : nsper.Perspective ℝ) (hb : nsper.Perspective.new frame h h0' = .ok o)
    (v : frame.earth.Valid) (small : frame.earth.es ≤ 1 / 100) (hm : frame.to_meter * frame.fr_meter = 1) (hv : frame.vto_meter * frame.vfr_meter = 1)
    (he : 0 ≤ h0' + h) (a1 : 1 ≤ frame.earth.a) (c d e : Gen.engine.Coord ℝ) (hz : 0 ≤ c.z) (far : frame.earth.a + (h0' + h) +
        c.z ≤ 7e18) (lam phi : ℝ)
    (hp : Gen.engine.prepare_forward frame c.x c.y = .ok (lam, phi)) (ok : o.forward c = .ok d) (back : o.inverse d = .ok e) :
    ∃ (q q₂ : V) (lam' phi' s : ℝ), q - above frame.earth lam phi c.z = s • (eyeOf o - above frame.earth lam phi c.z) ∧
      (Gen.engine.cartesian_to_geodetic frame.earth q.1 q.2.1 q.2.2).1 = lam' ∧ (Gen.engine.cartesian_to_geodetic frame.earth q.1 q.2.1 q.2.2).2.1
          = phi' ∧
      (e.x, e.y) = Gen.engine.finish_angular frame lam' phi' ∧ e.z = c.z ∧ e.t = c.t ∧ √(apart q q₂) ≤ 1e-7 ∧
      (¬ Inside frame.earth q → ¬ Inside frame.earth q₂ → ∃ psi H, q = above frame.earth lam' psi H ∧ 0 ≤ H ∧ |H - c.z| ≤ slack frame.earth c.z ∧
        |phi' - psi| ≤ frame.earth.es ^ 3 * H ^ 2 * frame.earth.a / (frame.earth.a + H) ^ 3 ∧
        ∀ k, 0 < k → k * √(apart (above frame.earth lam phi c.z) (eyeOf o)) ≤ rise lam phi (eyeOf o) (above frame.earth lam phi c.z) →
          k * √(apart q (eyeOf o)) ≤ rise lam' psi (eyeOf o) q → √(apart (above frame.earth lam phi c.z) q) ≤ slack frame.earth c.z / k) := by
  have hs := earthlike v small
  have a0 := hs.a
  have E0 := hs.es0
  have f1 : frame.earth.es < 1 := by linarith
  have hf : (1 - frame.earth.f) ^ 2 = 1 - frame.earth.es := by rw [v.es_f]; ring
  obtain ⟨h0, fr, eye⟩ := x3_perspective_eye frame h h0' o hb
  obtain ⟨-, unit, -, -⟩ := nsper.Perspective.pa_new_unit frame h h0' o hb
  obtain ⟨oh, ohe⟩ := z6_kept frame h h0' o hb
  have oh0 : 0 < o.h := by rw [oh]; exact h0
  obtain ⟨dz, dt, m, m0, hr⟩ := z6_drawn frame h h0' o hb hs hf hm hv he c d hz lam phi hp ok
  have hB := z6_b hs c.z
  have bb : 0 < √(1 - frame.earth.es) := sqrt_pos.mpr (by linarith)
  have hA : 0 < frame.earth.a + c.z := by linarith
  have hB0 : 0 < frame.earth.b + c.z := by rw [hB]; positivity
  have BA : frame.earth.b + c.z ≤ frame.earth.a + c.z := by
    have : √(1 - frame.earth.es) ≤ 1 := le_of_sq_le_sq (by rw [sq_sqrt (by linarith)]; linarith) zero_le_one
    rw [hB]; nlinarith
  have elen : nsper.dot (o.ray d) (o.ray d) = size (rayOf o d) := z6_dot _
  obtain ⟨real, -, -⟩ := (o.pa_inverse_iff d e).mp back
  have Tsq : nsper.dot o.viewpoint o.viewpoint = size (eyeOf o) := z6_dot _
  have T : √(size (eyeOf o)) ≤ frame.earth.a + (h0' + h) := by
    rw [eye]
    exact (sqrt_le_sqrt (z6_far _ a0 E0 f1 _ _ _ he)).trans (sqrt_sq (by linarith)).le
  have pos := o.pa_ray_pos unit oh0 d (A := o.frame.earth.a + c.z) (B := o.frame.earth.b + c.z) (by rw [fr]; exact hA) (by rw [fr]; exact hB0)
  have on := o.pa_low_on (o.ray d) c.z pos (by rw [fr]; rw [fr, dz] at real; exact real)
  have ray := o.pa_inverse_on_ray unit oh0 d e back
  simp only [fr, dz] at ray on
  obtain ⟨r, ⟨-, near⟩, e1, e2, e3, -⟩ := ray hA hB0 (by rw [Tsq]; norm_num at far ⊢; linarith)
  rw [elen] at near
  obtain ⟨len, hlen⟩ : ∃ len, len = √(size (rayOf o d)) := ⟨_, rfl⟩
  have l0 : 0 ≤ len := hlen ▸ sqrt_nonneg _
  have size0 : ∀ r : V, 0 ≤ size r := fun r => by unfold size; positivity
  have len2 : size (rayOf o d) = len ^ 2 := by rw [hlen, sq_sqrt (size0 _)]
  have lpos : 0 < len := by
    refine l0.lt_of_ne fun h => ?_
    have := o.pa_ray_down unit d
    rw [← h] at len2
    unfold size rayOf at len2
    simp only at len2
    have z0 : Rs.idx (o.ray d) 0 = 0 := by nlinarith [sq_nonneg (Rs.idx (o.ray d) 0), sq_nonneg (Rs.idx (o.ray d) 1), sq_nonneg (Rs.idx (o.ray d) 2)]
    have z2 : Rs.idx (o.ray d) 2 = 0 := by nlinarith [sq_nonneg (Rs.idx (o.ray d) 0), sq_nonneg (Rs.idx (o.ray d) 1), sq_nonneg (Rs.idx (o.ray d) 2)]
    rw [z0, z2] at this
    linarith
  rw [← hlen] at near
  have hlow : ∀ l psi H, eyeOf o + o.low (o.ray d) c.z • rayOf o d = above frame.earth l psi H → H ≤ c.z := by
    intro l psi H hq
    refine z6_contained frame.earth a0 E0 f1 l psi H c.z _ hz hB ?_
    rw [← hq]
    refine le_of_eq (Eq.trans ?_ on)
    unfold nsper.scaled
    simp only [sq]
    rfl
  have htop : ∀ l psi H, 0 ≤ H → eyeOf o + o.top (o.ray d) c.z • rayOf o d = above frame.earth l psi H → c.z ≤ H := by
    intro l psi H H0 hq
    rcases lt_or_ge c.z (h0' + h) with hh | hh
    · rw [show o.top (o.ray d) c.z = 0 by unfold nsper.Perspective.top; rw [ohe, ite_eq_left hh], zero_smul, add_zero, eye] at hq
      have := z6_climb frame.earth a0 E0 f1 l psi H 0 frame.phi0 (h0' + h) H0 le_rfl (by rw [hq]; unfold size; simp)
      linarith
    · have tl : o.top (o.ray d) c.z * len = √(size (eyeOf o)) + (frame.earth.a + c.z) := by
        unfold nsper.Perspective.top
        rw [ohe, ite_eq_right (not_lt.mpr hh), Tsq, elen, ← hlen, fr, div_mul_cancel₀ _ lpos.ne']
      have f := z6_far frame.earth a0 E0 f1 l psi H H0
      have tri := z6_triangle (u := above frame.earth l psi H) (v := (-1 : ℝ) • eyeOf o) (by linarith : 0 ≤ frame.earth.a +
          H) (sqrt_nonneg (size (eyeOf o))) f
        (by rw [z6_size_smul, sq_sqrt (size0 _)]; norm_num)
      rw [← hq, show eyeOf o + o.top (o.ray d) c.z • rayOf o d + (-1 : ℝ) • eyeOf o = o.top (o.ray d) c.z • rayOf o d by rw [neg_one_smul]; abel,
        z6_size_smul, len2, ← mul_pow, tl] at tri
      have := le_of_sq_le_sq tri (by positivity)
      linarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t => (Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + t • rayOf o d).1 (eyeOf o + t • rayOf o d).2.1
    (eyeOf o + t • rayOf o d).2.2).2.2 := ⟨_, rfl⟩
  have near : |F r - c.z| < 1e-7 ∨ ∃ t, |r - t| * len < 1e-7 ∧ (F r ≤ c.z ∧ (t = o.top (o.ray d) c.z ∨ True ∧ c.z < F t) ∨
      c.z < F r ∧ True ∧ (t = o.low (o.ray d) c.z ∨ F t ≤ c.z)) := by rw [hF]; exact near
  simp only [true_and] at near
  obtain ⟨t, tr, near'⟩ : ∃ t, |r - t| * len ≤ 1e-7 ∧ (|F r - c.z| < 1e-7 ∨ |r - t| * len < 1e-7 ∧
      (F r ≤ c.z ∧ (t = o.top (o.ray d) c.z ∨ c.z < F t) ∨ c.z < F r ∧ (t = o.low (o.ray d) c.z ∨ F t ≤ c.z))) := by
    rcases near with n | ⟨t, n⟩
    · exact ⟨r, by rw [sub_self, abs_zero, zero_mul]; norm_num, .inl n⟩
    · exact ⟨t, n.1.le, .inr n⟩
  have line : eyeOf o + r • rayOf o d - above frame.earth lam phi c.z = (1 - r * m) • (eyeOf o - above frame.earth lam phi c.z) := by
    rw [hr, smul_smul]; module
  refine ⟨eyeOf o + r • rayOf o d, eyeOf o + t • rayOf o d, _, _, 1 - r * m, line, rfl, rfl, e1, e2, e3.trans dt, ?_, fun out out' => ?_⟩
  · have : apart (eyeOf o + r • rayOf o d) (eyeOf o + t • rayOf o d) = (|r - t| * len) ^ 2 := by
      rw [mul_pow, sq_abs, ← len2, ← neg_sq, neg_sub, ← z6_size_smul]
      unfold apart size
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this, sqrt_sq (by positivity)]
    exact tr
  obtain ⟨psi, H, p1, H0, foot, near3, near4, -⟩ := z6_settle frame.earth hs a1 (len := len) hz l0 len2 (fun t => by rw [hF]) out out' hlow htop near'
  refine ⟨psi, H, foot, H0, near4, near3, fun k k0 s1 s2 => ?_⟩
  have deep : ∀ t, 0 ≤ t → -(frame.earth.a * (1 - frame.earth.es)) ≤ t := fun t t0 => by nlinarith
  generalize (Gen.engine.cartesian_to_geodetic frame.earth (eyeOf o + r • rayOf o d).1 (eyeOf o + r • rayOf o d).2.1 (eyeOf o +
      r • rayOf o d).2.2).1 = l at foot s2
  rw [foot] at line s2 ⊢
  refine (z6_one_sight frame.earth a0 E0 f1 lam phi c.z l psi H _ k (eyeOf o) (deep _ hz) (deep _ H0) k0 line s1 s2).trans ?_
  gcongr

end ProjModel.X3Eye
