import ProjProofs.Projections.Krovak
import ProjProofs.Projections.EllAKrovak
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame

/-! # `mod_krovak`: the inverse undoes the polynomial correction up to a centimetre -/

namespace ProjModel.Gen.projections.krovak

open Real LemmasB

/-- Two values bounded by `M`, at distance at most `L * d`. -/
private def Near (d u u' M L : ℝ) : Prop := |u| ≤ M ∧ |u'| ≤ M ∧ |u - u'| ≤ L * d

private theorem Near.const (d c M : ℝ) (h : |c| ≤ M) : Near d c c M 0 := ⟨h, h, by simp⟩

private theorem Near.add {d u u' M L v v' N K : ℝ} (a : Near d u u' M L) (b : Near d v v' N K) :
    Near d (u + v) (u' + v') (M + N) (L + K) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add a.1 b.1), (abs_add_le _ _).trans (add_le_add a.2.1 b.2.1), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add a.2.2 b.2.2)

private theorem Near.neg {d u u' M L : ℝ} (a : Near d u u' M L) : Near d (-u) (-u') M L := by
  refine ⟨by rw [abs_neg]; exact a.1, by rw [abs_neg]; exact a.2.1, ?_⟩
  rw [neg_sub_neg, abs_sub_comm]; exact a.2.2

private theorem Near.sub {d u u' M L v v' N K : ℝ} (a : Near d u u' M L) (b : Near d v v' N K) :
    Near d (u - v) (u' - v') (M + N) (L + K) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

private theorem Near.mul {d u u' M L v v' N K : ℝ} (a : Near d u u' M L) (b : Near d v v' N K) :
    Near d (u * v) (u' * v') (M * N) (M * K + L * N) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans a.1
  refine ⟨by rw [abs_mul]; exact mul_le_mul a.1 b.1 (abs_nonneg _) hM,
    by rw [abs_mul]; exact mul_le_mul a.2.1 b.2.1 (abs_nonneg _) hM, ?_⟩
  rw [show u * v - u' * v' = u * (v - v') + (u - u') * v' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, show (M * K + L * N) * d = M * (K * d) + L * d * N by ring]
  exact add_le_add (mul_le_mul a.1 b.2.2 (abs_nonneg _) hM)
    (mul_le_mul a.2.2 b.2.1 (abs_nonneg _) ((abs_nonneg _).trans a.2.2))

private theorem Near.weaken {d u u' M L M' L' : ℝ} (a : Near d u u' M L) (hd : 0 ≤ d) (hM : M ≤ M') (hL : L ≤ L') :
    Near d u u' M' L' :=
  ⟨a.1.trans hM, a.2.1.trans hM, a.2.2.trans (mul_le_mul_of_nonneg_right hL hd)⟩

set_option maxHeartbeats 1000000 in
/-- On the box of half-side 510 km, the correction of `mod_krovak` is under 30 m and `2e-4`-Lipschitz. -/
theorem correction_near (a b a' b' : ℝ) (ha : |a| ≤ 510000) (hb : |b| ≤ 510000) (ha' : |a'| ≤ 510000)
    (hb' : |b'| ≤ 510000) :
    |(correction a b).1| ≤ 30 ∧ |(correction a b).2| ≤ 30 ∧
      |(correction a b).1 - (correction a' b').1| ≤ 2e-4 * (|a - a'| + |b - b'|) ∧
      |(correction a b).2 - (correction a' b').2| ≤ 2e-4 * (|a - a'| + |b - b'|) := by
  set d := |a - a'| + |b - b'| with hd
  have hd0 : 0 ≤ d := by positivity
  have x : Near d a a' 510000 1 := ⟨ha, ha', by rw [one_mul, hd]; exact le_add_of_nonneg_right (abs_nonneg _)⟩
  have y : Near d b b' 510000 1 := ⟨hb, hb', by rw [one_mul, hd]; exact le_add_of_nonneg_left (abs_nonneg _)⟩
  have k : ∀ c : ℝ, Near d c c |c| 0 := fun c => Near.const d c _ le_rfl
  have x2 := x.mul x
  have y2 := y.mul y
  have x4 := x2.mul x2
  have y4 := y2.mul y2
  have df := x2.sub y2
  have q := (x4.add y4).sub (((k 6.0).mul x2).mul y2)
  have s := x2.sub ((k 3.0).mul y2)
  have t := ((k 3.0).mul x2).sub y2
  have dx := ((((((((k C1).add ((k C3).mul x)).sub ((k C4).mul y)).sub ((((k 2.0).mul (k C6)).mul x).mul y)).add
    ((k C5).mul df)).add (((k C7).mul x).mul s)).sub (((k C8).mul y).mul t)).add
    (((((k 4.0).mul (k C9)).mul x).mul y).mul df)).add ((k C10).mul q)
  have dy := ((((((((k C2).add ((k C3).mul y)).add ((k C4).mul x)).add ((((k 2.0).mul (k C5)).mul x).mul y)).add
    ((k C6).mul df)).add (((k C8).mul x).mul s)).add (((k C7).mul y).mul t)).sub
    (((((k 4.0).mul (k C10)).mul x).mul y).mul df)).add ((k C9).mul q)
  have e1 : |(C1 : ℝ)| = 2.946529277e-02 := abs_of_pos (by show (0 : ℝ) < 2.946529277e-02; norm_num)
  have e2 : |(C2 : ℝ)| = 2.515965696e-02 := abs_of_pos (by show (0 : ℝ) < 2.515965696e-02; norm_num)
  have e3 : |(C3 : ℝ)| = 1.193845912e-07 := abs_of_pos (by show (0 : ℝ) < 1.193845912e-07; norm_num)
  have e4 : |(C4 : ℝ)| = 4.668270147e-07 := by
    show |(-4.668270147e-07 : ℝ)| = _
    rw [abs_of_neg (by norm_num)]; norm_num
  have e5 : |(C5 : ℝ)| = 9.233980362e-12 := abs_of_pos (by show (0 : ℝ) < 9.233980362e-12; norm_num)
  have e6 : |(C6 : ℝ)| = 1.523735715e-12 := abs_of_pos (by show (0 : ℝ) < 1.523735715e-12; norm_num)
  have e7 : |(C7 : ℝ)| = 1.696780024e-18 := abs_of_pos (by show (0 : ℝ) < 1.696780024e-18; norm_num)
  have e8 : |(C8 : ℝ)| = 4.408314235e-18 := abs_of_pos (by show (0 : ℝ) < 4.408314235e-18; norm_num)
  have e9 : |(C9 : ℝ)| = 8.331083518e-24 := by
    show |(-8.331083518e-24 : ℝ)| = _
    rw [abs_of_neg (by norm_num)]; norm_num
  have e10 : |(C10 : ℝ)| = 3.689471323e-24 := by
    show |(-3.689471323e-24 : ℝ)| = _
    rw [abs_of_neg (by norm_num)]; norm_num
  have n2 : |(2.0 : ℝ)| = 2 := by norm_num
  have n3 : |(3.0 : ℝ)| = 3 := by norm_num
  have n4 : |(4.0 : ℝ)| = 4 := by norm_num
  have n6 : |(6.0 : ℝ)| = 6 := by norm_num
  rw [e1, e3, e4, e5, e6, e7, e8, e9, e10, n2, n3, n4, n6] at dx
  rw [e2, e3, e4, e5, e6, e7, e8, e9, e10, n2, n3, n4, n6] at dy
  have X := dx.weaken (M' := 30) (L' := 2e-4) hd0 (by norm_num) (by norm_num)
  have Y := dy.weaken (M' := 30) (L' := 2e-4) hd0 (by norm_num) (by norm_num)
  exact ⟨X.1, Y.1, X.2.2, Y.2.2⟩

/-- Applying the correction forward and its opposite at the corrected point leaves under a centimetre. -/
theorem correction_residual (A px py : ℝ) (hA : A = 6377397.155) (hx : |px * A - 1089000| ≤ 500000)
    (hy : |py * A - 654000| ≤ 500000) (qx qy : ℝ)
    (hqx : qx = px - (correction (px * A - 1089000) (py * A - 654000)).1 / A)
    (hqy : qy = py - (correction (px * A - 1089000) (py * A - 654000)).2 / A) :
    |(qx + (correction (qx * A - 1089000) (qy * A - 654000)).1 / A - px) * A| ≤ 0.02 ∧
    |(qy + (correction (qx * A - 1089000) (qy * A - 654000)).2 / A - py) * A| ≤ 0.02 := by
  have hA0 : A ≠ 0 := by rw [hA]; norm_num
  set a := px * A - 1089000 with ha
  set b := py * A - 654000 with hb
  have w : ∀ t : ℝ, |t| ≤ 500000 → |t| ≤ 510000 := fun t h => h.trans (by norm_num)
  obtain ⟨m1, m2, -, -⟩ := correction_near a b a b (w _ hx) (w _ hy) (w _ hx) (w _ hy)
  have ea : qx * A - 1089000 = a - (correction a b).1 := by rw [hqx, ha]; field_simp; ring
  have eb : qy * A - 654000 = b - (correction a b).2 := by rw [hqy, hb]; field_simp; ring
  have wide : ∀ t s : ℝ, |t| ≤ 500000 → |s| ≤ 30 → |t - s| ≤ 510000 := fun t s h k =>
    (abs_sub _ _).trans ((add_le_add h k).trans (by norm_num))
  obtain ⟨-, -, l1, l2⟩ := correction_near (a - (correction a b).1) (b - (correction a b).2) a b
    (wide _ _ hx m1) (wide _ _ hy m2) (w _ hx) (w _ hy)
  have sh : |a - (correction a b).1 - a| + |b - (correction a b).2 - b| ≤ 60 := by
    rw [sub_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_neg]; linarith
  have b60 : (2e-4 : ℝ) * (|a - (correction a b).1 - a| + |b - (correction a b).2 - b|) ≤ 0.02 :=
    (mul_le_mul_of_nonneg_left sh (by norm_num)).trans (by norm_num)
  rw [ea, eb]
  constructor
  · have : (qx + (correction (a - (correction a b).1) (b - (correction a b).2)).1 / A - px) * A =
        (correction (a - (correction a b).1) (b - (correction a b).2)).1 - (correction a b).1 := by
      rw [hqx]; field_simp; ring
    rw [this]; exact l1.trans b60
  · have : (qy + (correction (a - (correction a b).1) (b - (correction a b).2)).2 / A - py) * A =
        (correction (a - (correction a b).1) (b - (correction a b).2)).2 - (correction a b).2 := by
      rw [hqy]; field_simp; ring
    rw [this]; exact l2.trans b60

set_option maxHeartbeats 1000000 in
/-- `mod_krovak`: its inverse of its forward is the plain `krovak` inverse, taken at a point within 2 cm
(each axis) of the plain `krovak` forward of the input. -/
theorem Krovak.mod_round_shift (self : Krovak ℝ) (hm : self.modified = true)
    (lam phi x y u v : ℝ) (ok : Krovak.forward self lam phi = .ok (x, y))
    (plain : Krovak.forward { self with modified := false } lam phi = .ok (u, v)) (nz : ¬ (u = 0 ∧ v = 0))
    (bx : |(if self.easting_northing = true then -v - 2 * self.y0 / BESSEL_A else v) * BESSEL_A - 1089000| ≤ 500000)
    (by' : |(if self.easting_northing = true then -u - 2 * self.x0 / BESSEL_A else u) * BESSEL_A - 654000| ≤ 500000) :
    ∃ u' v', Krovak.inverse self x y = Krovak.inverse { self with modified := false } u' v' ∧
      |(u' - u) * BESSEL_A| ≤ 0.02 ∧ |(v' - v) * BESSEL_A| ≤ 0.02 := by
  have eX : (X0 : ℝ) = 1089000 := by show (1089000.0 : ℝ) = 1089000; norm_num
  have eY : (Y0 : ℝ) = 654000 := by show (654000.0 : ℝ) = 654000; norm_num
  have eA : (BESSEL_A : ℝ) = 6377397.155 := rfl
  have two : (2.0 : ℝ) = 2 := by norm_num
  unfold Krovak.forward at ok plain
  simp only [hm] at ok plain
  num_at ok
  num_at plain
  simp only [Bool.false_eq_true, ite_false, eX, eY, two] at ok plain
  split at ok
  · rename_i off
    rw [ite_eq_left off] at plain
    cases plain
    exact absurd ⟨by norm_num, by norm_num⟩ nz
  rename_i off
  rw [ite_eq_right off] at plain
  generalize self.rho_num / _ = rho at ok plain
  generalize self.n * _ = eps at ok plain
  generalize rho * cos eps = px at ok plain
  generalize rho * sin eps = py at ok plain
  set qx := px - (correction (px * BESSEL_A - 1089000) (py * BESSEL_A - 654000)).1 / BESSEL_A with hqx
  set qy := py - (correction (px * BESSEL_A - 1089000) (py * BESSEL_A - 654000)).2 / BESSEL_A with hqy
  set rx := qx + (correction (qx * BESSEL_A - 1089000) (qy * BESSEL_A - 654000)).1 / BESSEL_A with hrx
  set ry := qy + (correction (qx * BESSEL_A - 1089000) (qy * BESSEL_A - 654000)).2 / BESSEL_A with hry
  by_cases hen : self.easting_northing = true
  · simp only [hen, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok plain bx by'
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨rfl, rfl⟩ := plain
    have c : ∀ p o : ℝ, -(-p - 2 * o / BESSEL_A) - 2 * o / BESSEL_A = p := fun p o => by ring
    rw [c] at bx by'
    have res := correction_residual BESSEL_A px py eA bx by' qx qy hqx hqy
    refine ⟨-ry - 2 * self.x0 / BESSEL_A, -rx - 2 * self.y0 / BESSEL_A, ?_, ?_, ?_⟩
    · unfold Krovak.inverse
      simp only [hm, hen]
      num_goal
      simp only [Bool.false_eq_true, ite_false, ite_true, eX, eY, two, c, ← hrx, ← hry]
    · rw [show (-ry - 2 * self.x0 / BESSEL_A - (-py - 2 * self.x0 / BESSEL_A)) * BESSEL_A =
        -((ry - py) * BESSEL_A) by ring, abs_neg]
      exact res.2
    · rw [show (-rx - 2 * self.y0 / BESSEL_A - (-px - 2 * self.y0 / BESSEL_A)) * BESSEL_A =
        -((rx - px) * BESSEL_A) by ring, abs_neg]
      exact res.1
  · simp only [hen, ite_false, Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq] at ok plain bx by'
    obtain ⟨rfl, rfl⟩ := ok
    obtain ⟨rfl, rfl⟩ := plain
    have res := correction_residual BESSEL_A px py eA bx by' qx qy hqx hqy
    refine ⟨ry, rx, ?_, res.2, res.1⟩
    unfold Krovak.inverse
    simp only [hm, hen]
    num_goal
    simp only [Bool.false_eq_true, ite_false, ite_true, eX, eY, two, ← hrx, ← hry]

/-- `+proj=mod_krovak` from its parameters, whatever the ellipsoid asked: the kernel built is such that its inverse
of its forward is the `krovak` inverse at a point within 2 cm of the `krovak` forward, on the box of 500 km. -/
theorem mod_krovak_final (params : Gen.engine.Params)
    (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hb : krovak.build "mod_krovak" params f = .ok (some st)) (hp : |f.phi0| < π / 2) :
    ∃ o : krovak.Krovak ℝ, ∃ lam0 : ℝ, ∃ b : Gen.ellipsoid.Ellipsoid ℝ, b.a = 6377397.155 ∧
      st = Gen.engine.classic_step { f with lam0 := lam0, earth := b, factor_es := b.es', factor_one_es := b.one_es }
        (krovak.Krovak.toKernel o) ∧
      ∀ lam phi x y u v : ℝ, Krovak.forward o lam phi = .ok (x, y) →
        Krovak.forward { o with modified := false } lam phi = .ok (u, v) → ¬ (u = 0 ∧ v = 0) →
        |(if o.easting_northing = true then -v - 2 * o.y0 / BESSEL_A else v) * BESSEL_A - 1089000| ≤ 500000 →
        |(if o.easting_northing = true then -u - 2 * o.x0 / BESSEL_A else u) * BESSEL_A - 654000| ≤ 500000 →
        ∃ u' v', Krovak.inverse o x y = Krovak.inverse { o with modified := false } u' v' ∧
          |(u' - u) * BESSEL_A| ≤ 0.02 ∧ |(v' - v) * BESSEL_A| ≤ 0.02 := by
  obtain ⟨v, hk, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, lam0, b, -, hba, hbo, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmo⟩ :=
    krovak.build_built "mod_krovak" (Or.inr rfl) params f (fun _ => hp) (fun _ => hk)
  rw [hbo] at hb
  cases hb
  exact ⟨o, lam0, b, hba, rfl, fun lam phi x y u v ok plain nz bx by' =>
    Krovak.mod_round_shift o (hmo.mpr rfl) lam phi x y u v ok plain nz bx by'⟩

end ProjModel.Gen.projections.krovak
