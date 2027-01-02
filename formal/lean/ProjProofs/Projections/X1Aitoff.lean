import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere3.s02

/-! # Aitoff and Winkel tripel: what the maps are for -/

namespace ProjModel.X1Aitoff

open Real Set ProjModel.LotA Gen.projections.sphere3

noncomputable def stretch (a : ℝ) : ℝ := if sin a = 0 then 1 else a / sin a

/-- The arc of the sphere from the point of longitude and latitude zero to the point of longitude `h` and latitude `p`. -/
noncomputable def arc (h p : ℝ) : ℝ := arccos (cos p * cos h)

theorem x1_arc (h p : ℝ) : 0 ≤ arc h p ∧ arc h p ≤ π ∧ cos (arc h p) = cos p * cos h ∧ 0 ≤ sin (arc h p) ∧
    sin (arc h p) ^ 2 = (cos p * sin h) ^ 2 + sin p ^ 2 := by
  have b : |cos p * cos h| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)
  have c := cos_arccos (abs_le.mp b).1 (abs_le.mp b).2
  refine ⟨arccos_nonneg _, arccos_le_pi _, c, sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _), ?_⟩
  unfold arc
  have e := sin_sq_add_cos_sq (arccos (cos p * cos h))
  rw [c] at e
  linear_combination e - sin_sq_add_cos_sq p - cos p ^ 2 * sin_sq_add_cos_sq h

theorem x1_ait (l p : ℝ) : aitoff_forward l p =
    (2 * (cos p * sin (l / 2) * stretch (arc (l / 2) p)), sin p * stretch (arc (l / 2) p)) := by
  obtain ⟨a0, a1, ac, s0, ss⟩ := x1_arc (l / 2) p
  have hs : √((cos p * sin (l / 2)) ^ 2 + sin p ^ 2) = sin (arc (l / 2) p) := by rw [← ss, sqrt_sq s0]
  have ha : Complex.arg ⟨cos (arc (l / 2) p), sin (arc (l / 2) p)⟩ = arc (l / 2) p := by
    have := arg_polar (r := 1) (t := arc (l / 2) p) one_pos (by linarith [pi_pos]) a1
    simpa only [one_mul] using this
  unfold aitoff_forward stretch
  simp only [litHalf, lit0, lit1, lit2, num_sin, num_cos, num_hypot, num_atan2, num_eq, show 1 / 2 * l = l / 2 by ring, hs]
  rw [← ac, ha]
  refine Prod.ext ?_ rfl
  show 2 * cos p * sin (l / 2) * _ = _
  ring

/-- **Aitoff** (`aitoff`). Halve the longitude; then the map, halved in width, shows every place of the globe at its true
distance `a` from the centre (the arc of the sphere) and in its true direction. -/
theorem _root_.ProjModel.Gen.projections.sphere3.x1_aitoff (o : Aitoff ℝ) (hw : o.wintri = false) (l p : ℝ) (hl : |l| ≤ π)
    (hp : |p| ≤ π / 2) : ∃ x y a : ℝ, o.forward l p = .ok (x, y) ∧ 0 ≤ a ∧ a ≤ π / 2 ∧ cos a = cos p * cos (l / 2) ∧
      (x / 2) ^ 2 + y ^ 2 = a ^ 2 ∧ sin a * (x / 2) = a * (cos p * sin (l / 2)) ∧ sin a * y = a * sin p := by
  obtain ⟨a0, a1, ac, s0, ss⟩ := x1_arc (l / 2) p
  have l1 := abs_le.mp hl
  have p1 := abs_le.mp hp
  have c1 := cos_nonneg_of_mem_Icc (show p ∈ Icc (-(π / 2)) (π / 2) from p1)
  have c2 := cos_nonneg_of_mem_Icc (show l / 2 ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩)
  have a2 : arc (l / 2) p ≤ π / 2 := arccos_le_pi_div_two.mpr (mul_nonneg c1 c2)
  refine ⟨2 * (cos p * sin (l / 2) * stretch (arc (l / 2) p)), sin p * stretch (arc (l / 2) p), arc (l / 2) p, ?_, a0, a2, ac, ?_⟩
  · unfold Aitoff.forward
    simp only [hw, x1_ait, Bool.false_eq_true, ite_false, pure_ok]
  unfold stretch
  by_cases z : sin (arc (l / 2) p) = 0
  · have a3 : arc (l / 2) p = 0 := by
      by_contra n
      exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne a0 (Ne.symm n)) (by linarith [pi_pos])).ne' z
    rw [z] at ss
    have u : cos p * sin (l / 2) = 0 := by nlinarith [sq_nonneg (cos p * sin (l / 2)), sq_nonneg (sin p)]
    have v : sin p = 0 := by nlinarith [sq_nonneg (cos p * sin (l / 2)), sq_nonneg (sin p)]
    rw [ite_eq_left z, z, a3, u, v]
    norm_num
  · rw [ite_eq_right z]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
    linear_combination (-arc (l / 2) p ^ 2) * ss

theorem x1_stretch : MonotoneOn stretch (Icc 0 (π / 2)) := by
  have hπ := pi_pos
  have s0 : ∀ a ∈ Ioc 0 (π / 2), 0 < sin a := fun a h => sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2])
  have ex : ∀ a ∈ Ioc 0 (π / 2), stretch a = a / sin a := fun a h => ite_eq_right (s0 a h).ne'
  have m : MonotoneOn (fun a => a / sin a) (Ioc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (fun a h => (continuousAt_id.div continuous_sin.continuousAt (s0 a h).ne').continuousWithinAt)
      (fun a h => ?_) fun a h => ?_
    all_goals rw [interior_Ioc] at h
    · exact (differentiableAt_id.div differentiableAt_sin (s0 a ⟨h.1, h.2.le⟩).ne').differentiableWithinAt
    · have d := (hasDerivAt_id a).div (hasDerivAt_sin a) (s0 a ⟨h.1, h.2.le⟩).ne'
      have e : deriv (fun a => a / sin a) a = (1 * sin a - id a * cos a) / sin a ^ 2 := d.deriv
      rw [e]
      have t := lt_tan h.1 h.2
      have c := cos_pos_of_mem_Ioo ⟨by linarith [h.1], h.2⟩
      rw [tan_eq_sin_div_cos, lt_div_iff₀ c] at t
      exact div_nonneg (by simp only [id]; linarith) (sq_nonneg _)
  intro a ha b hb ab
  rcases eq_or_lt_of_le ha.1 with z | z
  · rcases eq_or_lt_of_le hb.1 with z' | z'
    · rw [← z, ← z']
    · rw [← z, ex b ⟨z', hb.2⟩]
      unfold stretch
      rw [ite_eq_left sin_zero, one_le_div (s0 b ⟨z', hb.2⟩)]
      exact sin_le hb.1
  · have hb' : b ∈ Ioc 0 (π / 2) := ⟨z.trans_le ab, hb.2⟩
    rw [ex a ⟨z, ha.2⟩, ex b hb']
    exact m ⟨z, ha.2⟩ hb' ab

theorem x1_shrink : AntitoneOn (fun a => stretch a * cos a) (Icc 0 (π / 2)) := by
  have hπ := pi_pos
  have s0 : ∀ a ∈ Ioc 0 (π / 2), 0 < sin a := fun a h => sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2])
  have ex : ∀ a ∈ Ioc 0 (π / 2), stretch a = a / sin a := fun a h => ite_eq_right (s0 a h).ne'
  have m : AntitoneOn (fun a => a / sin a * cos a) (Ioc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (fun a h => ((continuousAt_id.div continuous_sin.continuousAt (s0 a h).ne').mul continuous_cos.continuousAt).continuousWithinAt)
      (fun a h => ?_) fun a h => ?_
    all_goals rw [interior_Ioc] at h
    · exact ((differentiableAt_id.div differentiableAt_sin (s0 a ⟨h.1, h.2.le⟩).ne').mul differentiableAt_cos).differentiableWithinAt
    · have sp := s0 a ⟨h.1, h.2.le⟩
      have d := ((hasDerivAt_id a).div (hasDerivAt_sin a) sp.ne').mul (hasDerivAt_cos a)
      have e : deriv (fun a => a / sin a * cos a) a = (1 * sin a - id a * cos a) / sin a ^ 2 * cos a + id a / sin a * -sin a := d.deriv
      rw [e]
      have t := sin_le (show 0 ≤ 2 * a by linarith [h.1])
      rw [sin_two_mul] at t
      have : (1 * sin a - id a * cos a) / sin a ^ 2 * cos a + id a / sin a * -sin a = (sin a * cos a - a) / sin a ^ 2 := by
        simp only [id]; field_simp; linear_combination (-a) * sin_sq_add_cos_sq a
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  intro a ha b hb ab
  beta_reduce
  rcases eq_or_lt_of_le ha.1 with z | z
  · rcases eq_or_lt_of_le hb.1 with z' | z'
    · rw [← z, ← z']
    · have sb := s0 b ⟨z', hb.2⟩
      rw [← z, ex b ⟨z', hb.2⟩, cos_zero, mul_one, div_mul_eq_mul_div]
      unfold stretch
      rw [ite_eq_left sin_zero, div_le_one sb]
      rcases eq_or_lt_of_le hb.2 with w | w
      · rw [w, cos_pi_div_two, sin_pi_div_two]; norm_num
      · have t := lt_tan z' w
        have c := cos_pos_of_mem_Ioo ⟨by linarith, w⟩
        rw [tan_eq_sin_div_cos, lt_div_iff₀ c] at t
        exact t.le
  · have hb' : b ∈ Ioc 0 (π / 2) := ⟨z.trans_le ab, hb.2⟩
    rw [ex a ⟨z, ha.2⟩, ex b hb']
    exact m ⟨z, ha.2⟩ hb' ab

theorem x1_ait_mono {h h' p p' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') (h1 : h' ≤ π / 2) (p0 : 0 ≤ p) (pp : p ≤ p') (p1 : p' ≤ π / 2) :
    cos p * sin h * stretch (arc h p) ≤ cos p * sin h' * stretch (arc h' p) ∧
    cos p' * sin h * stretch (arc h p') ≤ cos p * sin h * stretch (arc h p) ∧
    sin p * stretch (arc h p) ≤ sin p * stretch (arc h' p) ∧ sin p * stretch (arc h p) ≤ sin p' * stretch (arc h p') := by
  have hπ := pi_pos
  have c0 : ∀ x, 0 ≤ x → x ≤ π / 2 → 0 ≤ cos x := fun x a b => cos_nonneg_of_mem_Icc ⟨by linarith, b⟩
  have s0 : ∀ x, 0 ≤ x → x ≤ π / 2 → 0 ≤ sin x := fun x a b => sin_nonneg_of_nonneg_of_le_pi a (by linarith)
  have r : ∀ x y, 0 ≤ x → x ≤ π / 2 → 0 ≤ y → y ≤ π / 2 → arc x y ∈ Icc 0 (π / 2) := fun x y a b c d =>
    ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (mul_nonneg (c0 y c d) (c0 x a b))⟩
  have g0 : ∀ a ∈ Icc 0 (π / 2), 0 ≤ stretch a := fun a h => by
    unfold stretch; split
    · exact zero_le_one
    · exact div_nonneg h.1 (s0 a h.1 h.2)
  have ch := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hh
  have cp := cos_le_cos_of_nonneg_of_le_pi p0 (by linarith) pp
  have sh := sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 hh
  have sp := sin_le_sin_of_le_of_le_pi_div_two (by linarith) p1 pp
  have r1 := r h p h0 (hh.trans h1) p0 (pp.trans p1)
  have r2 := r h' p (h0.trans hh) h1 p0 (pp.trans p1)
  have r3 := r h p' h0 (hh.trans h1) (p0.trans pp) p1
  have a1 : arc h p ≤ arc h' p := arccos_le_arccos (mul_le_mul_of_nonneg_left ch (c0 p p0 (pp.trans p1)))
  have a2 : arc h p ≤ arc h p' := arccos_le_arccos (mul_le_mul_of_nonneg_right cp (c0 h h0 (hh.trans h1)))
  have g1 := x1_stretch r1 r2 a1
  have g2 := x1_stretch r1 r3 a2
  have k0 := s0 p p0 (pp.trans p1)
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_left g1 k0, mul_le_mul sp g2 (g0 _ r1) (k0.trans sp)⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left sh (c0 p p0 (pp.trans p1))) g1 (g0 _ r1)
      (mul_nonneg (c0 p p0 (pp.trans p1)) (s0 h' (h0.trans hh) h1))
  · rcases eq_or_lt_of_le (hh.trans h1) with z | z
    · have : ∀ q, arc h q = π / 2 := fun q => by unfold arc; rw [z, cos_pi_div_two, mul_zero, arccos_zero]
      rw [this, this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cp (s0 h h0 (hh.trans h1))) (g0 _ ⟨by positivity, le_rfl⟩)
    · have c : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, z⟩
      have q := x1_shrink r1 r3 a2
      simp only [(x1_arc h p).2.2.1, (x1_arc h p').2.2.1] at q
      have := mul_le_mul_of_nonneg_left q (s0 h h0 (hh.trans h1))
      refine le_of_mul_le_mul_right ?_ c
      linear_combination this

/-- **Winkel tripel** (`wintri`), any standard parallel short of the poles. South and west are the images of north and east, and
on the whole globe, poles and date line included, no two points share a place. -/
theorem _root_.ProjModel.Gen.projections.sphere3.x1_wintri (o : Aitoff ℝ) (hw : o.wintri = true) (hc : 0 < o.cosphi1) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ l p, o.forward l p = .ok (F (l, p))) ∧
      (∀ l p, F (-l, p) = (-(F (l, p)).1, (F (l, p)).2) ∧ F (l, -p) = ((F (l, p)).1, -(F (l, p)).2)) ∧
      InjOn F (Icc (-π) π ×ˢ Icc (-(π / 2)) (π / 2)) := by
  have hπ := pi_pos
  set c := o.cosphi1
  set F : ℝ × ℝ → ℝ × ℝ := fun q => (cos q.2 * sin (q.1 / 2) * stretch (arc (q.1 / 2) q.2) + q.1 * c / 2,
    (sin q.2 * stretch (arc (q.1 / 2) q.2) + q.2) / 2) with hF
  have ev : ∀ h p, arc (-h) p = arc h p ∧ arc h (-p) = arc h p := fun h p => by unfold arc; simp only [cos_neg, and_self]
  have west : ∀ l p, F (-l, p) = (-(F (l, p)).1, (F (l, p)).2) := fun l p => by
    simp only [hF, neg_div, sin_neg, (ev _ _).1]; refine Prod.ext ?_ rfl; ring
  have south : ∀ l p, F (l, -p) = ((F (l, p)).1, -(F (l, p)).2) := fun l p => by
    simp only [hF, cos_neg, sin_neg, (ev _ _).2]; refine Prod.ext rfl ?_; ring
  have key : ∀ l p l' p', 0 ≤ l → l < l' → l' ≤ π → 0 ≤ p → p ≤ π / 2 → 0 ≤ p' → p' ≤ π / 2 → F (l, p) ≠ F (l', p') := by
    intro l p l' p' l0 ll l1 p0 p1 q0 q1 e
    simp only [hF, Prod.mk.injEq] at e
    have lc := mul_lt_mul_of_pos_right ll hc
    rcases le_or_gt p' p with g | g
    · have m1 := (x1_ait_mono (h := l / 2) (h' := l' / 2) (p := p) (p' := p) (by linarith) (by linarith) (by linarith) p0 le_rfl p1).1
      have m2 := (x1_ait_mono (h := l' / 2) (h' := l' / 2) (p := p') (p' := p) (by linarith) le_rfl (by linarith) q0 g p1).2.1
      linarith [e.1]
    · have m1 := (x1_ait_mono (h := l / 2) (h' := l' / 2) (p := p) (p' := p') (by linarith) (by linarith) (by linarith) p0 g.le q1).2.2.1
      have m2 := (x1_ait_mono (h := l' / 2) (h' := l' / 2) (p := p) (p' := p') (by linarith) le_rfl (by linarith) p0 g.le q1).2.2.2
      linarith [e.2]
  have key2 : ∀ l p p', 0 ≤ l → l ≤ π → 0 ≤ p → p < p' → p' ≤ π / 2 → F (l, p) ≠ F (l, p') := by
    intro l p p' l0 l1 p0 g q1 e
    simp only [hF, Prod.mk.injEq] at e
    have := (x1_ait_mono (h := l / 2) (h' := l / 2) (p := p) (p' := p') (by linarith) le_rfl (by linarith) p0 g.le q1).2.2.2
    linarith [e.2]
  have pos : InjOn F (Icc 0 π ×ˢ Icc 0 (π / 2)) := by
    rintro ⟨l, p⟩ ⟨⟨a, b⟩, d, e⟩ ⟨l', p'⟩ ⟨⟨a', b'⟩, d', e'⟩ h
    rcases lt_trichotomy l l' with g | rfl | g
    · exact absurd h (key _ _ _ _ a g b' d e d' e')
    · rcases lt_trichotomy p p' with g | rfl | g
      · exact absurd h (key2 _ _ _ a b d g e')
      · rfl
      · exact absurd h.symm (key2 _ _ _ a b d' g e)
    · exact absurd h.symm (key _ _ _ _ a' g b d' e' d e)
  have sgn : ∀ l p, 0 ≤ l → l ≤ π → 0 ≤ p → p ≤ π / 2 → l * c / 2 ≤ (F (l, p)).1 ∧ p / 2 ≤ (F (l, p)).2 := by
    intro l p l0 l1 p0 p1
    have m := x1_ait_mono (h := 0) (h' := l / 2) (p := p) (p' := p) le_rfl (by linarith) (by linarith) p0 le_rfl p1
    have m' := x1_ait_mono (h := 0) (h' := 0) (p := 0) (p' := p) le_rfl le_rfl (by linarith) le_rfl p0 p1
    have a := m.1; have b := m.2.2.1; have d := m'.2.2.2
    simp only [sin_zero, mul_zero, zero_mul] at a b d
    simp only [hF]
    constructor <;> linarith
  refine ⟨F, fun l p => ?_, fun l p => ⟨west l p, south l p⟩, ?_⟩
  · unfold Aitoff.forward
    simp only [hw, x1_ait, ite_true, pure_ok, litHalf]
    refine congrArg _ (Prod.ext ?_ ?_)
    · show (2 * _ + l * c) * (1 / 2) = _
      simp only [hF]; ring
    · show (_ + p) * (1 / 2) = _
      simp only [hF]; ring
  · have ab : ∀ l p, |l| ≤ π → |p| ≤ π / 2 → F (|l|, |p|) = (|(F (l, p)).1|, |(F (l, p)).2|) ∧ (0 < l → 0 < (F (l, p)).1) ∧ (l < 0 → (F (l, p)).1 < 0) ∧
        (0 < p → 0 < (F (l, p)).2) ∧ (p < 0 → (F (l, p)).2 < 0) := by
      intro l p hl hp
      have m := sgn |l| |p| (abs_nonneg l) hl (abs_nonneg p) hp
      have n1 := mul_nonneg (abs_nonneg l) hc.le
      have n2 : l ≠ 0 → 0 < |l| * c := fun h => mul_pos (abs_pos.mpr h) hc
      have n3 : p ≠ 0 → 0 < |p| := fun h => abs_pos.mpr h
      have n4 := abs_nonneg p
      have x : (F (|l|, |p|)).1 = if 0 ≤ l then (F (l, p)).1 else -(F (l, p)).1 := by
        rcases abs_cases l with ⟨e, h⟩ | ⟨e, h⟩
        · rw [ite_eq_left h]; rcases abs_cases p with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e']
          simp only [south]
        · rw [ite_eq_right (not_le.mpr h)]; rcases abs_cases p with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> simp only [west, south]
      have y : (F (|l|, |p|)).2 = if 0 ≤ p then (F (l, p)).2 else -(F (l, p)).2 := by
        rcases abs_cases p with ⟨e, h⟩ | ⟨e, h⟩
        · rw [ite_eq_left h]; rcases abs_cases l with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e']
          simp only [west]
        · rw [ite_eq_right (not_le.mpr h)]; rcases abs_cases l with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> simp only [west, south]
      rw [x, y] at m
      refine ⟨Prod.ext ?_ ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [x]
        have m1 := m.1
        by_cases h : 0 ≤ l
        · rw [ite_eq_left h] at m1 ⊢; exact (abs_of_nonneg (by linarith)).symm
        · rw [ite_eq_right h] at m1 ⊢; exact (abs_of_nonpos (by linarith)).symm
      · rw [y]
        have m1 := m.2
        by_cases h : 0 ≤ p
        · rw [ite_eq_left h] at m1 ⊢; exact (abs_of_nonneg (by linarith)).symm
        · rw [ite_eq_right h] at m1 ⊢; exact (abs_of_nonpos (by linarith)).symm
      · have := n2 h.ne'; rw [ite_eq_left h.le] at m; linarith [m.1]
      · have := n2 h.ne; rw [ite_eq_right (not_le.mpr h)] at m; linarith [m.1]
      · have := n3 h.ne'; rw [ite_eq_left h.le] at m; linarith [m.2]
      · have := n3 h.ne; rw [ite_eq_right (not_le.mpr h)] at m; linarith [m.2]
    rintro ⟨l, p⟩ ⟨hl, hp⟩ ⟨l', p'⟩ ⟨hl', hp'⟩ e
    have hl := abs_le.mpr hl; have hp := abs_le.mpr hp; have hl' := abs_le.mpr hl'; have hp' := abs_le.mpr hp'
    have a := ab l p hl hp
    have b := ab l' p' hl' hp'
    have q := pos ⟨⟨abs_nonneg _, hl⟩, abs_nonneg _, hp⟩ ⟨⟨abs_nonneg _, hl'⟩, abs_nonneg _, hp'⟩ (by rw [a.1, b.1, e] : F (|l|, |p|) = F (|l'|, |p'|))
    simp only [Prod.mk.injEq] at q
    rw [e] at a
    refine Prod.ext ?_ ?_
    · show l = l'
      rcases abs_eq_abs.mp q.1 with h | h
      · exact h
      · rcases lt_trichotomy l 0 with s | s | s
        · have := a.2.2.1 s; have := b.2.1 (by linarith); linarith
        · linarith
        · have := a.2.1 s; have := b.2.2.1 (by linarith); linarith
    · show p = p'
      rcases abs_eq_abs.mp q.2 with h | h
      · exact h
      · rcases lt_trichotomy p 0 with s | s | s
        · have := a.2.2.2.2 s; have := b.2.2.2.1 (by linarith); linarith
        · linarith
        · have := a.2.2.2.1 s; have := b.2.2.2.2 (by linarith); linarith

/-- **`wintri` by name**, without a standard parallel: it is Winkel's own, `cos φ₁ = 2 / π` (to `1e-18`), and the map is
the one of the theorem before. -/
theorem _root_.ProjModel.Gen.projections.sphere3.x1_wintri_built (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (h : Gen.engine.Params.flag (α := ℝ) params "lat_1" = false) : ∃ o : Aitoff ℝ,
    build "wintri" params frame = .ok (some (step frame o.toKernel)) ∧ |o.cosphi1 - 2 / π| < 1e-18 ∧
      ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ l p, o.toKernel.forward l p = .ok (F (l, p))) ∧ InjOn F (Icc (-π) π ×ˢ Icc (-(π / 2)) (π / 2)) := by
  refine ⟨⟨true, 0.636619772367581343⟩, ?_, ?_, ?_⟩
  · unfold build
    simp only [h]
    rfl
  · have h1 := pi_gt_d20
    have h2 := pi_lt_d20
    have hπ := pi_pos
    have a : 2 / π < 0.636619772367581343 + 1e-18 := by rw [div_lt_iff₀ hπ]; norm_num at *; linarith
    have b : 0.636619772367581343 - 1e-18 < 2 / π := by rw [lt_div_iff₀ hπ]; norm_num at *; linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨F, ok, _, inj⟩ := x1_wintri ⟨true, 0.636619772367581343⟩ rfl (by norm_num)
    exact ⟨F, ok, inj⟩

end ProjModel.X1Aitoff
