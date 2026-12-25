import ProjProofs.Projections.QscFaces

/-! # `qsc`: the four faces around the equator, and the bottom one -/

namespace ProjModel.Gen.projections.qsc

open Real LemmasB

/-- The longitude of a point once the face is turned to the front. -/
noncomputable def place (f : Face) (lam : ℝ) : ℝ :=
  match f with
  | .Right => shift_lon lam (π / 2)
  | .Back => shift_lon lam π
  | .Left => shift_lon lam (-(π / 2))
  | _ => lam

/-- The coordinates of the unit vector `(q, r, s)` along the axis of the face and across it. -/
def side (f : Face) (q r : ℝ) : ℝ × ℝ :=
  match f with
  | .Right => (r, -q)
  | .Back => (-q, -r)
  | .Left => (-r, q)
  | _ => (q, r)

/-- The quarter of the face and the angle in it, against the direction `(b, s)`. -/
def Quarter (ρ b s θ : ℝ) (area : Area) : Prop :=
  match area with
  | .A0 => b = ρ * cos θ ∧ s = ρ * sin θ
  | .A1 => b = -(ρ * sin θ) ∧ s = ρ * cos θ
  | .A2 => b = -(ρ * cos θ) ∧ s = -(ρ * sin θ)
  | .A3 => b = ρ * sin θ ∧ s = -(ρ * cos θ)

theorem equat_spec {φf ρ b s : ℝ} (hφ : ¬ φf < EPS10) (hρ : 0 < ρ) (h : b ^ 2 + s ^ 2 = ρ ^ 2) (d : |b| ≠ |s|) :
    |(equat_theta φf s b).1| < π / 4 ∧ Quarter ρ b s (equat_theta φf s b).1 (equat_theta φf s b).2 := by
  have hp := pi_pos
  have hz : (⟨b, s⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 : b = 0 := congrArg Complex.re h0
    have h2 : s = 0 := congrArg Complex.im h0
    exact d (by rw [h1, h2])
  have hn : ‖(⟨b, s⟩ : ℂ)‖ = ρ := by
    rw [Complex.norm_def, Complex.normSq_mk, show b * b + s * s = ρ ^ 2 by rw [← h]; ring, sqrt_sq hρ.le]
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = Complex.arg ⟨b, s⟩ := ⟨_, rfl⟩
  have hb : b = ρ * cos Θ := by rw [hΘ, Complex.cos_arg hz, hn]; field_simp
  have hs : s = ρ * sin Θ := by rw [hΘ, Complex.sin_arg, hn]; field_simp
  have r1 : -π < Θ := hΘ ▸ Complex.neg_pi_lt_arg _
  have r2 : Θ ≤ π := hΘ ▸ Complex.arg_le_pi _
  have hd : ∀ t : ℝ, Θ = t → |cos t| ≠ |sin t| := by
    intro t ht h1
    apply d
    rw [hb, hs, abs_mul, abs_mul, ht, h1]
  have q1 : cos (π / 4) = sin (π / 4) := by rw [cos_pi_div_four, sin_pi_div_four]
  have e : equat_theta φf s b = if |Θ| ≤ π / 4 then (Θ, Area.A0) else if π / 4 < Θ ∧ Θ ≤ π / 2 + π / 4 then
      (Θ - π / 2, Area.A1) else if π / 2 + π / 4 < Θ ∨ Θ ≤ -(π / 2 + π / 4) then
      (if 0 ≤ Θ then Θ - π else Θ + π, Area.A2) else (Θ + π / 2, Area.A3) := by
    unfold equat_theta
    simp only [Id.run, pure]
    num_goal
    rw [ite_eq_right hφ, ← hΘ]
  rw [e]
  by_cases c0 : |Θ| ≤ π / 4
  · rw [ite_eq_left c0]
    refine ⟨lt_of_le_of_ne c0 fun h => ?_, hb, hs⟩
    rcases abs_choice Θ with h' | h' <;> rw [h'] at h
    · exact hd _ h (by rw [q1])
    · exact hd (-(π / 4)) (by linarith) (by rw [cos_neg, sin_neg, abs_neg, q1])
  rw [ite_eq_right c0]
  by_cases c1 : π / 4 < Θ ∧ Θ ≤ π / 2 + π / 4
  · rw [ite_eq_left c1]
    have : Θ < π / 2 + π / 4 := lt_of_le_of_ne c1.2 fun h => hd _ h (by
      rw [add_comm, cos_add_pi_div_two, sin_add_pi_div_two, abs_neg, q1])
    refine ⟨by simp only; rw [abs_lt]; constructor <;> linarith [c1.1], ?_, ?_⟩
    · rw [hb]; simp only; rw [sin_sub_pi_div_two]; ring
    · rw [hs]; simp only; rw [cos_sub_pi_div_two]
  rw [ite_eq_right c1]
  have c0' : Θ < -(π / 4) ∨ π / 4 < Θ := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact c0 (abs_le.mpr h)
  by_cases c2 : π / 2 + π / 4 < Θ ∨ Θ ≤ -(π / 2 + π / 4)
  · rw [ite_eq_left c2]
    have c2' : π / 2 + π / 4 < Θ ∨ Θ < -(π / 2 + π / 4) := c2.imp id fun h => lt_of_le_of_ne h fun h => hd _ h (by
      rw [cos_neg, sin_neg, abs_neg, add_comm, cos_add_pi_div_two, sin_add_pi_div_two, abs_neg, q1])
    rcases c2' with h | h
    · rw [ite_eq_left (by linarith)]
      refine ⟨by simp only; rw [abs_lt]; constructor <;> linarith, ?_, ?_⟩
      · rw [hb]; simp only; rw [cos_sub_pi]; ring
      · rw [hs]; simp only; rw [sin_sub_pi]; ring
    · rw [ite_eq_right (by linarith)]
      refine ⟨by simp only; rw [abs_lt]; constructor <;> linarith, ?_, ?_⟩
      · rw [hb]; simp only; rw [cos_add_pi]; ring
      · rw [hs]; simp only; rw [sin_add_pi]; ring
  · rw [ite_eq_right c2]
    rw [not_or, not_lt, not_le] at c2
    have h1 : Θ < -(π / 4) := c0'.resolve_right fun h => c1 ⟨h, c2.1⟩
    refine ⟨by simp only; rw [abs_lt]; constructor <;> linarith [c2.2], ?_, ?_⟩
    · rw [hb]; simp only; rw [sin_add_pi_div_two]
    · rw [hs]; simp only; rw [cos_add_pi_div_two]; ring

/-- `invert_face` gives the unit vector back, then its longitude and latitude. -/
theorem invert_side (self : Qsc ℝ) (ht : self.face ≠ .Top) (hb : self.face ≠ .Bottom) {a b s ρ θ : ℝ} {area : Area}
    (hρ : 0 < ρ) (ha : a ^ 2 + ρ ^ 2 = 1) (hθ : |θ| < π / 4) (hq : Quarter ρ b s θ area) :
    Qsc.invert_face self a θ area = (match self.face with
      | .Right => shift_lon (Complex.arg ⟨-b, a⟩) (-(π / 2))
      | .Back => shift_lon (Complex.arg ⟨-a, -b⟩) (-π)
      | .Left => shift_lon (Complex.arg ⟨b, -a⟩) (π / 2)
      | _ => Complex.arg ⟨a, b⟩, arccos (-s) - π / 2) := by
  have hp := pi_pos
  have hm := abs_lt.mp hθ
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : ¬ 1 ≤ a * a := by nlinarith
  have h2 : √(1 - a * a) = ρ := by rw [show 1 - a * a = ρ ^ 2 by linarith, sqrt_sq hρ.le]
  have e : 1 - (a * a + ρ * sin θ * (ρ * sin θ)) = (ρ * cos θ) ^ 2 := by
    linear_combination -ha - ρ ^ 2 * sin_sq_add_cos_sq θ
  have h3 : ¬ 1 ≤ a * a + ρ * sin θ * (ρ * sin θ) := by
    have : 0 < (ρ * cos θ) ^ 2 := by positivity
    linarith
  have h4 : √(1 - (a * a + ρ * sin θ * (ρ * sin θ))) = ρ * cos θ := by rw [e, sqrt_sq (by positivity)]
  unfold Qsc.invert_face
  simp only [Id.run, pure, bind]
  num_goal
  simp only [h1, h2, h3, h4, ite_false]
  unfold Quarter at hq
  cases area <;> simp only at hq <;> rw [hq.1, hq.2] <;> cases hf : self.face <;>
    first
      | exact absurd hf ht
      | exact absurd hf hb
      | simp only [neg_neg]

/-- The four faces around the equator, sphere: every point off the middle of the face, off its diagonals and off the seam
comes back. -/
theorem Qsc.side_back (self : Qsc ℝ) (ht : self.face ≠ .Top) (hb : self.face ≠ .Bottom) (hs : self.ellipsoidal = false)
    {lam phi x y : ℝ} (h1 : -π < lam) (h2 : lam < π) (hp : |phi| < π / 2) (seam : -π < place self.face lam) (w : ℝ × ℝ)
    (hw : w = side self.face (cos phi * cos (place self.face lam)) (cos phi * sin (place self.face lam)))
    (far : ¬ arccos w.1 < EPS10) (diag : |w.2| ≠ |sin phi|) (ok : Qsc.forward self lam phi = .ok (x, y)) :
    Qsc.inverse self x y = .ok (lam, phi) := by
  have hpi := pi_pos
  have hc := cos_pos' hp
  have hu : w.1 ^ 2 + (w.2 ^ 2 + sin phi ^ 2) = 1 := by
    rw [hw]
    have a := sin_sq_add_cos_sq (place self.face lam)
    have b := sin_sq_add_cos_sq phi
    generalize place self.face lam = L at a ⊢
    unfold side
    cases self.face <;> simp only <;> linear_combination cos phi ^ 2 * a + b
  have hpos : 0 < w.2 ^ 2 + sin phi ^ 2 := by
    rcases eq_or_ne w.2 0 with h | h
    · have : sin phi ≠ 0 := fun h' => diag (by rw [h, h'])
      positivity
    · positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(w.2 ^ 2 + sin phi ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ sqrt_pos.mpr hpos
  have hρ2 : ρ ^ 2 = w.2 ^ 2 + sin phi ^ 2 := by rw [hρ, sq_sqrt hpos.le]
  have hw1 : -1 < w.1 ∧ w.1 < 1 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one w.1).mp (by linarith))
  obtain ⟨q1, q2⟩ := equat_spec far hρ0 hρ2.symm diag
  have hfa : Qsc.face_angles self phi lam = (arccos w.1, (equat_theta (arccos w.1) (sin phi) w.2).1,
      (equat_theta (arccos w.1) (sin phi) w.2).2) := by
    unfold Qsc.face_angles
    rw [hw]
    unfold side place
    cases hf : self.face <;> first
      | exact absurd hf ht
      | exact absurd hf hb
      | (simp only; num_goal)
  have a1 : 0 < arccos w.1 := arccos_pos.mpr hw1.2
  have a2 : arccos w.1 < π := by
    refine lt_of_le_of_ne (arccos_le_pi _) fun h => ?_
    rw [arccos_eq_pi] at h; linarith [hw1.1]
  rw [Qsc.square_back self hs hfa q1 a1 a2 ok, cos_arccos hw1.1.le hw1.2.le,
    invert_side self ht hb hρ0 (by linarith) q1 q2]
  have hL : |place self.face lam| ≤ π := by
    unfold place
    cases self.face <;> simp only
    · exact abs_le.mpr ⟨h1.le, h2.le⟩
    · exact (shift_back h1 h2 (by linarith) (by linarith)).1
    · exact (shift_back h1 h2 (by linarith) le_rfl).1
    · exact (shift_back h1 h2 (by linarith) (by linarith)).1
    · exact abs_le.mpr ⟨h1.le, h2.le⟩
    · exact abs_le.mpr ⟨h1.le, h2.le⟩
  have harg : Complex.arg ⟨cos phi * cos (place self.face lam), cos phi * sin (place self.face lam)⟩ =
      place self.face lam := arg_of hc rfl rfl seam (abs_le.mp hL).2
  have hφ : arccos (-sin phi) - π / 2 = phi := by
    rw [arccos_neg, arccos_eq_pi_div_two_sub_arcsin, arcsin_sin' hp.le]; ring
  rw [hφ]
  congr 2
  rw [hw]
  unfold side
  cases hf : self.face <;> rw [hf] at harg <;> simp only [neg_neg]
  · exact harg
  · rw [harg]; exact (shift_back h1 h2 (by linarith) (by linarith)).2
  · rw [harg]; exact (shift_back h1 h2 (by linarith) le_rfl).2
  · rw [harg]
    have := (shift_back (o := -(π / 2)) h1 h2 (by linarith) (by linarith)).2
    rwa [neg_neg] at this
  · exact absurd hf ht
  · exact absurd hf hb

/-- The bottom face, sphere: every point off the pole, off the seam `lam = π` and off the diagonals comes back. -/
theorem Qsc.bottom_back (self : Qsc ℝ) (hf : self.face = .Bottom) (hs : self.ellipsoidal = false) {lam phi x y : ℝ}
    (h1 : -π < lam) (h2 : lam < π) (p1 : -(π / 2) < phi) (p2 : phi < π / 2)
    (d1 : |lam| ≠ π / 4) (d2 : |lam| ≠ π / 2 + π / 4) (ok : Qsc.forward self lam phi = .ok (x, y)) :
    Qsc.inverse self x y = .ok (lam, phi) := by
  have hp := pi_pos
  have a0 : lam ≠ π / 4 := fun h => d1 (by rw [h, abs_of_pos (by linarith)])
  have a1 : lam ≠ -(π / 4) := fun h => d1 (by rw [h, abs_neg, abs_of_pos (by linarith)])
  have a2 : lam ≠ π / 2 + π / 4 := fun h => d2 (by rw [h, abs_of_pos (by linarith)])
  have a3 : lam ≠ -(π / 2 + π / 4) := fun h => d2 (by rw [h, abs_neg, abs_of_pos (by linarith)])
  have hac : arccos (cos (π / 2 + phi)) = π / 2 + phi := arccos_cos (by linarith) (by linarith)
  have go : ∀ θ a, Qsc.face_angles self phi lam = (π / 2 + phi, θ, a) → |θ| < π / 4 →
      Qsc.invert_face self (cos (π / 2 + phi)) θ a = (lam, phi) → Qsc.inverse self x y = .ok (lam, phi) := by
    intro θ a ha hθ hi
    rw [Qsc.square_back self hs ha hθ (by linarith) (by linarith) ok, hi]
  have hfa : Qsc.face_angles self phi lam = if π / 4 ≤ lam ∧ lam ≤ π / 2 + π / 4 then
        (π / 2 + phi, -lam + π / 2, Area.A0)
      else if lam < π / 4 ∧ -(π / 4) ≤ lam then (π / 2 + phi, -lam, Area.A1)
      else if lam < -(π / 4) ∧ -(π / 2 + π / 4) ≤ lam then (π / 2 + phi, -lam - π / 2, Area.A2)
      else (π / 2 + phi, if 0 < lam then -lam + π else -lam - π, Area.A3) := by
    unfold Qsc.face_angles
    simp only [hf]
    num_goal
  have hinv : ∀ c θ a, Qsc.invert_face self c θ a = ((match a with
      | .A0 => -θ + π / 2
      | .A1 => -θ
      | .A2 => -θ - π / 2
      | .A3 => (if θ < 0 then -θ - π else -θ + π)), arccos c - π / 2) := by
    intro c θ a
    unfold Qsc.invert_face
    simp only [hf, Id.run, pure]
    num_goal
    cases a <;> rfl
  by_cases c0 : π / 4 ≤ lam ∧ lam ≤ π / 2 + π / 4
  · rw [ite_eq_left c0] at hfa
    have b1 := lt_of_le_of_ne c0.1 (Ne.symm a0)
    have b2 := lt_of_le_of_ne c0.2 a2
    refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith) ?_
    rw [hinv, hac]; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [ite_eq_right c0] at hfa
  by_cases c1 : lam < π / 4 ∧ -(π / 4) ≤ lam
  · rw [ite_eq_left c1] at hfa
    have b1 := lt_of_le_of_ne c1.2 (Ne.symm a1)
    refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith [c1.1]) ?_
    rw [hinv, hac]; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [ite_eq_right c1] at hfa
  by_cases c2 : lam < -(π / 4) ∧ -(π / 2 + π / 4) ≤ lam
  · rw [ite_eq_left c2] at hfa
    have b1 := lt_of_le_of_ne c2.2 (Ne.symm a3)
    refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith [c2.1]) ?_
    rw [hinv, hac]; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [ite_eq_right c2] at hfa
  have c3 : π / 2 + π / 4 < lam ∨ lam < -(π / 2 + π / 4) := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    rcases lt_or_ge lam (π / 4) with g | g
    · rcases lt_or_ge lam (-(π / 4)) with g' | g'
      · exact c2 ⟨g', h.2⟩
      · exact c1 ⟨g, g'⟩
    · exact c0 ⟨g, h.1⟩
  rcases c3 with c3 | c3
  · rw [ite_eq_left (by linarith)] at hfa
    refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith) ?_
    rw [hinv, hac]; simp only
    rw [ite_eq_right (by linarith)]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · rw [ite_eq_right (by linarith)] at hfa
    refine go _ _ hfa (by rw [abs_lt]; constructor <;> linarith) ?_
    rw [hinv, hac]; simp only
    rw [ite_eq_left (by linarith)]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

end ProjModel.Gen.projections.qsc
