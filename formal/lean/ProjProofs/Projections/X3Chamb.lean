import ProjProofs.LemmasB
import ProjModel.Gen.projections.chamb.s02

/-! # `chamb`: three true distances, averaged -/

namespace ProjModel.X3Chamb

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-- The arc of great circle between two places of the unit sphere. -/
def arc (lam phi lam' phi' : ℝ) : ℝ := arccos (sin phi * sin phi' + cos phi * cos phi' * cos (lam' - lam))

def unitVector (lam phi : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[cos phi * cos lam, cos phi * sin lam, sin phi]

theorem x3_c_norm (lam phi : ℝ) : ‖unitVector lam phi‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_three]
  simp only [unitVector, Real.norm_eq_abs, sq_abs]
  show (cos phi * cos lam) ^ 2 + (cos phi * sin lam) ^ 2 + sin phi ^ 2 = 1
  linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi

theorem x3_c_angle (lam phi lam' phi' : ℝ) :
    InnerProductGeometry.angle (unitVector lam phi) (unitVector lam' phi') = arc lam phi lam' phi' := by
  unfold InnerProductGeometry.angle arc
  rw [x3_c_norm, x3_c_norm, mul_one, div_one, PiLp.inner_apply, Fin.sum_univ_three, cos_sub]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  show cos phi' * cos lam' * (cos phi * cos lam) + cos phi' * sin lam' * (cos phi * sin lam) + sin phi' * sin phi = _
  ring

/-- No arc is longer than the way round by a third place. -/
theorem x3_c_triangle (l p l' p' l'' p'' : ℝ) : arc l p l'' p'' ≤ arc l p l' p' + arc l' p' l'' p'' := by
  rw [← x3_c_angle, ← x3_c_angle, ← x3_c_angle]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem x3_c_symm (l p l' p' : ℝ) : arc l p l' p' = arc l' p' l p := by
  rw [← x3_c_angle, ← x3_c_angle, InnerProductGeometry.angle_comm]

/-! ## The functions of the file -/

theorem x3_c_tol : (1 : ℝ) < chamb.ONE_TOL := by show (1 : ℝ) < 1.00000000000001; norm_num

theorem x3_c_aacos {v : ℝ} (h : |v| ≤ 1) : chamb.aacos v = .ok (arccos v) := by
  unfold chamb.aacos
  num_goal
  by_cases h1 : 1 ≤ |v|
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (h.trans x3_c_tol.le))]
    by_cases h0 : v < 0
    · rw [abs_of_neg h0] at h1
      rw [ite_eq_left h0, arccos_of_le_neg_one (by linarith)]
    · rw [abs_of_nonneg (not_lt.mp h0)] at h1
      rw [ite_eq_right h0, arccos_of_one_le h1]
  · rw [ite_eq_right h1]

theorem x3_c_aasin {v : ℝ} (h : |v| ≤ 1) : chamb.aasin v = .ok (arcsin v) := by
  unfold chamb.aasin
  num_goal
  by_cases h1 : 1 ≤ |v|
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (h.trans x3_c_tol.le))]
    by_cases h0 : v < 0
    · rw [abs_of_neg h0] at h1
      rw [ite_eq_left h0, arcsin_of_le_neg_one (by linarith)]
    · rw [abs_of_nonneg (not_lt.mp h0)] at h1
      rw [ite_eq_right h0, arcsin_of_one_le h1]
  · rw [ite_eq_right h1]

theorem x3_c_product (p1 p2 l : ℝ) : |sin p1 * sin p2 + cos p1 * cos p2 * cos l| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ zero_le_one
  have h1 := sin_sq_add_cos_sq p1
  have h2 := sin_sq_add_cos_sq p2
  have h3 : cos l ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq l, sq_nonneg (sin l)]
  nlinarith [sq_nonneg (sin p1 * (cos p2 * cos l) - cos p1 * sin p2), mul_nonneg (sq_nonneg (cos p2)) (sub_nonneg.mpr h3)]

/-- `vect` answers the arc of great circle, near and far, and 0 up to `1e-9` radian. -/
theorem x3_c_vect_any (l1 p1 l2 p2 : ℝ) :
    ∃ az, chamb.vect (p2 - p1) (cos p1) (sin p1) (cos p2) (sin p2) (l2 - l1) =
      .ok (if 1.0e-9 < arc l1 p1 l2 p2 then arc l1 p1 l2 p2 else 0, az) := by
  have hv := x3_c_product p1 p2 (l2 - l1)
  unfold chamb.vect chamb.TOL arc at *
  num_goal
  set v := sin p1 * sin p2 + cos p1 * cos p2 * cos (l2 - l1) with hvd
  have hb := abs_le.mp hv
  have h0 : 0 ≤ arccos v := arccos_nonneg v
  by_cases hf : 1 < |p2 - p1| ∨ 1 < |l2 - l1|
  · simp only [ite_eq_left hf, x3_c_aacos hv, abs_of_nonneg h0]
    by_cases far : 1.0e-9 < arccos v
    · simp only [ite_eq_left far]; exact ⟨_, rfl⟩
    · simp only [ite_eq_right far]; exact ⟨_, rfl⟩
  · have hh : sin (1 / 2 * (p2 - p1)) * sin (1 / 2 * (p2 - p1)) + cos p1 * cos p2 * sin (1 / 2 * (l2 - l1)) *
        sin (1 / 2 * (l2 - l1)) = (1 - v) / 2 := by
      have e1 := cos_two_mul (1 / 2 * (p2 - p1))
      have e2 := cos_two_mul (1 / 2 * (l2 - l1))
      have e3 := sin_sq_add_cos_sq (1 / 2 * (p2 - p1))
      have e4 := sin_sq_add_cos_sq (1 / 2 * (l2 - l1))
      rw [show 2 * (1 / 2 * (p2 - p1)) = p2 - p1 by ring, cos_sub] at e1
      rw [show 2 * (1 / 2 * (l2 - l1)) = l2 - l1 by ring] at e2
      rw [hvd]
      linear_combination e3 + e1 / 2 + cos p1 * cos p2 * (e4 + e2 / 2)
    have h1 : 0 ≤ (1 - v) / 2 := by linarith
    have hs : √((1 - v) / 2) ≤ 1 := sqrt_le_one.mpr (by linarith)
    have hd : 2 * arcsin √((1 - v) / 2) = arccos v := by
      apply injOn_cos
      · exact ⟨by linarith [arcsin_nonneg.mpr (sqrt_nonneg ((1 - v) / 2))],
          by linarith [arcsin_le_pi_div_two √((1 - v) / 2)]⟩
      · exact ⟨h0, arccos_le_pi v⟩
      · rw [cos_arccos hb.1 hb.2, cos_two_mul, cos_sq', sin_arcsin (by linarith [sqrt_nonneg ((1 - v) / 2)]) hs,
          sq_sqrt h1]
        ring
    simp only [ite_eq_right hf, hh, x3_c_aasin (by rw [abs_of_nonneg (sqrt_nonneg _)]; exact hs), hd, abs_of_nonneg h0]
    by_cases far : 1.0e-9 < arccos v
    · simp only [ite_eq_left far]; exact ⟨_, rfl⟩
    · simp only [ite_eq_right far]; exact ⟨_, rfl⟩

theorem x3_c_vect (l1 p1 l2 p2 : ℝ) (far : 1.0e-9 < arc l1 p1 l2 p2) :
    ∃ az, chamb.vect (p2 - p1) (cos p1) (sin p1) (cos p2) (sin p2) (l2 - l1) = .ok (arc l1 p1 l2 p2, az) := by
  have h := x3_c_vect_any l1 p1 l2 p2
  rwa [ite_eq_left far] at h

/-- The cosine of the angle between the sides `b` and `c` of a plane triangle, `a` being the third side. -/
def corner (b c a : ℝ) : ℝ := 1 / 2 * (b * b + c * c - a * a) / (b * c)

theorem x3_c_corner {b c a : ℝ} (hb : 0 < b) (hc : 0 < c) (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    |corner b c a| ≤ 1 := by
  unfold corner
  rw [abs_div, abs_of_pos (mul_pos hb hc), div_le_one (mul_pos hb hc), abs_le]
  have ha : 0 ≤ a := by linarith
  constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ b + c - a) (by linarith : 0 ≤ b + c + a),
    mul_nonneg (by linarith : 0 ≤ a + c - b) (by linarith : 0 ≤ a + b - c)]

theorem x3_c_lc {b c a : ℝ} (h : |corner b c a| ≤ 1) : chamb.lc b c a = .ok (arccos (corner b c a)) := by
  unfold chamb.lc corner at *
  num_goal
  exact x3_c_aacos h

/-- At the distance `d` of a station in the direction that makes the angle of the triangle with the side `D` to the next
station, on one side or the other, the next station is at the distance `d'`. -/
theorem x3_c_side {D d d' t : ℝ} (hD : 0 < D) (hd : 0 < d) (h : |corner D d d'| ≤ 1)
    (ht : t = arccos (corner D d d') ∨ t = -arccos (corner D d d')) :
    (D - d * cos t) ^ 2 + (d * sin t) ^ 2 = d' ^ 2 := by
  have hb := abs_le.mp h
  have hc : cos t = corner D d d' := by
    rcases ht with rfl | rfl
    · exact cos_arccos hb.1 hb.2
    · rw [cos_neg]; exact cos_arccos hb.1 hb.2
  have hk : 2 * D * d * corner D d d' = D * D + d * d - d' * d' := by unfold corner; field_simp
  linear_combination d ^ 2 * sin_sq_add_cos_sq t - 2 * D * d * hc - hk

/-! ## The map -/

theorem x3_c_range : Rs.rangeI 0 3 = #[0, 1, 2] := by
  have h : (Rs.rangeI 0 3).toList = [0, 1, 2] := by unfold Rs.rangeI; simp [List.range_succ]
  exact Array.toList_inj.mp h

/-- The side of length `D` in the direction `β`, and the way `d` in the direction `β - t`. -/
theorem x3_c_turn (D d t β : ℝ) : (D * cos β - d * cos (β - t)) ^ 2 + (D * sin β - d * sin (β - t)) ^ 2 =
    (D - d * cos t) ^ 2 + (d * sin t) ^ 2 := by
  rw [cos_sub, sin_sub]
  linear_combination ((D - d * cos t) ^ 2 + (d * sin t) ^ 2) * sin_sq_add_cos_sq β

theorem x3_c_circle (d t : ℝ) (hd : 0 < d) : √((d * cos t) ^ 2 + (d * sin t) ^ 2) = d := by
  rw [show (d * cos t) ^ 2 + (d * sin t) ^ 2 = d ^ 2 by linear_combination d ^ 2 * sin_sq_add_cos_sq t, sqrt_sq hd.le]

/-- What `build` stores for the three control points: their places, the arcs from each to the next, and the triangle of
the plane that has these three arcs for sides. -/
structure ChambStored (o : chamb.Chamb ℝ) (a b c : chamb.Station ℝ) : Prop where
  station : o.station = #[a, b, c]
  a_place : a.cosphi = cos a.phi ∧ a.sinphi = sin a.phi
  b_place : b.cosphi = cos b.phi ∧ b.sinphi = sin b.phi
  c_place : c.cosphi = cos c.phi ∧ c.sinphi = sin c.phi
  ab : a.distance = arc a.lam a.phi b.lam b.phi
  bc : b.distance = arc b.lam b.phi c.lam c.phi
  ca : c.distance = arc c.lam c.phi a.lam a.phi
  apart : 0 < a.distance ∧ 0 < b.distance ∧ 0 < c.distance
  ax : a.x = -(1 / 2 * a.distance)
  bx : b.x = 1 / 2 * a.distance
  cx : c.x = a.x + c.distance * cos (arccos (corner a.distance c.distance b.distance))
  ay : a.y = c.distance * sin (arccos (corner a.distance c.distance b.distance))
  byy : b.y = a.y
  cy : c.y = 0
  ox : o.x = c.x
  oy : o.y = 2 * a.y
  beta_1 : o.beta_1 = arccos (corner a.distance b.distance c.distance)
  beta_2 : o.beta_2 = π - arccos (corner a.distance c.distance b.distance)

def gap (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- `chamb`: a place farther than `1e-9` radian from the three control points is always drawn, at the mean of three
points of the map; each of these is at the true distances of the place from two of the drawn control points, taken two
by two. -/
theorem x3_chamb_mean_of_true_distances (o : chamb.Chamb ℝ) (a b c : chamb.Station ℝ) (hb : ChambStored o a b c)
    (lam phi : ℝ) (fa : 1.0e-9 < arc a.lam a.phi lam phi) (fb : 1.0e-9 < arc b.lam b.phi lam phi)
    (fc : 1.0e-9 < arc c.lam c.phi lam phi) :
    ∃ p q r : ℝ × ℝ, o.forward lam phi = .ok ((p.1 + q.1 + r.1) / 3, (p.2 + q.2 + r.2) / 3) ∧
      gap p (a.x, a.y) = arc a.lam a.phi lam phi ∧ gap p (b.x, b.y) = arc b.lam b.phi lam phi ∧
      gap q (b.x, b.y) = arc b.lam b.phi lam phi ∧ gap q (c.x, c.y) = arc c.lam c.phi lam phi ∧
      gap r (c.x, c.y) = arc c.lam c.phi lam phi ∧ gap r (a.x, a.y) = arc a.lam a.phi lam phi := by
  obtain ⟨hst, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, dab, dbc, dca, ⟨D0, D1, D2⟩, hax, hbx, hcx, hay, hby, hcy, hox, hoy, hb1, hb2⟩ := hb
  obtain ⟨za, va⟩ := x3_c_vect a.lam a.phi lam phi fa
  obtain ⟨zb, vb⟩ := x3_c_vect b.lam b.phi lam phi fb
  obtain ⟨zc, vc⟩ := x3_c_vect c.lam c.phi lam phi fc
  rw [← a1, ← a2] at va
  rw [← b1, ← b2] at vb
  rw [← c1, ← c2] at vc
  have tab := x3_c_triangle a.lam a.phi b.lam b.phi lam phi
  have tab' := x3_c_triangle b.lam b.phi a.lam a.phi lam phi
  have tab'' := x3_c_triangle a.lam a.phi lam phi b.lam b.phi
  have tbc := x3_c_triangle b.lam b.phi c.lam c.phi lam phi
  have tbc' := x3_c_triangle c.lam c.phi b.lam b.phi lam phi
  have tbc'' := x3_c_triangle b.lam b.phi lam phi c.lam c.phi
  have tca := x3_c_triangle c.lam c.phi a.lam a.phi lam phi
  have tca' := x3_c_triangle a.lam a.phi c.lam c.phi lam phi
  have tca'' := x3_c_triangle c.lam c.phi lam phi a.lam a.phi
  have t1 := x3_c_triangle a.lam a.phi c.lam c.phi b.lam b.phi
  have t2 := x3_c_triangle c.lam c.phi b.lam b.phi a.lam a.phi
  have t3 := x3_c_triangle b.lam b.phi a.lam a.phi c.lam c.phi
  rw [x3_c_symm lam phi] at tab'' tbc'' tca''
  rw [x3_c_symm b.lam b.phi a.lam a.phi] at tab' t2 t3
  rw [x3_c_symm c.lam c.phi b.lam b.phi] at tbc' t1 t2
  rw [x3_c_symm a.lam a.phi c.lam c.phi] at tca' t1 t3
  rw [← dab] at tab tab' tab'' t1 t2 t3
  rw [← dbc] at tbc tbc' tbc'' t1 t2 t3
  rw [← dca] at tca tca' tca'' t1 t2 t3
  clear dab dbc dca
  generalize arc a.lam a.phi lam phi = da at *
  generalize arc b.lam b.phi lam phi = db at *
  generalize arc c.lam c.phi lam phi = dc at *
  have pa : 0 < da := lt_trans (by norm_num) fa
  have pb : 0 < db := lt_trans (by norm_num) fb
  have pc : 0 < dc := lt_trans (by norm_num) fc
  have kab := x3_c_corner D0 pa (by linarith : db ≤ a.distance + da) (by linarith) (by linarith)
  have kbc := x3_c_corner D1 pb (by linarith : dc ≤ b.distance + db) (by linarith) (by linarith)
  have kca := x3_c_corner D2 pc (by linarith : da ≤ c.distance + dc) (by linarith) (by linarith)
  have k0 := x3_c_corner D0 D2 (by linarith : b.distance ≤ a.distance + c.distance) (by linarith) (by linarith)
  have k1 := x3_c_corner D0 D1 (by linarith : c.distance ≤ a.distance + b.distance) (by linarith) (by linarith)
  have run : ∃ ta tb tc : ℝ, (ta = arccos (corner a.distance da db) ∨ ta = -arccos (corner a.distance da db)) ∧
      (tb = arccos (corner b.distance db dc) ∨ tb = -arccos (corner b.distance db dc)) ∧
      (tc = arccos (corner c.distance dc da) ∨ tc = -arccos (corner c.distance dc da)) ∧
      o.forward lam phi = .ok ((o.x + da * cos ta - db * cos (o.beta_1 - tb) + dc * cos (o.beta_2 - tc)) * (1 / 3),
        (o.y - da * sin ta - db * sin (o.beta_1 - tb) + dc * sin (o.beta_2 - tc)) * (1 / 3)) := by
    have s0 : ∀ (u v w x : ℝ × ℝ), Rs.setIdx #[u, v, w] 0 x = #[x, v, w] := fun _ _ _ _ => rfl
    have s1 : ∀ (u v w x : ℝ × ℝ), Rs.setIdx #[u, v, w] 1 x = #[u, x, w] := fun _ _ _ _ => rfl
    have s2 : ∀ (u v w x : ℝ × ℝ), Rs.setIdx #[u, v, w] 2 x = #[u, v, x] := fun _ _ _ _ => rfl
    have i0 : ∀ (β : Type) [Inhabited β] (u v w : β), Rs.idx #[u, v, w] 0 = u := fun _ _ _ _ _ => rfl
    have i1 : ∀ (β : Type) [Inhabited β] (u v w : β), Rs.idx #[u, v, w] 1 = v := fun _ _ _ _ _ => rfl
    have i2 : ∀ (β : Type) [Inhabited β] (u v w : β), Rs.idx #[u, v, w] 2 = w := fun _ _ _ _ _ => rfl
    have hr : (Array.replicate (Int.toNat 3) ((0 : ℝ), (0 : ℝ))) = #[(0, 0), (0, 0), (0, 0)] := rfl
    have hR : Rs.rangeI 0 3 = #[0, 1, 2] := x3_c_range
    have hl : (Array.mapIdx (fun k x => ((k : Int), x)) #[a, b, c]).toList = [(0, a), (1, b), (2, c)] := by simp
    unfold chamb.Chamb.forward chamb.THIRD
    num_goal
    rw [hst, hr, hR]
    simp only [show (3.0 : ℝ) = 3 by norm_num]
    simp only [← Array.forIn_toList]
    rw [hl]
    simp only [List.forIn_cons, List.forIn_nil, va, vb, vc, bind, Except.bind, pure, Except.pure, pa.ne', pb.ne', pc.ne',
      ite_false, s0, s1, s2, i0, i1, i2]
    have n1 : ((0 : ℤ) = 2) = False := by simp
    have n2 : ((1 : ℤ) = 2) = False := by simp
    have n3 : ((0 : ℤ) = 1) = False := by simp
    have n4 : ((1 : ℤ) = 0) = False := by simp
    have n5 : ((2 : ℤ) = 0) = False := by simp
    have n6 : ((2 : ℤ) = 1) = False := by simp
    have n7 : (0 : ℤ) + 1 = 1 := rfl
    have n8 : (1 : ℤ) + 1 = 2 := rfl
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, ite_true, ite_false, i0, i1, i2, x3_c_lc kab, x3_c_lc kbc, x3_c_lc kca]
    split_ifs <;> refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl
  obtain ⟨ta, tb, tc, ha, hbb, hc, hrun⟩ := run
  have b0 := abs_le.mp k0
  have b1' := abs_le.mp k1
  have q0 : 2 * a.distance * c.distance * corner a.distance c.distance b.distance =
      a.distance ^ 2 + c.distance ^ 2 - b.distance ^ 2 := by unfold corner; field_simp
  have q1 : 2 * a.distance * b.distance * corner a.distance b.distance c.distance =
      a.distance ^ 2 + b.distance ^ 2 - c.distance ^ 2 := by unfold corner; field_simp
  have base : c.distance * corner a.distance c.distance b.distance + b.distance * corner a.distance b.distance c.distance =
      a.distance := by
    have : 2 * a.distance * (c.distance * corner a.distance c.distance b.distance +
        b.distance * corner a.distance b.distance c.distance) = 2 * a.distance * a.distance := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have cb0 := cos_arccos b0.1 b0.2
  have cb1 := cos_arccos b1'.1 b1'.2
  have sb0 : 0 ≤ sin (arccos (corner a.distance c.distance b.distance)) :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have sb1 : 0 ≤ sin (arccos (corner a.distance b.distance c.distance)) :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have height : c.distance * sin (arccos (corner a.distance c.distance b.distance)) =
      b.distance * sin (arccos (corner a.distance b.distance c.distance)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sin_sq, sin_sq, cb0, cb1]
    have e : b.distance * corner a.distance b.distance c.distance = a.distance -
      c.distance * corner a.distance c.distance b.distance := by linarith
    linear_combination (b.distance * corner a.distance b.distance c.distance + a.distance -
      c.distance * corner a.distance c.distance b.distance) * e - q0
  rw [← hb1] at height cb1
  rw [cb0] at hcx
  refine ⟨(a.x + da * cos ta, a.y - da * sin ta), (b.x - db * cos (o.beta_1 - tb), b.y - db * sin (o.beta_1 - tb)),
    (c.x + dc * cos (o.beta_2 - tc), c.y + dc * sin (o.beta_2 - tc)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]
    simp only [Except.ok.injEq, Prod.mk.injEq]
    rw [hox, hoy, hby, hcy, hbx, hax]
    constructor <;> ring
  · unfold gap; simp only
    refine Eq.trans ?_ (x3_c_circle da ta pa); congr 1; ring
  · unfold gap; simp only
    refine Eq.trans ?_ (sqrt_sq pb.le)
    rw [← x3_c_side D0 pa kab ha, hby, hax, hbx]; congr 1; ring
  · unfold gap; simp only
    refine Eq.trans ?_ (x3_c_circle db (o.beta_1 - tb) pb); congr 1; ring
  · unfold gap; simp only
    refine Eq.trans ?_ (sqrt_sq pc.le)
    rw [← x3_c_side D1 pb kbc hbb, ← x3_c_turn b.distance db tb o.beta_1, cb1, hcy, hby, hay, height,
      hcx, hbx, hax]
    congr 1
    linear_combination (-(a.distance - c.distance * corner a.distance c.distance b.distance +
      b.distance * corner a.distance b.distance c.distance - 2 * db * cos (o.beta_1 - tb))) * base
  · unfold gap; simp only
    refine Eq.trans ?_ (x3_c_circle dc (o.beta_2 - tc) pc); congr 1; ring
  · unfold gap; simp only
    refine Eq.trans ?_ (sqrt_sq pa.le)
    rw [← x3_c_side D2 pc kca hc, ← x3_c_turn c.distance dc tc o.beta_2, hcy, hay, hcx]
    rw [hb2, cos_pi_sub, sin_pi_sub, cb0]
    congr 1; ring

/-- `+proj=chamb`, from its parameters: `lat_1`, `lon_1` ... as the readers give them, the longitudes counted from `lon_0`.
Every step built holds constants for which the theorem above is true. -/
theorem x3_chamb_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (p1 l1 p2 l2 p3 l3 : Option ℝ) (r1 : Gen.engine.Params.radians params "lat_1" = .ok p1)
    (r2 : Gen.engine.Params.radians params "lon_1" = .ok l1) (r3 : Gen.engine.Params.radians params "lat_2" = .ok p2)
    (r4 : Gen.engine.Params.radians params "lon_2" = .ok l2) (r5 : Gen.engine.Params.radians params "lat_3" = .ok p3)
    (r6 : Gen.engine.Params.radians params "lon_3" = .ok l3)
    (hb : chamb.build "chamb" params frame = .ok (some step)) :
    ∃ (o : chamb.Chamb ℝ) (a b c : chamb.Station ℝ), step = Gen.engine.classic_step frame o.toKernel ∧
      ChambStored o a b c ∧
      a.phi = p1.getD 0 ∧ a.lam = Gen.angle.adjlon (l1.getD 0 - frame.lam0) ∧
      b.phi = p2.getD 0 ∧ b.lam = Gen.angle.adjlon (l2.getD 0 - frame.lam0) ∧
      c.phi = p3.getD 0 ∧ c.lam = Gen.angle.adjlon (l3.getD 0 - frame.lam0) := by
  have s0 : ∀ (u v w x : chamb.Station ℝ), Rs.setIdx #[u, v, w] 0 x = #[x, v, w] := fun _ _ _ _ => rfl
  have s1 : ∀ (u v w x : chamb.Station ℝ), Rs.setIdx #[u, v, w] 1 x = #[u, x, w] := fun _ _ _ _ => rfl
  have s2 : ∀ (u v w x : chamb.Station ℝ), Rs.setIdx #[u, v, w] 2 x = #[u, v, x] := fun _ _ _ _ => rfl
  have i0 : ∀ (β : Type) [Inhabited β] (u v w : β), Rs.idx #[u, v, w] 0 = u := fun _ _ _ _ _ => rfl
  have i1 : ∀ (β : Type) [Inhabited β] (u v w : β), Rs.idx #[u, v, w] 1 = v := fun _ _ _ _ _ => rfl
  have i2 : ∀ (β : Type) [Inhabited β] (u v w : β), Rs.idx #[u, v, w] 2 = w := fun _ _ _ _ _ => rfl
  have hr : ∀ v : chamb.Station ℝ, Array.replicate (Int.toNat 3) v = #[v, v, v] := fun _ => rfl
  have hn : ∀ u v w : chamb.Station ℝ, Rs.rangeI 0 (Int.ofNat (#[u, v, w] : Array _).size) = #[0, 1, 2] :=
    fun _ _ _ => x3_c_range
  have n1 : ((0 : ℤ) = 2) = False := by simp
  have n2 : ((1 : ℤ) = 2) = False := by simp
  have n7 : (0 : ℤ) + 1 = 1 := rfl
  have n8 : (1 : ℤ) + 1 = 2 := rfl
  unfold chamb.build at hb
  simp only [ne_eq, not_true_eq_false, ite_false, hr, hn, x3_c_range, ← Array.forIn_toList, List.forIn_cons,
    List.forIn_nil, bind, Except.bind, pure, Except.pure, i0, i1, i2, s0, s1, s2, r1, r2, r3, r4, r5, r6, n1, n2, n7, n8,
    ite_true] at hb
  num_at hb
  obtain ⟨q1, hq1⟩ : ∃ q, p1.getD 0 = q := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, Gen.angle.adjlon (l1.getD 0 - frame.lam0) = m := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, p2.getD 0 = q := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m, Gen.angle.adjlon (l2.getD 0 - frame.lam0) = m := ⟨_, rfl⟩
  obtain ⟨q3, hq3⟩ : ∃ q, p3.getD 0 = q := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m, Gen.angle.adjlon (l3.getD 0 - frame.lam0) = m := ⟨_, rfl⟩
  simp only [hq1, hq2, hq3, hm1, hm2, hm3] at hb ⊢
  obtain ⟨z1, v1⟩ := x3_c_vect_any m1 q1 m2 q2
  obtain ⟨z2, v2⟩ := x3_c_vect_any m2 q2 m3 q3
  obtain ⟨z3, v3⟩ := x3_c_vect_any m3 q3 m1 q1
  have near : ∀ {l p l' p' : ℝ}, ¬ (if 1.0e-9 < arc l p l' p' then arc l p l' p' else 0) = 0 →
      0 < arc l p l' p' ∧ (if 1.0e-9 < arc l p l' p' then arc l p l' p' else 0) = arc l p l' p' := by
    intro l p l' p' h
    by_cases f : 1.0e-9 < arc l p l' p'
    · exact ⟨lt_trans (by norm_num) f, ite_eq_left f⟩
    · exact absurd (ite_eq_right f) h
  simp only [v1, Except.mapError] at hb
  by_cases h1 : (if 1.0e-9 < arc m1 q1 m2 q2 then arc m1 q1 m2 q2 else 0) = 0
  · simp only [h1, ite_true] at hb; cases hb
  simp only [h1, ite_false, i1, i2, s1, v2] at hb
  by_cases h2 : (if 1.0e-9 < arc m2 q2 m3 q3 then arc m2 q2 m3 q3 else 0) = 0
  · simp only [h2, ite_true] at hb; cases hb
  simp only [h2, ite_false, i0, i2, s2, v3] at hb
  by_cases h3 : (if 1.0e-9 < arc m3 q3 m1 q1 then arc m3 q3 m1 q1 else 0) = 0
  · simp only [h3, ite_true] at hb; cases hb
  simp only [h3, ite_false, i0, i1, i2, s0, s1, s2] at hb
  obtain ⟨d1, e1⟩ := near h1
  obtain ⟨d2, e2⟩ := near h2
  obtain ⟨d3, e3⟩ := near h3
  have t1 := x3_c_triangle m1 q1 m3 q3 m2 q2
  have t2 := x3_c_triangle m3 q3 m2 q2 m1 q1
  have t3 := x3_c_triangle m2 q2 m1 q1 m3 q3
  rw [x3_c_symm m1 q1 m3 q3, x3_c_symm m3 q3 m2 q2] at t1
  rw [x3_c_symm m3 q3 m2 q2, x3_c_symm m2 q2 m1 q1] at t2
  rw [x3_c_symm m2 q2 m1 q1, x3_c_symm m1 q1 m3 q3] at t3
  have c0 := x3_c_corner d1 d3 (by linarith : arc m2 q2 m3 q3 ≤ _) (by linarith) (by linarith)
  have c1 := x3_c_corner d1 d2 (by linarith : arc m3 q3 m1 q1 ≤ _) (by linarith) (by linarith)
  simp only [e1, e2, e3, x3_c_lc c0, x3_c_lc c1, Except.ok.injEq, Option.some.injEq] at hb
  refine ⟨_, _, _, _, hb.symm, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [and_self, d1, d2, d3]

end

end ProjModel.X3Chamb
