import ProjProofs.Projections.Healpix

/-! # `rhealpix`: the polar triangles assembled into squares, and taken apart -/

namespace ProjModel.Gen.projections.healpix

open Real LemmasB

/-- The abscissa of the tip of the triangle `c`. -/
noncomputable def tip (c : ℤ) : ℝ := -3 * (π / 4) + c * (π / 2)

/-- The turn of `k` right angles. -/
def turn (k : ℤ) (d : ℝ × ℝ) : ℝ × ℝ :=
  if k % 4 = 0 then d else if k % 4 = 1 then (-d.2, d.1) else if k % 4 = 2 then (-d.1, -d.2) else (d.2, -d.1)

theorem n5 : (5.0 : ℝ) = 5 := by norm_num

theorem eps_pos : (0 : ℝ) < EPS := by show (0 : ℝ) < 1.0e-15; norm_num

theorem rot_turn (k : ℤ) (h0 : -3 ≤ k) (h1 : k ≤ 3) (dx dy : ℝ) :
    (Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 0) 0 * dx +
      Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 0) 1 * dy,
      Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 1) 0 * dx +
      Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 1) 1 * dy) = turn k (dx, dy) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals
    simp only [rotate_index, ROT, turn]
    norm_num [Rs.idx]

theorem turn_back (k : ℤ) (d : ℝ × ℝ) : turn (-k) (turn k d) = d := by
  obtain h | h | h | h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  · have h' : -k % 4 = 0 := by omega
    simp [turn, h, h']
  · have h' : -k % 4 = 3 := by omega
    simp [turn, h, h']
  · have h' : -k % 4 = 2 := by omega
    simp [turn, h, h']
  · have h' : -k % 4 = 1 := by omega
    simp [turn, h, h']

/-- The forward finds the triangle of a point: the one whose tip is within `π/4`. -/
theorem cap_forward {x y : ℝ} {ns ss c : ℤ} (h0 : 0 ≤ c) (h1 : c ≤ 3) (hx : |x - tip c| < π / 4) :
    (π / 4 < y → get_cap x y ns ss false = { cn := c, x := tip c, y := π / 2, region := .North }) ∧
      (y < -(π / 4) → get_cap x y ns ss false = { cn := c, x := tip c, y := -(π / 2), region := .South }) := by
  have hp := pi_pos
  have hm := abs_lt.mp hx
  have key : (if x < -(π / 2) then ((0 : ℤ), -3 * (π / 4)) else if x < 0 then (1, -(π / 4)) else
      if x < π / 2 then (2, π / 4) else (3, 3 * (π / 4))) = (c, tip c) := by
    unfold tip at hm ⊢
    obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    · push_cast at hm ⊢
      rw [ite_eq_left (by linarith)]; simp
    · push_cast at hm ⊢
      rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      refine Prod.ext rfl ?_; simp only; ring
    · push_cast at hm ⊢
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
      refine Prod.ext rfl ?_; simp only; ring
    · push_cast at hm ⊢
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
      refine Prod.ext rfl ?_; simp only; ring
  constructor
  · intro hy
    unfold get_cap
    simp only [Id.run, pure, Bool.false_eq_true, not_false_eq_true, ite_true]
    num_goal
    simp only [n3, ite_eq_left hy, key]
  · intro hy
    unfold get_cap
    simp only [Id.run, pure, Bool.false_eq_true, not_false_eq_true, ite_true]
    num_goal
    simp only [n3, ite_eq_right (show ¬ π / 4 < y by linarith), ite_eq_left hy, key]

/-- The triangle a point of a square comes from, `(X, Y)` being its place about the middle of the square: the quarter
of the square, but within `EPS` of its diagonals. -/
theorem cap_inverse_north {X Y : ℝ} {ns ss j : ℤ} (hj0 : 0 ≤ j) (hj1 : j ≤ 3) (hY : -(π / 4) < Y)
    (h : |(turn (-j) (X, Y)).1| + EPS < -(turn (-j) (X, Y)).2) (h0 : 0 ≤ ns) (h1 : ns ≤ 3) :
    get_cap (X + tip ns) (Y + π / 2) ns ss true =
      { cn := (ns + j) % 4, x := tip ns, y := π / 2, region := .North } := by
  have hE := eps_pos
  have hp := pi_pos
  unfold get_cap
  simp only [Id.run, pure, not_true_eq_false, ite_false]
  num_goal
  have e : X + tip ns - ns * (π / 2) = X - 3 * (π / 4) := by unfold tip; ring
  have ht : -3 * (π / 4) + ns * (π / 2) = tip ns := rfl
  simp only [n3, n5, e, ht, ite_eq_left (show π / 4 < Y + π / 2 by linarith)]
  have tm : ∀ i : ℤ, 0 ≤ i → Int.tmod (ns + i) 4 = (ns + i) % 4 := fun i hi => Int.tmod_eq_emod_of_nonneg (by omega)
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · have h' : |X| + EPS < -Y := by simpa [turn] using h
    have := abs_le.mp (le_refl |X|)
    rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]),
      ite_eq_right (fun h => by linarith [h.2])]
    rw [add_zero, Int.emod_eq_of_lt h0 (by omega)]
  · have h' : |Y| + EPS < X := by simpa [turn] using h
    have := abs_le.mp (le_refl |Y|)
    rw [ite_eq_left ⟨by linarith, by linarith⟩, tm 1 (by norm_num)]
  · have h' : |X| + EPS < Y := by simpa [turn] using h
    have := abs_le.mp (le_refl |X|)
    rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_left ⟨by linarith, by linarith⟩, tm 2 (by norm_num)]
  · have h' : |Y| + EPS < -X := by simpa [turn] using h
    have := abs_le.mp (le_refl |Y|)
    rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]),
      ite_eq_left ⟨by linarith, by linarith⟩, tm 3 (by norm_num)]

theorem cap_inverse_south {X Y : ℝ} {ns ss j : ℤ} (hj0 : 0 ≤ j) (hj1 : j ≤ 3) (hY : Y < π / 4)
    (h : |(turn j (X, Y)).1| + EPS < (turn j (X, Y)).2) (h0 : 0 ≤ ss) (h1 : ss ≤ 3) :
    get_cap (X + tip ss) (Y - π / 2) ns ss true =
      { cn := (ss + j) % 4, x := tip ss, y := -(π / 2), region := .South } := by
  have hE := eps_pos
  have hp := pi_pos
  unfold get_cap
  simp only [Id.run, pure, not_true_eq_false, ite_false]
  num_goal
  have e : X + tip ss - ss * (π / 2) = X - 3 * (π / 4) := by unfold tip; ring
  have ht : -3 * (π / 4) + ss * (π / 2) = tip ss := rfl
  simp only [n3, n5, e, ht, ite_eq_right (show ¬ π / 4 < Y - π / 2 by linarith),
    ite_eq_left (show Y - π / 2 < -(π / 4) by linarith)]
  have tm : ∀ i : ℤ, 0 ≤ i → Int.tmod (ss + i) 4 = (ss + i) % 4 := fun i hi => Int.tmod_eq_emod_of_nonneg (by omega)
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · have h' : |X| + EPS < Y := by simpa [turn] using h
    have := abs_le.mp (le_refl |X|)
    rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]),
      ite_eq_right (fun h => by linarith [h.2])]
    rw [add_zero, Int.emod_eq_of_lt h0 (by omega)]
  · have h' : |Y| + EPS < X := by simpa [turn] using h
    have := abs_le.mp (le_refl |Y|)
    rw [ite_eq_left ⟨by linarith, by linarith⟩, tm 1 (by norm_num)]
  · have h' : |X| + EPS < -Y := by simpa [turn] using h
    have := abs_le.mp (le_refl |X|)
    rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_left ⟨by linarith, by linarith⟩, tm 2 (by norm_num)]
  · have h' : |Y| + EPS < -X := by simpa [turn] using h
    have := abs_le.mp (le_refl |Y|)
    rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]),
      ite_eq_left ⟨by linarith, by linarith⟩, tm 3 (by norm_num)]

theorem turn_mod (j k : ℤ) (h : j % 4 = k % 4) (d : ℝ × ℝ) : turn j d = turn k d := by unfold turn; rw [h]

theorem turn_bound (k : ℤ) (d : ℝ × ℝ) (B : ℝ) (h1 : |d.1| < B) (h2 : |d.2| < B) :
    |(turn k d).1| < B ∧ |(turn k d).2| < B := by
  unfold turn
  split_ifs <;> simp [h1, h2]

/-- What `combine_caps` makes of a point once its triangle is known. -/
theorem combine_south {x y : ℝ} {ns ss c : ℤ} {b : Bool} (h : get_cap x y ns ss b =
    { cn := c, x := tip c, y := -(π / 2), region := .South } ∨ b = true ∧ get_cap x y ns ss b =
    { cn := c, x := tip ss, y := -(π / 2), region := .South }) (c0 : 0 ≤ c) (c1 : c ≤ 3) (s0 : 0 ≤ ss) (s1 : ss ≤ 3) :
    (b = false → combine_caps x y ns ss b = ((turn (-(c - ss)) (x - tip c, y - -(π / 2))).1 + tip ss,
        (turn (-(c - ss)) (x - tip c, y - -(π / 2))).2 + -(π / 2))) ∧
      (get_cap x y ns ss b = { cn := c, x := tip ss, y := -(π / 2), region := .South } → b = true →
        combine_caps x y ns ss b = ((turn (c - ss) (x - tip ss, y - -(π / 2))).1 + tip c,
          (turn (c - ss) (x - tip ss, y - -(π / 2))).2 + -(π / 2))) := by
  have htip : ∀ i : ℤ, -3 * (π / 4) + i * (π / 2) = tip i := fun _ => rfl
  constructor
  · intro hb
    subst hb
    rcases h with h | ⟨h, -⟩
    · rw [← rot_turn (-(c - ss)) (by omega) (by omega)]
      unfold combine_caps
      simp only [Id.run, pure, h, reduceCtorEq, ite_false, Bool.false_eq_true]
      num_goal
      simp only [n3, htip]
    · cases h
  · intro h hb
    subst hb
    rw [← rot_turn (c - ss) (by omega) (by omega)]
    unfold combine_caps
    simp only [Id.run, pure, h, reduceCtorEq, ite_false, ite_true]
    num_goal
    simp only [n3, htip]

theorem combine_north_forward {x y : ℝ} {ns ss c : ℤ} (h : get_cap x y ns ss false =
    { cn := c, x := tip c, y := π / 2, region := .North }) (c0 : 0 ≤ c) (c1 : c ≤ 3) (s0 : 0 ≤ ns) (s1 : ns ≤ 3) :
    combine_caps x y ns ss false = ((turn (c - ns) (x - tip c, y - π / 2)).1 + tip ns,
        (turn (c - ns) (x - tip c, y - π / 2)).2 + π / 2) := by
  have htip : ∀ i : ℤ, -3 * (π / 4) + i * (π / 2) = tip i := fun _ => rfl
  rw [← rot_turn (c - ns) (by omega) (by omega)]
  unfold combine_caps
  simp only [Id.run, pure, h, reduceCtorEq, ite_false, ite_true, Bool.false_eq_true]
  num_goal
  simp only [n3, htip]

theorem combine_north_inverse {x y : ℝ} {ns ss c : ℤ} (h : get_cap x y ns ss true =
    { cn := c, x := tip ns, y := π / 2, region := .North }) (c0 : 0 ≤ c) (c1 : c ≤ 3) (s0 : 0 ≤ ns) (s1 : ns ≤ 3) :
    combine_caps x y ns ss true = ((turn (-(c - ns)) (x - tip ns, y - π / 2)).1 + tip c,
        (turn (-(c - ns)) (x - tip ns, y - π / 2)).2 + π / 2) := by
  have htip : ∀ i : ℤ, -3 * (π / 4) + i * (π / 2) = tip i := fun _ => rfl
  rw [← rot_turn (-(c - ns)) (by omega) (by omega)]
  unfold combine_caps
  simp only [Id.run, pure, h, reduceCtorEq, ite_false, ite_true]
  num_goal
  simp only [n3, htip]

/-- The four polar triangles of a hemisphere go into one square and come back to their place, for the sixteen places of
the two squares: every point of a triangle, but within `EPS` of its two sides, and every point of the equatorial band. -/
theorem caps_round_trip {x y : ℝ} {ns ss : ℤ} (n0 : 0 ≤ ns) (n1 : ns ≤ 3) (s0 : 0 ≤ ss) (s1 : ss ≤ 3)
    (h : |y| ≤ π / 4 ∨ π / 4 < |y| ∧ ∃ c : ℤ, 0 ≤ c ∧ c ≤ 3 ∧ |x - tip c| + EPS < π / 2 - |y|) :
    let p := combine_caps x y ns ss false
    combine_caps p.1 p.2 ns ss true = (x, y) := by
  have hE := eps_pos
  have hp := pi_pos
  have band : ∀ b : Bool, |y| ≤ π / 4 → combine_caps x y ns ss b = (x, y) := by
    intro b hy
    have hm := abs_le.mp hy
    have : get_cap x y ns ss b = { cn := 0, x := x, y := y, region := .Equatorial } := by
      unfold get_cap
      simp only [Id.run, pure]
      num_goal
      cases b
      · simp only [Bool.false_eq_true, not_false_eq_true, ite_true, ite_eq_right (not_lt.mpr hm.2),
          ite_eq_right (not_lt.mpr hm.1)]
      · simp only [not_true_eq_false, ite_false, ite_eq_right (not_lt.mpr hm.2), ite_eq_right (not_lt.mpr hm.1)]
    unfold combine_caps
    simp only [Id.run, pure, this, ite_true]
  intro p
  rcases h with hy | ⟨hy, c, c0, c1, hc⟩
  · have : p = (x, y) := band false hy
    rw [this]; exact band true hy
  have hx : |x - tip c| < π / 4 := by linarith
  have hm := abs_lt.mp hx
  have hF := cap_forward (y := y) (ns := ns) (ss := ss) c0 c1 hx
  rcases lt_or_ge y 0 with hy0 | hy0
  · -- South
    rw [abs_of_neg hy0] at hy hc
    have hback := turn_back (-(c - ss)) (x - tip c, y - -(π / 2))
    rw [neg_neg] at hback
    have hB := turn_bound (-(c - ss)) (x - tip c, y - -(π / 2)) (π / 4) hx
      (by simp only; rw [abs_lt]; constructor <;> linarith [abs_nonneg (x - tip c)])
    have hf : p = _ := (combine_south (.inl (hF.2 (by linarith))) c0 c1 s0 s1).1 rfl
    generalize turn (-(c - ss)) (x - tip c, y - -(π / 2)) = d at hback hB hf
    obtain ⟨X, Y⟩ := d
    have hi := cap_inverse_south (X := X) (Y := Y) (ns := ns) (ss := ss) (j := (c - ss) % 4) (by omega) (by omega)
      (abs_lt.mp hB.2).2 (by
        rw [turn_mod _ (c - ss) (by omega), hback]
        simp only
        linarith) s0 s1
    have hcn : (ss + (c - ss) % 4) % 4 = c := by omega
    rw [hcn] at hi
    rw [hf]
    simp only [← sub_eq_add_neg Y]
    rw [(combine_south (.inr ⟨rfl, hi⟩) c0 c1 s0 s1).2 hi rfl]
    rw [add_sub_cancel_right, show Y - π / 2 - -(π / 2) = Y by ring, hback]
    simp
  · -- North
    rw [abs_of_nonneg hy0] at hy hc
    have hback := turn_back (c - ns) (x - tip c, y - π / 2)
    have hB := turn_bound (c - ns) (x - tip c, y - π / 2) (π / 4) hx
      (by simp only; rw [abs_lt]; constructor <;> linarith [abs_nonneg (x - tip c)])
    have hf : p = _ := combine_north_forward (hF.1 hy) c0 c1 n0 n1
    generalize turn (c - ns) (x - tip c, y - π / 2) = d at hback hB hf
    obtain ⟨X, Y⟩ := d
    have hi := cap_inverse_north (X := X) (Y := Y) (ns := ns) (ss := ss) (j := (c - ns) % 4) (by omega) (by omega)
      (abs_lt.mp hB.2).1 (by
        rw [turn_mod _ (-(c - ns)) (by omega), hback]
        simp only
        linarith) n0 n1
    have hcn : (ns + (c - ns) % 4) % 4 = c := by omega
    rw [hcn] at hi
    rw [hf]
    simp only
    rw [combine_north_inverse hi c0 c1 n0 n1, add_sub_cancel_right, add_sub_cancel_right, hback]
    simp

/-- `rhealpix`, sphere or ellipsoid, for the sixteen places of the squares: when the inverse answers the forward of a
point of the band, or of a cap farther than `EPS` from the meridians that bound the four triangles, the longitude is
exact and the latitude is the authalic inverse of the authalic latitude. -/
theorem Rhealpix.back (self : Healpix ℝ) (hr : self.rhealpix = true) (hR : self.radius ≠ 0) (n0 : 0 ≤ self.north_square)
    (n1 : self.north_square ≤ 3) (s0 : 0 ≤ self.south_square) (s1 : self.south_square ≤ 3) {lam phi x y : ℝ}
    (h1 : -π ≤ lam) (h2 : lam ≤ π) (hp : |Healpix.auth_forward self phi| < π / 2) (q : ℝ × ℝ)
    (hq : q = healpix_sphere lam (Healpix.auth_forward self phi))
    (h : |q.2| ≤ π / 4 ∨ π / 4 < |q.2| ∧ ∃ c : ℤ, 0 ≤ c ∧ c ≤ 3 ∧ |q.1 - tip c| + EPS < π / 2 - |q.2|) (p : ℝ × ℝ)
    (ok : Healpix.forward self lam phi = .ok (x, y)) (back : Healpix.inverse self x y = .ok p) :
    p = (lam, Healpix.auth_inverse self (Healpix.auth_forward self phi)) := by
  have hs := sphere_round_trip h1 h2 hp
  rw [← hq] at hs
  have hc := caps_round_trip n0 n1 s0 s1 h
  unfold Healpix.forward at ok
  simp only [hr, ite_true, ← hq, Except.ok.injEq, Prod.mk.injEq] at ok
  have e1 : x / self.radius = (combine_caps q.1 q.2 self.north_square self.south_square false).1 := by
    rw [← ok.1]; exact mul_div_cancel_right₀ _ hR
  have e2 : y / self.radius = (combine_caps q.1 q.2 self.north_square self.south_square false).2 := by
    rw [← ok.2]; exact mul_div_cancel_right₀ _ hR
  simp only [← e1, ← e2] at hc
  unfold Healpix.inverse at back
  simp only [bind, Except.bind, pure, Except.pure, hr, ite_true, ndiv, hc, hs] at back
  split at back
  · cases back
  · simp only [Except.ok.injEq] at back
    exact back.symm

end ProjModel.Gen.projections.healpix
