import ProjProofs.Reals
import ProjModel.Gen.projections.interrupted.s02
import ProjModel.Gen.projections.healpix.s01

/-! # `interrupted`: the round trip inside a gore. `healpix`: the equatorial band is in the image -/

namespace ProjModel.Gen.projections

open Real ProjModel.Gen.engine

namespace interrupted

/-- When the point is found in the same gore on the ground and on the map, the interrupted projection comes back as its base
projection does: the longitude is given back when it lies between the borders of the gore, and refused when it does not. -/
theorem Interrupted.pb_round_trip (self : Interrupted ℝ) (lam phi : ℝ) (i : ℤ) (X Y : ℝ) (ha : self.ra * self.a = 1)
    (hi : gore_index self.lam_borders lam = some i)
    (hf : self.base.forward (Coord.xy (lam - Rs.idx self.lam_centers i) phi) = .ok (Coord.xy X Y))
    (hb : self.base.inverse (Coord.xy X Y) = .ok (Coord.xy (lam - Rs.idx self.lam_centers i) phi))
    (hx : gore_index self.x_borders (X * self.ra + Rs.idx self.x_centers i) = some i)
    (west : (if i = 0 then -π else Rs.idx self.lam_borders (i - 1)) ≤ lam)
    (east : lam ≤ if i + 1 = (self.x_borders.size : ℤ) then π else Rs.idx self.lam_borders i) :
    self.forward lam phi >>= (fun p => self.inverse p.1 p.2) = .ok (lam, phi) := by
  unfold Interrupted.forward
  rw [hi]
  simp only [bind, Except.bind, pure, Except.pure, hf]
  unfold Interrupted.inverse
  rw [show (Coord.xy X Y).x = X from rfl, show (Coord.xy X Y).y = Y from rfl, hx]
  have e1 : (X * self.ra + Rs.idx self.x_centers i - Rs.idx self.x_centers i) * self.a = X := by
    rw [add_sub_cancel_right, mul_assoc, ha, mul_one]
  have e2 : Y * self.ra * self.a = Y := by rw [mul_assoc, ha, mul_one]
  simp only [bind, Except.bind, pure, Except.pure, e1, e2, hb, num_pi]
  rw [show (Coord.xy (lam - Rs.idx self.lam_centers i) phi).x + Rs.idx self.lam_centers i = lam from sub_add_cancel _ _]
  rw [ite_eq_right]
  · rfl
  · rintro (h | h)
    · simp only [decide_eq_true_eq] at h
      exact absurd h (not_lt.mpr east)
    · exact absurd h (not_lt.mpr west)

end interrupted

namespace healpix

private theorem list_rel {β σ : Type} (l : List β) (init : σ) (f : β → σ → Id (ForInStep σ)) (P : ℕ → σ → Prop) (Q : σ → Prop)
    (h0 : P 0 init) (step : ∀ i (h : i < l.length) s, P i s → ∃ s', f l[i] s = .yield s' ∧ P (i + 1) s')
    (fin : ∀ s, P l.length s → Q s) : Q (forIn (m := Id) l init f) := by
  induction l generalizing init P with
  | nil => exact fin _ h0
  | cons a l ih =>
    obtain ⟨s', e, hp⟩ := step 0 (by simp) init h0
    rw [List.forIn_cons]
    have e' : f a init = .yield s' := e
    rw [e']
    exact ih s' (fun i => P (i + 1)) hp (fun i hi s hs => step (i + 1) (by simpa using hi) s hs) fin

private theorem first_loop (l : List (Array ℝ)) (c : Array ℝ → Prop) [DecidablePred c] :
    (forIn (m := Id) l ((none : Option Bool), ()) fun a _ => if c a then pure (ForInStep.done (some true, ()))
      else pure (ForInStep.yield (none, ()))) = (none, ()) ∨
    (forIn (m := Id) l ((none : Option Bool), ()) fun a _ => if c a then pure (ForInStep.done (some true, ()))
      else pure (ForInStep.yield (none, ()))) = (some true, ()) := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [List.forIn_cons]
    by_cases h : c a
    · rw [ite_eq_left h]; exact .inr rfl
    · rw [ite_eq_right h]; exact ih

/-- A point at an ordinate the outline crosses once to its east, along a vertical edge, is inside. -/
theorem pb_pnpoly_band (v : Array (Array ℝ)) (x y t : ℝ) (k : ℕ) (hk : k + 1 < v.size) (hy : |y| < t)
    (east : t ≤ Rs.idx (Rs.idx v k) 1 ∧ Rs.idx (Rs.idx v (k + 1 : ℕ)) 1 ≤ -t ∧ Rs.idx (Rs.idx v k) 0 = Rs.idx (Rs.idx v (k + 1 : ℕ)) 0 ∧
      x ≤ Rs.idx (Rs.idx v k) 0)
    (others : ∀ i : ℕ, i + 1 < v.size → i ≠ k → (t ≤ Rs.idx (Rs.idx v i) 1 ∧ t ≤ Rs.idx (Rs.idx v (i + 1 : ℕ)) 1) ∨
      (Rs.idx (Rs.idx v i) 1 ≤ -t ∧ Rs.idx (Rs.idx v (i + 1 : ℕ)) 1 ≤ -t) ∨
      (Rs.idx (Rs.idx v i) 0 < x ∧ Rs.idx (Rs.idx v (i + 1 : ℕ)) 0 < x)) : pnpoly v x y = true := by
  obtain ⟨y1, y2⟩ := abs_lt.mp hy
  unfold pnpoly
  simp only [num_eq, num_min, num_max]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  have fl := first_loop v.toList (fun a => x = Rs.idx a 0 ∧ y = Rs.idx a 1)
  rcases fl with fl | fl
  swap
  · simp only [Id.run, bind, pure] at fl ⊢
    rw [fl]
  simp only [Id.run, bind, pure] at fl ⊢
  rw [fl]
  dsimp only
  have len : (Rs.rangeI 1 (Int.ofNat v.size)).toList.length = v.size - 1 := by simp [Rs.rangeI]
  have at_i : ∀ i (hi : i < (Rs.rangeI 1 (Int.ofNat v.size)).toList.length),
      ((Rs.rangeI 1 (Int.ofNat v.size)).toList[i]).tmod (Int.ofNat v.size) = ((i + 1 : ℕ) : ℤ) := by
    intro i hi
    rw [len] at hi
    have : (Rs.rangeI 1 (Int.ofNat v.size)).toList[i] = 1 + (i : ℤ) := by simp [Rs.rangeI]
    rw [this, Int.tmod_eq_of_lt (by omega) (by show _ < (v.size : ℤ); omega)]
    push_cast; ring
  refine list_rel _ _ _ (fun i (s : ℤ × Array ℝ) => s = (if k < i then 1 else 0, Rs.idx v (i : ℕ)))
    (fun s => decide (s.1.tmod 2 = 1) = true) rfl (fun i hi s hs => ?_) (fun s hs => ?_)
  · subst hs
    refine ⟨_, ?_, rfl⟩
    dsimp only
    rw [at_i i hi]
    rw [len] at hi
    by_cases hik : i = k
    · subst hik
      obtain ⟨e1, e2, e3, e4⟩ := east
      rw [ite_eq_left, ite_eq_left (.inl e3), ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      · rfl
      · exact ⟨⟨⟨(min_le_right _ _).trans_lt (by linarith), le_trans (by linarith) (le_max_left _ _)⟩, le_max_of_le_left e4⟩,
          fun h => by linarith⟩
    · rw [ite_eq_right, show (if k < i + 1 then (1 : ℤ) else 0) = if k < i then 1 else 0 from if_congr (by omega) rfl rfl]
      rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
      rcases others i (by omega) hik with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
      · linarith [le_min o1 o2]
      · linarith [max_le o1 o2]
      · linarith [max_lt o1 o2]
  · rw [hs, len, ite_eq_left (by omega)]
    rfl

private theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- The equatorial band `|x| ≤ π`, `|y| < π / 4` is in the image, for `healpix` and for `rhealpix` whatever its polar squares. -/
theorem pb_in_image_band (x y : ℝ) (rh : Bool) (n s : ℤ) (hx : |x| ≤ π) (hy : |y| < π / 4) : in_image x y rh n s = true := by
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  have hp := pi_pos
  have he : (0 : ℝ) < EPS := by unfold EPS; norm_num
  unfold in_image
  cases rh
  · rw [ite_eq_left (by simp)]
    refine pb_pnpoly_band _ x y (π / 4) 8 (by simp) hy ?_ ?_
    · simp only [Rs.idx, num_pi, fracPi4_real, fracPi2_real]
      simp
      linarith
    · intro i hi hne
      replace hi : i < 18 := Nat.lt_of_succ_lt_succ hi
      simp only [num_pi, fracPi4_real, fracPi2_real]
      interval_cases i <;> first | exact absurd rfl hne | (simp [Rs.idx]; first
        | (right; linarith)
        | (left; first | linarith | (constructor <;> linarith))
        | (right; left; first | linarith | (constructor <;> linarith)))
  · rw [ite_eq_right (by simp)]
    refine pb_pnpoly_band _ x y (π / 4) 5 (by simp) hy ?_ ?_
    · simp only [Rs.idx, num_pi, fracPi4_real, fracPi2_real]
      simp
      constructor <;> linarith
    · intro i hi hne
      replace hi : i < 11 := Nat.lt_of_succ_lt_succ hi
      simp only [num_pi, fracPi4_real, fracPi2_real]
      interval_cases i <;> first | exact absurd rfl hne | (simp [Rs.idx]; first
        | (left; first | linarith | (constructor <;> linarith))
        | (right; left; first | linarith | (constructor <;> linarith)))

end healpix

end ProjModel.Gen.projections
