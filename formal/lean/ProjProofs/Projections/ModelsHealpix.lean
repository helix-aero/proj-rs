import ProjProofs.Projections.Healpix
import ProjProofs.LemmasC

/-! # `healpix`: square choice, turns, point in polygon -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.healpix

open Real LemmasB LotC

/-- `sign v` times `|v|` is `v`, and `sign` is `-1`, `0` or `1`, zero only at zero. -/
theorem sign_spec (v : ℝ) : sign v * |v| = v ∧ (sign v = -1 ∨ sign v = 0 ∨ sign v = 1) ∧ (sign v = 0 ↔ v = 0) := by
  rcases lt_trichotomy v 0 with h | h | h
  · rw [sign_neg h, abs_of_neg h]
    exact ⟨by ring, .inl rfl, by norm_num [h.ne]⟩
  · subst h
    have : sign (0 : ℝ) = 0 := by
      unfold sign; num_goal; norm_num
    rw [this]; simp
  · rw [sign_pos h, abs_of_pos h]
    exact ⟨by ring, .inr (.inr rfl), by norm_num [h.ne']⟩

/-- The table index of a turn of `k` quarters, `-3 ≤ k ≤ 3`, stays in the seven entries and tells the turns apart. -/
theorem rotate_index_spec (k : ℤ) (h0 : -3 ≤ k) (h1 : k ≤ 3) :
    0 ≤ rotate_index (α := ℝ) k ∧ rotate_index (α := ℝ) k < 7 ∧
      rotate_index (α := ℝ) k = if 0 ≤ k then k else 3 - k := by
  interval_cases k <;> simp [rotate_index]

/-- `rotate` keeps the distance to the origin and is undone by the opposite angle. -/
theorem rotate_back (x y a : ℝ) :
    (rotate x y a).1 ^ 2 + (rotate x y a).2 ^ 2 = x ^ 2 + y ^ 2 ∧
      rotate (rotate x y a).1 (rotate x y a).2 (-a) = (x, y) := by
  have h := sin_sq_add_cos_sq a
  unfold rotate
  num_goal
  refine ⟨by linear_combination (x ^ 2 + y ^ 2) * h, ?_⟩
  simp only [cos_neg, sin_neg, Prod.mk.injEq]
  exact ⟨by linear_combination x * h, by linear_combination y * h⟩

/-- A corner of the polygon is inside. -/
theorem pnpoly_corner (vert : Array (Array ℝ)) (x y : ℝ) (k : ℕ) (hk : k < vert.size)
    (hx : Rs.idx vert[k] 0 = x) (hy : Rs.idx vert[k] 1 = y) : pnpoly vert x y = true := by
  unfold pnpoly
  simp only [id_bind]
  generalize hs : (Id.run (forIn vert _ _) : Option Bool × PUnit) = s
  have key : s.1 = some true := by
    rw [← hs]
    refine array_inv vert _ _ (fun i (s : Option Bool × PUnit) => s.1 = none ∧ i ≤ k) (fun s : Option Bool × PUnit => s.1 = some true) ⟨rfl, Nat.zero_le _⟩
      (fun s h => by omega) ?_
    rintro i hi ⟨r, u⟩ ⟨hr, hik⟩
    by_cases c : Num.eq x (Rs.idx vert[i] 0) ∧ Num.eq y (Rs.idx vert[i] 1)
    · exact .inl ⟨_, by rw [if_pos c]; rfl, rfl⟩
    · refine .inr ⟨_, by rw [if_neg c]; rfl, rfl, ?_⟩
      rcases lt_or_eq_of_le hik with h | rfl
      · omega
      · exact absurd ⟨hx.symm, hy.symm⟩ c
  rw [key]; rfl

/-- `+north_square` and `+south_square` are accepted from 0 to 3, absent meaning 0, and nothing else. -/
theorem square_ok (params : Gen.engine.Params) (key : String) (v : ℤ) (h : square (α := ℝ) params key = .ok v) :
    0 ≤ v ∧ v ≤ 3 := by
  unfold square at h
  cases hi : Gen.engine.Params.integer (α := ℝ) params key with
  | error e => simp [hi, bind, Except.bind] at h
  | ok o =>
    simp only [hi, bind, Except.bind] at h
    split_ifs at h with c
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simpa using c

/-- A square number out of `0..3` is refused under its own key. -/
theorem square_refuses (params : Gen.engine.Params) (key : String) (v : ℤ)
    (h : Gen.engine.Params.integer (α := ℝ) params key = .ok (some v)) (hv : v < 0 ∨ 3 < v) :
    square (α := ℝ) params key = .error (.IllegalValue key) := by
  unfold square
  have c : ¬ ((decide ((0 : ℤ) ≤ v) && decide (v ≤ 3)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [h, bind, Except.bind, Option.getD_some]
  rw [ite_eq_right c]
  rfl

end ProjModel.Gen.projections.healpix
