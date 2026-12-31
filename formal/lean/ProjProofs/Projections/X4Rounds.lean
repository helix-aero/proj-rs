import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.models.deformation.s09

/-! # Shifts in space that are undone by rounds: geocentric grids and velocities -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Rounds

open LotC

/-- The points of space, with the usual distance. -/
abbrev X4Space := EuclideanSpace ℝ (Fin 3)

noncomputable def x4_vec (x y z : ℝ) : X4Space := !₂[x, y, z]

theorem x4_vec_eta (v : X4Space) : x4_vec (v 0) (v 1) (v 2) = v := by
  ext i; fin_cases i <;> rfl

theorem x4_vec_add (x y z a b c : ℝ) : x4_vec x y z + x4_vec a b c = x4_vec (x + a) (y + b) (z + c) := by
  ext i; fin_cases i <;> simp [x4_vec]

theorem x4_apart (v w : X4Space) : ‖v - w‖ = √((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- One round of the way back: the point asked, less the shift at the last guess. -/
noncomputable def x4_guess (factor : ℝ) (s : X4Space → X4Space) (q x : X4Space) : X4Space := q - factor • s x

theorem x4_guess_near (factor : ℝ) (s : X4Space → X4Space) (p x : X4Space) (K : ℝ) (lip : ‖factor • s x - factor • s p‖ ≤ K * ‖x - p‖) :
    ‖x4_guess factor s (p + factor • s p) x - p‖ ≤ K * ‖x - p‖ := by
  refine le_of_eq_of_le ?_ lip
  rw [x4_guess, show p + factor • s p - factor • s x - p = -(factor • s x - factor • s p) by abel, norm_neg]

theorem x4_guess_at (factor : ℝ) (s : X4Space → X4Space) (q x : X4Space) (i : Fin 3) : x4_guess factor s q x i = q i - factor * s x i := by
  simp [x4_guess]

/-- Rounds that all come nearer to one point `p` by a factor `K`: what they leave at the end is as near as all the rounds make it, or, when they
stopped early because a round moved by at most `e`, within `K / (1 - K) * e`. -/
theorem x4_run {ε σ : Type} (T : X4Space → X4Space) (p : X4Space) (r K e : ℝ) (K0 : 0 ≤ K) (K1 : K < 1) (near : ∀ x, ‖x - p‖ ≤ r → ‖T x - p‖ ≤ K * ‖x - p‖)
    {τ : Type} (count : Prop) (st : X4Space → ℕ → σ) (f : τ → σ → Except ε (ForInStep σ))
    (step : ∀ a x n, count ∨ 0 < n → ‖x - p‖ ≤ r → (f a (st x (n + 1)) = .ok (.done (st (T x) n)) ∧ (n = 0 ∨ ‖x - T x‖ ≤ e)) ∨ (f a (st x (n + 1)) = .ok (.yield (st (T x) n)) ∧ 0 < n)) :
    ∀ (l : List τ) (n : ℕ) (x : X4Space), 0 < n → count ∨ l.length < n → ‖x - p‖ ≤ r → ∃ y m, forIn l (st x n) f = .ok (st y m) ∧
      (‖y - p‖ ≤ K ^ min n l.length * ‖x - p‖ ∨ ‖y - p‖ ≤ K / (1 - K) * e) := by
  intro l
  induction l with
  | nil => intro n x _ _ _; exact ⟨x, n, rfl, .inl (by simp)⟩
  | cons a l ih =>
    intro n x hn ht hx
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := near x hx
    rcases step a x n (ht.imp_right fun h => by rw [List.length_cons] at h; omega) hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨T x, n, by rw [List.forIn_cons, h1]; rfl, ?_⟩
      rcases h2 with rfl | h2
      · left; simpa using h
      · right
        have t : ‖x - p‖ ≤ ‖x - T x‖ + ‖T x - p‖ := by
          calc ‖x - p‖ = ‖(x - T x) + (T x - p)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left t K0, mul_le_mul_of_nonneg_left h2 K0]
    · have hx' : ‖T x - p‖ ≤ r := h.trans ((mul_le_of_le_one_left (norm_nonneg _) K1.le).trans hx)
      obtain ⟨y, m, h3, h4⟩ := ih n (T x) h2 (ht.imp_right fun h => by rw [List.length_cons] at h; omega) hx'
      refine ⟨y, m, by rw [List.forIn_cons, h1]; exact h3, h4.imp_left fun h4 => ?_⟩
      rw [List.length_cons, Nat.succ_min_succ, pow_succ, mul_assoc]
      exact h4.trans (mul_le_mul_of_nonneg_left h (pow_nonneg K0 _))

/-! ## `gridshift` on geocentric coordinates (`xyzgridshift`) -/

section xyz
open Gen.projections.gridshift

/-- The translation that the grids give at a point of space, by its longitude and latitude. -/
noncomputable def x4_delta (shift : XyzShift ℝ) (sets : Array (GridSet ℝ)) (v : X4Space) : Except Gen.engine.TransformError (ℝ × ℝ × ℝ) :=
  grid_delta shift sets (Gen.engine.cartesian_to_geodetic shift.earth (v 0) (v 1) (v 2)).1 (Gen.engine.cartesian_to_geodetic shift.earth (v 0) (v 1) (v 2)).2.1

theorem x4_direct (shift : XyzShift ℝ) (sets : Array (GridSet ℝ)) (c : Gen.engine.Coord ℝ) (factor : ℝ) (s : X4Space) (h : x4_delta shift sets (x4_vec c.x c.y c.z) = .ok (s 0, s 1, s 2)) :
    direct_xyz shift sets c factor = .ok ⟨c.x + factor * s 0, c.y + factor * s 1, c.z + factor * s 2, c.t⟩ := by
  unfold direct_xyz
  have h : grid_delta shift sets (Gen.engine.cartesian_to_geodetic shift.earth c.x c.y c.z).1 (Gen.engine.cartesian_to_geodetic shift.earth c.x c.y c.z).2.1 = _ := h
  dsimp only
  rw [h]
  rfl

/-- There and back through geocentric grids: a point `c` moved by the translation `s` read at it comes back, by the way that iterates, within
`K ^ 10` of the translation or `K / (1 - K)` hundredths of a millimetre, when the translation changes by at most `K < 1` times the distance
in the ball around the point that the translation makes. -/
theorem x4_xyz_back (shift : XyzShift ℝ) (sets : Array (GridSet ℝ)) (c : Gen.engine.Coord ℝ) (factor : ℝ) (s : X4Space → X4Space) (K : ℝ) (K0 : 0 ≤ K) (K1 : K < 1)
    (read : ∀ v, ‖v - x4_vec c.x c.y c.z‖ ≤ ‖factor • s (x4_vec c.x c.y c.z)‖ → x4_delta shift sets v = .ok (s v 0, s v 1, s v 2))
    (lip : ∀ v, ‖v - x4_vec c.x c.y c.z‖ ≤ ‖factor • s (x4_vec c.x c.y c.z)‖ → ‖factor • s v - factor • s (x4_vec c.x c.y c.z)‖ ≤ K * ‖v - x4_vec c.x c.y c.z‖) :
    ∃ q b : Gen.engine.Coord ℝ, direct_xyz shift sets c factor = .ok q ∧ iterative_xyz shift sets q (-factor) = .ok b ∧ b.t = c.t ∧
      (‖x4_vec b.x b.y b.z - x4_vec c.x c.y c.z‖ ≤ K ^ 10 * ‖factor • s (x4_vec c.x c.y c.z)‖ ∨ ‖x4_vec b.x b.y b.z - x4_vec c.x c.y c.z‖ ≤ K / (1 - K) * 1e-5) := by
  obtain ⟨p, hp⟩ : ∃ p, p = x4_vec c.x c.y c.z := ⟨_, rfl⟩
  rw [← hp] at read lip ⊢
  have go := x4_direct shift sets c factor (s p) (by rw [← hp]; exact read p (by simp))
  obtain ⟨q, hq⟩ : ∃ q : Gen.engine.Coord ℝ, q = ⟨c.x + factor * s p 0, c.y + factor * s p 1, c.z + factor * s p 2, c.t⟩ := ⟨_, rfl⟩
  have qt : q.t = c.t := by rw [hq]
  have qv : p + factor • s p = x4_vec q.x q.y q.z := by
    rw [hq, hp, ← x4_vec_eta (factor • s (x4_vec c.x c.y c.z)), x4_vec_add]; rfl
  rw [← hq] at go
  refine ⟨q, ?_⟩
  obtain ⟨y, m, h1, h2⟩ := x4_run (ε := Gen.engine.TransformError) (x4_guess factor s (p + factor • s p)) p ‖factor • s p‖ K 1e-5 K0 K1
    (fun x hx => x4_guess_near factor s p x K (lip x hx)) (count := False) (st := fun x _ => (⟨x 0, x 1, x 2, c.t⟩ : Gen.engine.Coord ℝ))
    (f := fun (_ : ℤ) (point : Gen.engine.Coord ℝ) => do
      let (lam, phi, _) := Gen.engine.cartesian_to_geodetic shift.earth point.x point.y point.z
      let (dx, dy, dz) ← grid_delta shift sets lam phi
      let err := ((Num.powi ((point.x - q.x) - -factor * dx) (2 : Int)) + (Num.powi ((point.y - q.y) - -factor * dy) (2 : Int))) + (Num.powi ((point.z - q.z) - -factor * dz) (2 : Int))
      if err < (1.0e-10 : ℝ) then return .done ⟨q.x + -factor * dx, q.y + -factor * dy, q.z + -factor * dz, point.t⟩
      return .yield ⟨q.x + -factor * dx, q.y + -factor * dy, q.z + -factor * dz, point.t⟩)
    (by
      intro a x n hn hx
      have rd := read x hx
      unfold x4_delta at rd
      dsimp only
      rw [rd]
      have co : ∀ i, x4_guess factor s (p + factor • s p) x i = x4_vec q.x q.y q.z i - factor * s x i := fun i => by rw [x4_guess_at, qv]
      have g0 : x4_guess factor s (p + factor • s p) x 0 = q.x + -factor * s x 0 := by rw [co 0]; show q.x - _ = _; ring
      have g1 : x4_guess factor s (p + factor • s p) x 1 = q.y + -factor * s x 1 := by rw [co 1]; show q.y - _ = _; ring
      have g2 : x4_guess factor s (p + factor • s p) x 2 = q.z + -factor * s x 2 := by rw [co 2]; show q.z - _ = _; ring
      simp only [g0, g1, g2, except_bind_ok]
      have hn : 0 < n := hn.resolve_left id
      by_cases small : (Num.powi ((x 0 - q.x) - -factor * s x 0) (2 : Int) : ℝ) + Num.powi ((x 1 - q.y) - -factor * s x 1) (2 : Int) + Num.powi ((x 2 - q.z) - -factor * s x 2) (2 : Int) < 1.0e-10
      · left
        refine ⟨by rw [if_pos small]; rfl, .inr ?_⟩
        rw [x4_apart, g0, g1, g2]
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        have e : ∀ a : ℝ, (Num.powi a (2 : Int) : ℝ) = a ^ 2 := fun a => zpow_ofNat a 2
        rw [e, e, e] at small
        norm_num at small ⊢
        nlinarith
      · right
        exact ⟨by rw [if_neg small]; rfl, hn⟩)
    (Rs.rangeI 0 10).toList 11 (p + factor • s p) (by norm_num) (.inr (by rw [Array.length_toList, rangeI_size]; norm_num)) (by simp)
  refine ⟨⟨y 0, y 1, y 2, c.t⟩, go, ?_, rfl, ?_⟩
  · unfold iterative_xyz
    simp only [← Array.forIn_toList]
    have start : q = (⟨(p + factor • s p) 0, (p + factor • s p) 1, (p + factor • s p) 2, c.t⟩ : Gen.engine.Coord ℝ) := by rw [qv, ← qt]; rfl
    rw [← start] at h1
    refine (congrArg (· >>= _) h1).trans ?_
    rw [qt]; rfl
  · have ln : min 11 (Rs.rangeI 0 10).toList.length = 10 := by rw [Array.length_toList, rangeI_size]; norm_num
    dsimp only
    rw [x4_vec_eta]
    rw [ln, add_sub_cancel_left] at h2
    exact h2

end xyz

/-! ## `deformation`: a velocity field, over a time -/

section deformation
open Gen.projections.models.deformation

/-- There and back through `deformation`: a point `c` moved by the velocity `v` read at it over the time `dt` comes back within `K ^ 11` of its
displacement or `K / (1 - K)` hundredths of a micrometre, when the displacement changes by at most `K < 1` times the distance in the ball
around the point that the displacement makes. The way back always answers. -/
theorem x4_deformation_back (self : Deformation ℝ) (c : Gen.engine.Coord ℝ) (dt : ℝ) (time : self.delta_t c.t = .ok dt) (v : X4Space → X4Space) (K : ℝ) (K0 : 0 ≤ K) (K1 : K < 1)
    (read : ∀ w, ‖w - x4_vec c.x c.y c.z‖ ≤ ‖dt • v (x4_vec c.x c.y c.z)‖ → self.shift ⟨w 0, w 1, w 2, c.t⟩ = .ok (v w 0, v w 1, v w 2))
    (lip : ∀ w, ‖w - x4_vec c.x c.y c.z‖ ≤ ‖dt • v (x4_vec c.x c.y c.z)‖ → ‖dt • v w - dt • v (x4_vec c.x c.y c.z)‖ ≤ K * ‖w - x4_vec c.x c.y c.z‖) :
    ∃ q b : Gen.engine.Coord ℝ, self.forward c = .ok q ∧ self.inverse q = .ok b ∧ b.t = c.t ∧
      (‖x4_vec b.x b.y b.z - x4_vec c.x c.y c.z‖ ≤ K ^ 11 * ‖dt • v (x4_vec c.x c.y c.z)‖ ∨ ‖x4_vec b.x b.y b.z - x4_vec c.x c.y c.z‖ ≤ K / (1 - K) * 1e-8) := by
  obtain ⟨p, hp⟩ : ∃ p, p = x4_vec c.x c.y c.z := ⟨_, rfl⟩
  rw [← hp] at read lip ⊢
  obtain ⟨q, hq⟩ : ∃ q : Gen.engine.Coord ℝ, q = ⟨c.x + dt * v p 0, c.y + dt * v p 1, c.z + dt * v p 2, c.t⟩ := ⟨_, rfl⟩
  have qt : q.t = c.t := by rw [hq]
  have qv : p + dt • v p = x4_vec q.x q.y q.z := by
    rw [hq, hp, ← x4_vec_eta (dt • v (x4_vec c.x c.y c.z)), x4_vec_add]; rfl
  have go : self.forward c = .ok q := by
    have rd := read p (by simp)
    have e : (⟨p 0, p 1, p 2, c.t⟩ : Gen.engine.Coord ℝ) = c := by rw [hp]; rfl
    rw [e] at rd
    unfold Deformation.forward
    rw [time]
    simp only [except_bind_ok]
    rw [rd, hq]; rfl
  have co : ∀ x i, x4_guess dt v (p + dt • v p) x i = x4_vec q.x q.y q.z i - dt * v x i := fun x i => by rw [x4_guess_at, qv]
  have g0 : ∀ x, x4_guess dt v (p + dt • v p) x 0 = q.x - dt * v x 0 := fun x => co x 0
  have g1 : ∀ x, x4_guess dt v (p + dt • v p) x 1 = q.y - dt * v x 1 := fun x => co x 1
  have g2 : ∀ x, x4_guess dt v (p + dt • v p) x 2 = q.z - dt * v x 2 := fun x => co x 2
  have near := fun x hx => x4_guess_near dt v p x K (lip x hx)
  have q0 : ‖(p + dt • v p) - p‖ ≤ ‖dt • v p‖ := by rw [add_sub_cancel_left]
  refine ⟨q, ?_⟩
  have first := near (p + dt • v p) q0
  have first' : ‖x4_guess dt v (p + dt • v p) (p + dt • v p) - p‖ ≤ ‖dt • v p‖ := first.trans ((mul_le_of_le_one_left (norm_nonneg _) K1.le).trans q0)
  obtain ⟨y, m, h1, h2⟩ := x4_run (ε := Gen.engine.TransformError) (x4_guess dt v (p + dt • v p)) p ‖dt • v p‖ K 1e-8 K0 K1 near (count := True)
    (st := fun x n => (x 0, x 1, x 2, (n : ℤ)))
    (f := fun (_ : ℕ) (w : ℝ × ℝ × ℝ × ℤ) => do
      let u ← self.shift ⟨w.1, w.2.1, w.2.2.1, c.t⟩
      if w.2.2.2 - 1 = 0 ∨ Num.hypot (Num.hypot (w.1 + dt * u.1 - q.x) (w.2.1 + dt * u.2.1 - q.y)) (w.2.2.1 + dt * u.2.2 - q.z) ≤ (TOL (α := ℝ)) then
        return .done (w.1 - (w.1 + dt * u.1 - q.x), w.2.1 - (w.2.1 + dt * u.2.1 - q.y), w.2.2.1 - (w.2.2.1 + dt * u.2.2 - q.z), w.2.2.2 - 1)
      return .yield (w.1 - (w.1 + dt * u.1 - q.x), w.2.1 - (w.2.1 + dt * u.2.1 - q.y), w.2.2.1 - (w.2.2.1 + dt * u.2.2 - q.z), w.2.2.2 - 1))
    (by
      intro a x n _ hx
      dsimp only
      rw [read x hx]
      have s0 : x 0 - (x 0 + dt * v x 0 - q.x) = q.x - dt * v x 0 := by ring
      have s1 : x 1 - (x 1 + dt * v x 1 - q.y) = q.y - dt * v x 1 := by ring
      have s2 : x 2 - (x 2 + dt * v x 2 - q.z) = q.z - dt * v x 2 := by ring
      simp only [g0, g1, g2, except_bind_ok, s0, s1, s2, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      by_cases small : (n : ℤ) = 0 ∨ Num.hypot (Num.hypot (x 0 + dt * v x 0 - q.x) (x 1 + dt * v x 1 - q.y)) (x 2 + dt * v x 2 - q.z) ≤ (TOL (α := ℝ))
      · left
        refine ⟨by rw [if_pos small]; rfl, small.imp (fun h => by exact_mod_cast h) fun h => ?_⟩
        rw [x4_apart, g0, g1, g2]
        simp only [num_hypot, TOL] at h
        rw [Real.sq_sqrt (by positivity)] at h
        norm_num at h ⊢
        refine le_of_eq_of_le (congrArg Real.sqrt ?_) h
        ring
      · right
        refine ⟨by rw [if_neg small]; rfl, Nat.pos_of_ne_zero fun h => small (.inl (by exact_mod_cast h))⟩)
    (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) 10 (x4_guess dt v (p + dt • v p) (p + dt • v p)) (by norm_num) (.inl trivial) first'
  refine ⟨⟨y 0, y 1, y 2, c.t⟩, go, ?_, rfl, ?_⟩
  · unfold Deformation.inverse reverse
    rw [qt, time]
    have rq := read (p + dt • v p) q0
    have start : q = (⟨(p + dt • v p) 0, (p + dt • v p) 1, (p + dt • v p) 2, c.t⟩ : Gen.engine.Coord ℝ) := by rw [qv, ← qt]; rfl
    rw [← start] at rq
    simp only [except_bind_ok]
    rw [rq]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', except_bind_ok]
    rw [g0, g1, g2] at h1
    refine (congrArg (fun r => (r >>= _) >>= _) h1).trans ?_
    rfl
  · have ln : min 10 (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step).length = 10 := by simp [Std.Legacy.Range.size, Rs.loopFuel]
    dsimp only
    rw [x4_vec_eta]
    rw [ln] at h2
    refine h2.imp_left fun h => h.trans ?_
    rw [add_sub_cancel_left] at first
    rw [show K ^ 11 * ‖dt • v p‖ = K ^ 10 * (K * ‖dt • v p‖) by ring]
    exact mul_le_mul_of_nonneg_left first (pow_nonneg K0 _)

end deformation

end ProjModel.X4Rounds
