import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.deformation.s13

/-! # `deformation`: the epoch, the two directions, the reverse iteration, the horizontal grid -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.deformation

open LotC ProjModel.Gen.engine

/-- With `+dt` the duration is the same for every point, with `+t_epoch` it is the time since that epoch. -/
theorem delta_t_value (self : Deformation ℝ) (time : ℝ) :
    self.delta_t time = .ok (self.dt.getD (time - self.t_epoch.getD 0)) := by
  unfold Deformation.delta_t
  cases self.dt <;> simp [zero_lit]

/-- The forward adds the duration times the field read at the point. -/
theorem forward_adds (self : Deformation ℝ) (c d : Coord ℝ) (ok : self.forward c = .ok d) :
    ∃ dt s, self.delta_t c.t = .ok dt ∧ self.shift c = .ok s ∧
      d = ⟨c.x + dt * s.1, c.y + dt * s.2.1, c.z + dt * s.2.2, c.t⟩ := by
  unfold Deformation.forward at ok
  obtain ⟨dt, h1, ok⟩ := bind_eq_ok ok
  obtain ⟨s, h2, ok⟩ := bind_eq_ok ok
  cases ok
  exact ⟨dt, s, h1, h2, rfl⟩

/-- Every answer of the inverse is the given point minus the duration times the velocity read at some point `g`. The
iteration stopped there because `g` sent forward with that velocity was within the tolerance of the given point, or
after its ten turns. -/
theorem inverse_last_velocity (self : Deformation ℝ) (q p : Coord ℝ) (ok : self.inverse q = .ok p) :
    ∃ (dt : ℝ) (g : Coord ℝ) (w : ℝ × ℝ × ℝ) (turns : Int), self.delta_t q.t = .ok dt ∧ self.shift g = .ok w ∧ g.t = q.t ∧
      p = ⟨q.x - dt * w.1, q.y - dt * w.2.1, q.z - dt * w.2.2, q.t⟩ ∧ turns ≤ 10 ∧
      (√(√((g.x + dt * w.1 - q.x) ^ 2 + (g.y + dt * w.2.1 - q.y) ^ 2) ^ 2 + (g.z + dt * w.2.2 - q.z) ^ 2) ≤ TOL ∨ turns = 10) := by
  unfold Deformation.inverse at ok
  obtain ⟨dt, h1, ok⟩ := bind_eq_ok ok
  obtain ⟨r, h2, ok⟩ := bind_eq_ok ok
  cases ok
  unfold reverse at h2
  obtain ⟨s, h3, h2⟩ := bind_eq_ok h2
  obtain ⟨w, hw, h2⟩ := bind_eq_ok h2
  have key := while_inv_e _ _ _ _ (fun s : ℝ × ℝ × ℝ × Int => 1 ≤ s.2.2.2 ∧ s.2.2.2 ≤ 10)
    (fun s => ∃ (g : Coord ℝ) (w : ℝ × ℝ × ℝ) (turns : Int), self.shift g = .ok w ∧ g.t = q.t ∧
      s.1 = q.x - dt * w.1 ∧ s.2.1 = q.y - dt * w.2.1 ∧ s.2.2.1 = q.z - dt * w.2.2 ∧ turns ≤ 10 ∧
      (√(√((g.x + dt * w.1 - q.x) ^ 2 + (g.y + dt * w.2.1 - q.y) ^ 2) ^ 2 + (g.z + dt * w.2.2 - q.z) ^ 2) ≤ TOL ∨ turns = 10))
    (fun s => s.2.2.2.toNat) ⟨by norm_num, le_refl _⟩ (by dsimp only [Rs.loopFuel]; norm_num) ?_ hw
  · obtain ⟨g, w', n, k1, k2, k3, k4, k5, k6, k7⟩ := key
    cases h2
    exact ⟨dt, g, w', n, h1, k1, k2, by simp only [Coord.mk.injEq, and_true]; exact ⟨k3, k4, k5⟩, k6, k7⟩
  · rintro i ⟨x, y, z, n⟩ t ⟨n1, n2⟩ h
    dsimp only at h n1 n2
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    split at h
    · next c =>
      cases h
      refine ⟨_, v, 10 - (n - 1), hv, rfl, ?_, ?_, ?_, by omega, ?_⟩
      · dsimp only; ring
      · dsimp only; ring
      · dsimp only; ring
      · rcases c with c | c
        · right; omega
        · left; exact c
    · next c =>
      cases h
      push_neg at c
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp only <;> omega

/-- The inverse sent forward again misses the given point by the duration times the change of velocity between the answer
and the last point read, and by nothing else. -/
theorem forward_inverse_miss (self : Deformation ℝ) (q p d : Coord ℝ) (ok : self.inverse q = .ok p) (back : self.forward p = .ok d) :
    ∃ (dt : ℝ) (g : Coord ℝ) (v w : ℝ × ℝ × ℝ), self.delta_t q.t = .ok dt ∧ self.shift p = .ok v ∧ self.shift g = .ok w ∧
      d.x - q.x = dt * (v.1 - w.1) ∧ d.y - q.y = dt * (v.2.1 - w.2.1) ∧ d.z - q.z = dt * (v.2.2 - w.2.2) := by
  obtain ⟨dt, g, w, -, h1, h2, -, h3, -, -⟩ := inverse_last_velocity self q p ok
  obtain ⟨dt', v, k1, k2, k3⟩ := forward_adds self p d back
  have : p.t = q.t := by rw [h3]
  rw [this, h1] at k1
  cases k1
  refine ⟨dt, g, v, w, h1, k2, h2, ?_, ?_, ?_⟩ <;> rw [k3, h3] <;> dsimp only <;> ring

/-- Where the velocity read at the image of a point is the one at the point, the inverse gives the point back, time
included. -/
theorem round_trip_uniform (self : Deformation ℝ) (p q : Coord ℝ) (s : ℝ × ℝ × ℝ) (dt : ℝ)
    (hdt : self.delta_t p.t = .ok dt) (hp : self.shift p = .ok s) (hq : self.shift q = .ok s)
    (ok : self.forward p = .ok q) : self.inverse q = .ok p := by
  obtain ⟨dt', s', h1, h2, h3⟩ := forward_adds self p q ok
  rw [hdt] at h1; rw [hp] at h2; cases h1; cases h2
  have ht : q.t = p.t := by rw [h3]
  have guess : (⟨q.x - dt * s.1, q.y - dt * s.2.1, q.z - dt * s.2.2, q.t⟩ : Coord ℝ) = p := by
    rw [h3]; obtain ⟨x, y, z, t⟩ := p; simp only [Coord.mk.injEq, and_true]; refine ⟨?_, ?_, ?_⟩ <;> ring
  unfold Deformation.inverse
  rw [ht, hdt]
  unfold reverse
  simp only [except_bind_ok, hq, num_sub, num_mul, num_add]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  obtain ⟨n, hn⟩ : ∃ n, Std.Legacy.Range.size [0:Rs.loopFuel] = n + 1 :=
    ⟨Rs.loopFuel - 1, by simp [Std.Legacy.Range.size, Rs.loopFuel]⟩
  rw [hn, List.range'_succ, List.forIn_cons]
  simp only [guess, hp, except_bind_ok]
  have e1 : q.x - dt * s.1 = p.x := by rw [h3]; ring
  have e2 : q.y - dt * s.2.1 = p.y := by rw [h3]; ring
  have e3 : q.z - dt * s.2.2 = p.z := by rw [h3]; ring
  have ex : p.x + dt * s.1 - q.x = 0 := by rw [h3]; ring
  have ey : p.y + dt * s.2.1 - q.y = 0 := by rw [h3]; ring
  have ez : p.z + dt * s.2.2 - q.z = 0 := by rw [h3]; ring
  have small : √(√((0 : ℝ) ^ 2 + 0 ^ 2) ^ 2 + 0 ^ 2) ≤ TOL := by
    simp only [TOL]; norm_num
  simp only [num_add, num_sub, num_mul, num_hypot, e1, e2, e3, ex, ey, ez, small, or_true, if_true, sub_zero,
    except_pure, except_bind_ok]

/-- A horizontal grid whose nodes all hold the same pair is read as that pair wherever the interpolation
answers, the tolerance bands around the edges included. A node without weight is not read. -/
theorem hgrid_constant (grid : Gen.projections.models.grid.Grid ℝ) (x y u v : ℝ) (be bn : Int) (r : ℝ × ℝ)
    (hu : ∀ i j w, grid.value i j be = some w → w = u) (hv : ∀ i j w, grid.value i j bn = some w → w = v)
    (ok : hgrid_interpolate grid x y be bn = .ok r) : r = (u, v) := by
  have hn : ∀ i j (w : ℝ) s, node grid i j (be, bn) w = .ok s → w * s.1 = w * u ∧ w * s.2 = w * v := by
    intro i j w s h
    unfold node at h
    dsimp only at h
    by_cases hw : w = 0
    · rw [if_pos (by rw [zero_lit]; exact hw)] at h
      simp [hw]
    rw [if_neg (by rw [zero_lit]; exact hw)] at h
    have known : ∀ b c, Rs.okOr (Option.map (fun x => x) ((grid.value i j b).filter fun value => !(grid.is_missing value)))
        TransformError.OutsideGrid = .ok c → grid.value i j b = some c := by
      intro b c hc
      cases hs : grid.value i j b with
      | none => rw [hs] at hc; cases hc
      | some a =>
        rw [hs, Option.filter_some, Option.map_id'] at hc
        split_ifs at hc
        · cases hc; rfl
        · cases hc
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases h
    rw [hu i j a (known _ _ ha), hv i j b (known _ _ hb)]
    exact ⟨rfl, rfl⟩
  have key : ∀ fx fy a : ℝ, (1 - fx) * (1 - fy) * a + fx * (1 - fy) * a + (1 - fx) * fy * a + fx * fy * a = a :=
    fun _ _ _ => by ring
  unfold hgrid_interpolate at ok
  simp only [except_throw, except_bind_error, except_bind_ok] at ok
  repeat' first
    | (obtain ⟨w, hw, ok⟩ := bind_eq_ok ok; try (replace hw := hn _ _ _ _ hw))
    | split at ok
    | (cases ok; done)
  all_goals
    simp only [except_bind_ok, except_pure, Except.ok.injEq] at ok
    repeat' first
      | (obtain ⟨w, hw, ok⟩ := bind_eq_ok ok; try (replace hw := hn _ _ _ _ hw))
      | (cases ok; done)
    all_goals
      subst ok
      simp only [num_add, num_mul]
      refine Prod.ext ?_ ?_ <;> simp only [*] <;> simp only [one_lit, num_sub] <;> exact key _ _ _

end ProjModel.Gen.projections.models.deformation
