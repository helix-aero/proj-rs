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

/-- The `z` of the inverse is never iterated: it is the given `z` minus the duration times the geocentric `Z`
velocity read at the given point. -/
theorem inverse_height (self : Deformation ℝ) (c d : Coord ℝ) (ok : self.inverse c = .ok d) :
    ∃ dt s, self.delta_t c.t = .ok dt ∧ self.shift c = .ok s ∧ d.z = c.z - dt * s.2.2 ∧ d.t = c.t := by
  unfold Deformation.inverse at ok
  obtain ⟨dt, h1, ok⟩ := bind_eq_ok ok
  obtain ⟨r, h2, ok⟩ := bind_eq_ok ok
  cases ok
  unfold reverse at h2
  obtain ⟨s, h3, h2⟩ := bind_eq_ok h2
  obtain ⟨w, -, h2⟩ := bind_eq_ok h2
  cases h2
  exact ⟨dt, s, h1, h3, rfl, by trivial⟩

/-- Where the field takes the same value at the point, at its image and at the first guess of the iteration,
the inverse gives the point back, time included. -/
theorem round_trip_uniform (self : Deformation ℝ) (p q : Coord ℝ) (s : ℝ × ℝ × ℝ) (dt : ℝ)
    (hdt : self.delta_t p.t = .ok dt) (hp : self.shift p = .ok s) (hq : self.shift q = .ok s)
    (hg : self.shift ⟨p.x, p.y, p.z + 2 * (dt * s.2.2), p.t⟩ = .ok s)
    (ok : self.forward p = .ok q) : self.inverse q = .ok p := by
  obtain ⟨dt', s', h1, h2, h3⟩ := forward_adds self p q ok
  rw [hdt] at h1; rw [hp] at h2; cases h1; cases h2
  have ht : q.t = p.t := by rw [h3]
  have guess : (⟨q.x - dt * s.1, q.y - dt * s.2.1, q.z + dt * s.2.2, q.t⟩ : Coord ℝ) =
      ⟨p.x, p.y, p.z + 2 * (dt * s.2.2), p.t⟩ := by
    rw [h3]; simp only [Coord.mk.injEq, and_true]; refine ⟨?_, ?_, ?_⟩ <;> ring
  unfold Deformation.inverse
  rw [ht, hdt]
  unfold reverse
  simp only [except_bind_ok, hq, num_sub, num_mul, num_add]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  obtain ⟨n, hn⟩ : ∃ n, Std.Legacy.Range.size [0:Rs.loopFuel] = n + 1 :=
    ⟨Rs.loopFuel - 1, by simp [Std.Legacy.Range.size, Rs.loopFuel]⟩
  rw [hn, List.range'_succ, List.forIn_cons]
  simp only [guess, hg, except_bind_ok]
  have ex : p.x + dt * s.1 - q.x = 0 := by rw [h3]; ring
  have ey : p.y + dt * s.2.1 - q.y = 0 := by rw [h3]; ring
  have ez : p.z + 2 * (dt * s.2.2) - dt * s.2.2 - q.z = 0 := by rw [h3]; ring
  have small : √((0 : ℝ) ^ 2 + 0 ^ 2) ≤ TOL := by
    simp only [TOL]; norm_num
  have e1 : q.x - dt * s.1 = p.x := by rw [h3]; ring
  have e2 : q.y - dt * s.2.1 = p.y := by rw [h3]; ring
  have e3 : q.z - dt * s.2.2 = p.z := by rw [h3]; ring
  simp only [num_add, num_sub, num_mul, num_hypot, e1, e2, e3, ex, ey, ez, small, or_true, if_true, add_zero,
    except_pure, except_bind_ok]

/-- A horizontal grid whose nodes all hold the same pair is read as that pair wherever the interpolation
answers, the tolerance bands around the edges included. -/
theorem hgrid_constant (grid : Gen.projections.models.grid.Grid ℝ) (x y u v : ℝ) (be bn : Int) (r : ℝ × ℝ)
    (hu : ∀ i j w, grid.value i j be = some w → w = u) (hv : ∀ i j w, grid.value i j bn = some w → w = v)
    (ok : hgrid_interpolate grid x y be bn = .ok r) : r = (u, v) := by
  have hn : ∀ i j s, node grid i j be bn = .ok s → s = (u, v) := by
    intro i j s h
    unfold node at h
    cases h1 : grid.value i j be with
    | none => simp [h1, Rs.okOr, bind, Except.bind] at h
    | some a =>
      cases h2 : grid.value i j bn with
      | none => simp [h1, h2, Rs.okOr, bind, Except.bind] at h
      | some b =>
        simp [h1, h2, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
        rw [← h, hu i j a h1, hv i j b h2]
  have key : ∀ fx fy a : ℝ, (1 - fx) * (1 - fy) * a + fx * (1 - fy) * a + (1 - fx) * fy * a + fx * fy * a = a :=
    fun _ _ _ => by ring
  unfold hgrid_interpolate at ok
  simp only [except_throw, except_bind_error, except_bind_ok] at ok
  repeat' first
    | (obtain ⟨w, hw, ok⟩ := bind_eq_ok ok; try (cases hn _ _ _ hw))
    | split at ok
    | (cases ok; done)
  all_goals
    simp only [except_bind_ok, except_pure, Except.ok.injEq] at ok
    repeat' first
      | (obtain ⟨w, hw, ok⟩ := bind_eq_ok ok; try (cases hn _ _ _ hw))
      | (cases ok; done)
    all_goals
      subst ok
      simp only [one_lit]
      exact Prod.ext (key _ _ _) (key _ _ _)

end ProjModel.Gen.projections.models.deformation
