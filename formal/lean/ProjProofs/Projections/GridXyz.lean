import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `xyzgridshift`: the direct and the iterative application of the grid -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The point moved from `input` by `factor` times the shift `d`; the time is that of `input`. -/
noncomputable def xyzAt (input : engine.Coord ℝ) (factor : ℝ) (d : ℝ × ℝ × ℝ) : engine.Coord ℝ :=
  { x := input.x + factor * d.1, y := input.y + factor * d.2.1, z := input.z + factor * d.2.2, t := input.t }

/-- The shift that the grids give at the geodetic position of a cartesian point. -/
noncomputable def deltaAt (shift : XyzShift ℝ) (sets : Array (GridSet ℝ)) (p : engine.Coord ℝ) :
    Except engine.TransformError (ℝ × ℝ × ℝ) :=
  grid_delta shift sets (engine.cartesian_to_geodetic shift.earth p.x p.y p.z).1
    (engine.cartesian_to_geodetic shift.earth p.x p.y p.z).2.1

/-- The square of the step the loop compares with `1e-10`. -/
def step2 (a b : engine.Coord ℝ) : ℝ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2 + (a.z - b.z) ^ 2

/-- The direct way reads the shift once, at the point it is given. -/
theorem direct_xyz_spec (shift : XyzShift ℝ) (sets : Array (GridSet ℝ)) (c q : engine.Coord ℝ) (factor : ℝ)
    (h : direct_xyz shift sets c factor = .ok q) : ∃ d, deltaAt shift sets c = .ok d ∧ q = xyzAt c factor d := by
  unfold direct_xyz at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  obtain ⟨dx, dy, dz⟩ := d
  refine ⟨_, hd, ?_⟩
  cases h
  rfl

/-- The iterative way answers `input + factor * shift(prev)` where `prev` is the point before the last step; the
last step is below `1e-5` metre, or the ten steps were all taken (and the answer is returned all the same). -/
theorem iterative_xyz_exit (shift : XyzShift ℝ) (sets : Array (GridSet ℝ)) (input q : engine.Coord ℝ) (factor : ℝ)
    (h : iterative_xyz shift sets input factor = .ok q) :
    ∃ prev d, deltaAt shift sets prev = .ok d ∧ q = xyzAt input factor d ∧
      (step2 prev q < 1.0e-10 ∨ ∃ p : ℕ → engine.Coord ℝ, p 0 = input ∧ p 9 = prev ∧
        ∀ k < 9, (∃ e, deltaAt shift sets (p k) = .ok e ∧ p (k + 1) = xyzAt input factor e) ∧ ¬ step2 (p k) (p (k + 1)) < 1.0e-10) := by
  unfold iterative_xyz at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases h
  refine range_inv_e 0 10 (by norm_num) input r _ (fun i s => ∃ p : ℕ → engine.Coord ℝ, p 0 = input ∧ p i.toNat = s ∧ s.t = input.t ∧
      (∀ k < i.toNat, (∃ e, deltaAt shift sets (p k) = .ok e ∧ p (k + 1) = xyzAt input factor e) ∧ ¬ step2 (p k) (p (k + 1)) < 1.0e-10))
    (fun s => ∃ prev d, deltaAt shift sets prev = .ok d ∧ ({ s with t := input.t } : engine.Coord ℝ) = xyzAt input factor d ∧
      (step2 prev { s with t := input.t } < 1.0e-10 ∨ ∃ p : ℕ → engine.Coord ℝ, p 0 = input ∧ p 9 = prev ∧
        ∀ k < 9, (∃ e, deltaAt shift sets (p k) = .ok e ∧ p (k + 1) = xyzAt input factor e) ∧ ¬ step2 (p k) (p (k + 1)) < 1.0e-10))
    ?_ ?_ ?_ hr
  · exact ⟨fun _ => input, rfl, rfl, rfl, fun k hk => absurd hk (by simp)⟩
  · rintro s ⟨p, p0, pl, st, hp⟩
    obtain ⟨⟨e, he, e9⟩, -⟩ := hp 9 (by decide)
    have es : s = xyzAt input factor e := pl.symm.trans e9
    have eq : ({ s with t := input.t } : engine.Coord ℝ) = xyzAt input factor e := by rw [es]; rfl
    exact ⟨p 9, e, he, eq, Or.inr ⟨p, p0, rfl, fun k hk => hp k (by simp; omega)⟩⟩
  · rintro i s t hi0 hi ⟨p, p0, pl, st, hp⟩ hf
    obtain ⟨d, hd, hf⟩ := bind_eq_ok hf
    obtain ⟨dx, dy, dz⟩ := d
    simp only [num_add, num_sub, num_mul, num_lt, num_powi, except_pure] at hf
    have hd' : deltaAt shift sets s = .ok (dx, dy, dz) := hd
    have err : (s.x - input.x - factor * dx) ^ (2 : ℤ) + (s.y - input.y - factor * dy) ^ (2 : ℤ) + (s.z - input.z - factor * dz) ^ (2 : ℤ)
        = step2 s (xyzAt input factor (dx, dy, dz)) := by
      simp only [step2, xyzAt, zpow_ofNat]; ring
    have nw : ({ x := input.x + factor * dx, y := input.y + factor * dy, z := input.z + factor * dz, t := s.t } : engine.Coord ℝ)
        = xyzAt input factor (dx, dy, dz) := by rw [st]; rfl
    rw [err, nw] at hf
    split_ifs at hf with c <;> cases hf
    · exact ⟨s, _, hd', rfl, Or.inl c⟩
    · have ei : (i + 1).toNat = i.toNat + 1 := by omega
      refine ⟨Function.update p (i.toNat + 1) (xyzAt input factor (dx, dy, dz)), ?_, ?_, rfl, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact p0
      · rw [ei, Function.update_self]
      · intro k hk
        rw [ei] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h2 | h2
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hp k h2
        · subst h2
          rw [Function.update_of_ne (by omega), Function.update_self, pl]
          exact ⟨⟨_, hd', rfl⟩, c⟩

/-- There and back: applying the opposite factor directly to the iterated answer misses the input by exactly
`factor` times the change of the shift over the last step. -/
theorem xyz_round_trip_error (shift : XyzShift ℝ) (sets : Array (GridSet ℝ)) (input q back : engine.Coord ℝ) (factor : ℝ)
    (h : iterative_xyz shift sets input factor = .ok q) (hb : direct_xyz shift sets q (-factor) = .ok back) :
    ∃ prev d e, deltaAt shift sets prev = .ok d ∧ deltaAt shift sets q = .ok e ∧
      back.x - input.x = factor * (d.1 - e.1) ∧ back.y - input.y = factor * (d.2.1 - e.2.1) ∧
      back.z - input.z = factor * (d.2.2 - e.2.2) ∧ back.t = input.t := by
  obtain ⟨prev, d, hd, rfl, -⟩ := iterative_xyz_exit shift sets input q factor h
  obtain ⟨e, he, rfl⟩ := direct_xyz_spec _ _ _ _ _ hb
  refine ⟨prev, d, e, hd, he, ?_, ?_, ?_, rfl⟩ <;> simp only [xyzAt] <;> ring

/-- `grid_ref` decides which way is iterated: always exactly one of the forward and the inverse. -/
theorem XyzShift.iteration_opposite (s : XyzShift ℝ) :
    (s.iteration .Forward = .Iterative ↔ s.grid_ref_is_input = false) ∧
    (s.iteration .Inverse = .Iterative ↔ s.grid_ref_is_input = true) ∧ s.iteration .Forward ≠ s.iteration .Inverse := by
  cases h : s.grid_ref_is_input <;> simp [XyzShift.iteration, h]

end ProjModel.Gen.projections.gridshift
