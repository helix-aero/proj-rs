import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.s14
import ProjModel.Gen.projections.models.s01
import ProjModel.Gen.projections.models.deformation.s09

/-! # The models of `src/projections/models`: which are built, numbers read in the files, the size of a velocity -/

namespace ProjModel.Gen.projections.models.Q5

open ProjModel ProjModel.Gen.projections.models

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- **The operations with a model are four, no more**: `deformation`, `defmodel`, `tinshift` and `horner`; the reader of steps answers "not
mine" exactly for the other names, which are those for which no key is known. -/
theorem q5_build (name : String) (params : engine.Params) (frame : engine.Frame α) :
    (build name params frame = .ok none ↔ name ∉ ["deformation", "defmodel", "tinshift", "horner"]) ∧
      (extra_keys (α := α) name = none ↔ name ∉ ["deformation", "defmodel", "tinshift", "horner"]) := by
  have keys : extra_keys (α := α) name = none ↔ name ∉ ["deformation", "defmodel", "tinshift", "horner"] := by
    unfold extra_keys
    split
    · simp
    · simp
    · simp
    · simp
    · rename_i a b c d
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, true_iff]
      exact ⟨a, b, c, d⟩
  refine ⟨?_, keys⟩
  unfold build
  dsimp only
  split
  · refine ⟨fun h => ?_, fun h => absurd (by simp) h⟩
    obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · refine ⟨fun h => ?_, fun h => absurd (by simp) h⟩
    obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · refine ⟨fun h => ?_, fun h => absurd (by simp) h⟩
    obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · refine ⟨fun h => ?_, fun h => absurd (by simp) h⟩
    obtain ⟨_, _, h⟩ := q5_bind h; cases h
  · rename_i a b c d
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun _ => ⟨a, b, c, d⟩, fun _ => rfl⟩

/-- **A number of a file is refused exactly when the file ends before it**, for the four kinds read in the grids of models, whatever the
order of the bytes. The place asked for is not negative. -/
theorem q5_read_numbers (bytes : Array Int) (offset : Int) (little : Bool) (h : 0 ≤ offset) :
    (grid.f32_at (α := α) bytes offset little = none ↔ (bytes.size : Int) < offset + 4) ∧
      (grid.f64_at (α := α) bytes offset little = none ↔ (bytes.size : Int) < offset + 8) ∧
      (grid.i32_at (α := α) bytes offset little = none ↔ (bytes.size : Int) < offset + 4) ∧
      (grid_tiff.u32_at (α := α) bytes offset = none ↔ (bytes.size : Int) < offset + 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold grid.f32_at
    by_cases c : offset + 4 ≤ (bytes.size : Int)
    · rw [if_pos ⟨by omega, c⟩]; cases little <;> simp <;> omega
    · rw [if_neg (fun k => c k.2)]; simp; omega
  · unfold grid.f64_at
    by_cases c : offset + 8 ≤ (bytes.size : Int)
    · rw [if_pos ⟨by omega, c⟩]; cases little <;> simp <;> omega
    · rw [if_neg (fun k => c k.2)]; simp; omega
  · unfold grid.i32_at
    by_cases c : offset + 4 ≤ (bytes.size : Int)
    · rw [if_pos ⟨by omega, c⟩]; cases little <;> simp <;> omega
    · rw [if_neg (fun k => c k.2)]; simp; omega
  · unfold grid_tiff.u32_at
    by_cases c : offset + 4 ≤ (bytes.size : Int)
    · rw [if_pos ⟨by omega, c⟩]; simp; omega
    · rw [if_neg (fun k => c k.2)]; simp; omega

/-- **A tag of 16 bits of a TIFF grid** is a number from 0 to 65535, read in an entry with this tag, which holds one short or one
long number; a long number that does not fit is refused, not cut. -/
theorem q5_entry_u16 (entries : Array grid_tiff.Entry) (tag v : Int) (h : grid_tiff.entry_u16 (α := α) entries tag = some v) :
    0 ≤ v ∧ v ≤ 65535 ∧ ∃ e ∈ entries, e.tag = tag ∧ e.n = 1 ∧ (e.kind = 3 ∨ (e.kind = 4 ∧ e.raw = v)) := by
  unfold grid_tiff.entry_u16 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  have hm : e ∈ entries := Array.mem_of_find?_eq_some he
  have ht : e.tag = tag := by simpa using Array.find?_some he
  have fit : ∀ x : Int, (if 0 ≤ x ∧ x ≤ 2 ^ 16 - 1 then Except.ok x else Except.error ()).toOption = some v → 0 ≤ v ∧ v ≤ 65535 ∧ x = v := by
    intro x hx
    split at hx
    · rename_i c; cases hx; exact ⟨c.1, by omega, rfl⟩
    · cases hx
  split at h
  · rename_i c
    obtain ⟨a, b, -⟩ := fit _ h
    exact ⟨a, b, e, hm, ht, c.2, .inl c.1⟩
  · split at h
    · rename_i c
      obtain ⟨a, b, d⟩ := fit _ h
      exact ⟨a, b, e, hm, ht, c.2, .inr ⟨c.1, d⟩⟩
    · cases h

/-- **A text of a TIFF grid lies inside the file**: it is in an entry with this tag, of the kind of texts, and one of more than four
bytes ends before the end of the file, or there is no text. -/
theorem q5_ascii (entries : Array grid_tiff.Entry) (bytes : Array Int) (tag : Int) (text : String)
    (h : grid_tiff.ascii (α := α) entries bytes tag = some text) :
    ∃ e ∈ entries, e.tag = tag ∧ e.kind = 2 ∧ 0 ≤ e.n ∧ (e.n ≤ 4 ∨ (0 ≤ e.raw ∧ e.raw + e.n ≤ bytes.size)) := by
  unfold grid_tiff.ascii at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  have hm : e ∈ entries := Array.mem_of_find?_eq_some he
  have ht : e.tag = tag := by simpa using Array.find?_some he
  split at h
  · simp at h
  rename_i k
  refine ⟨e, hm, ht, by simpa using k, ?_⟩
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨len, hl, h⟩ := h
  have ck : ∀ x y : Int, (if 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 then Except.ok x else Except.error ()).toOption = some y → 0 ≤ x ∧ x = y := by
    intro x y hx
    split at hx
    · rename_i c; cases hx; exact ⟨c.1, rfl⟩
    · cases hx
  obtain ⟨n0, rfl⟩ := ck _ _ hl
  refine ⟨n0, ?_⟩
  by_cases c : e.n ≤ 4
  · exact .inl c
  · right
    rw [if_neg c] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨start, hs, stop, he, h⟩ := h
    obtain ⟨r0, rfl⟩ := ck _ _ hs
    refine ⟨r0, ?_⟩
    unfold Rs.checkedI at he
    split at he
    · cases he
      split at h
      · rename_i q; exact q.2
      · simp at h
    · cases he

/-- **The value of a node is its sample times the scale, plus the offset**, over the reals: skipping the product when the scale is 1 and the
offset 0 changes nothing. -/
theorem q5_scaled (value scale offset : ℝ) : grid_tiff.scaled value scale offset = value * scale + offset := by
  unfold grid_tiff.scaled
  split
  · rename_i c
    have h1 : scale = 1.0 := by simpa using c.1
    have h2 : offset = 0.0 := by simpa using c.2
    rw [h1, h2]; norm_num
  · rfl

/-- **The numbers of a node kept on 32 bits**: a size that fits is unchanged; a real position always gives a number between the bounds, never
wrapped, and a whole one that fits gives itself. -/
theorem q5_i32 (n : Int) (h0 : -(2 ^ 31) ≤ n) (h1 : n ≤ 2 ^ 31 - 1) (x : ℝ) :
    deformation.i32_width (α := ℝ) n = n ∧ -(2 ^ 31) ≤ deformation.trunc_i32 x ∧ deformation.trunc_i32 x ≤ 2 ^ 31 - 1 ∧
      deformation.trunc_i32 (n : ℝ) = n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold deformation.i32_width Rs.wrapI; dsimp only; split <;> omega
  · exact (LotC.satInt_range _ _ (by norm_num) x).1
  · exact (LotC.satInt_range _ _ (by norm_num) x).2
  · exact LotC.satInt_int _ _ n h0 h1

/-- **The velocity added to a geocentric point has the length of the one read in the grids**, in metres for millimetres: turning
east, north and up to the axes of the Earth lengthens and shortens nothing. -/
theorem q5_shift (self : deformation.Deformation ℝ) (coord : engine.Coord ℝ) (dx dy dz : ℝ)
    (h : deformation.Deformation.shift self coord = .ok (dx, dy, dz)) :
    ∃ lam phi east north up : ℝ, (match self.grids with
        | .Generic sets => deformation_generic.sample sets lam phi = .ok (east, north, up)
        | .Split horizontal vertical => deformation.sample_horizontal horizontal lam phi = .ok (east, north) ∧
            deformation.sample_vertical vertical lam phi = .ok up) ∧
      √(dx ^ 2 + dy ^ 2 + dz ^ 2) = √(east ^ 2 + north ^ 2 + up ^ 2) / 1000 := by
  unfold deformation.Deformation.shift at h
  generalize engine.cartesian_to_geodetic self.earth coord.x coord.y coord.z = g at h
  obtain ⟨lam, phi, hh⟩ := g
  have turn : ∀ e n u : ℝ, deformation.enu_to_geocentric lam phi (e / 1000.0) (n / 1000.0) (u / 1000.0) = (dx, dy, dz) →
      √(dx ^ 2 + dy ^ 2 + dz ^ 2) = √(e ^ 2 + n ^ 2 + u ^ 2) / 1000 := by
    intro e n u k
    unfold deformation.enu_to_geocentric at k
    simp only [Prod.mk.injEq] at k
    obtain ⟨rfl, rfl, rfl⟩ := k
    have t : (1000 : ℝ) = √(1000 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    rw [t, ← Real.sqrt_div (by positivity)]
    congr 1
    simp only [LotC.num_add, LotC.num_sub, LotC.num_mul, LotC.num_neg, num_sin, num_cos]
    have h1 := Real.sin_sq_add_cos_sq lam
    have h2 := Real.sin_sq_add_cos_sq phi
    generalize Real.sin lam = S at *
    generalize Real.cos lam = C at *
    generalize Real.sin phi = s at *
    generalize Real.cos phi = c at *
    norm_num
    linear_combination ((-s * n + c * u) ^ 2 + e ^ 2) / 1000000 * h1 + (n ^ 2 + u ^ 2) / 1000000 * h2
  dsimp only at h
  cases hg : self.grids with
  | Generic sets =>
    rw [hg] at h
    obtain ⟨⟨e, n, u⟩, h1, h⟩ := q5_bind h
    cases h
    exact ⟨lam, phi, e, n, u, h1, turn e n u rfl⟩
  | Split a b =>
    rw [hg] at h
    obtain ⟨⟨e, n⟩, h1, h⟩ := q5_bind h
    obtain ⟨u, h2, h⟩ := q5_bind h
    cases h
    exact ⟨lam, phi, e, n, u, ⟨h1, h2⟩, turn e n u rfl⟩

end ProjModel.Gen.projections.models.Q5
