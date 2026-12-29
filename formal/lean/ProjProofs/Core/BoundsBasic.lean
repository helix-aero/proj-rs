import ProjProofs.LemmasC
import ProjModel.Gen.proj.bounds.s02

/-! # `proj/bounds.rs`: the extremes of the sampled points, the ring walk, the pole test -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.proj.bounds

open LotC

theorem BoundsB.cmin_cmax (a b : ℝ) : cmin a b = min a b ∧ cmax a b = max a b := by
  constructor
  · unfold cmin
    show (if b < a then b else a) = min a b
    split_ifs with h
    · rw [min_eq_right h.le]
    · rw [min_eq_left (not_lt.mp h)]
  · unfold cmax
    show (if a < b then b else a) = max a b
    split_ifs with h
    · rw [max_eq_right h.le]
    · rw [max_eq_left (not_lt.mp h)]

/-- The pole is in the box exactly when the point the way back gives for it is strictly inside: longitude 0 for
it, in the axis order of the output. -/
theorem BoundsB.pole_in_box_iff (b : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (o : Order) (lat x0 y0 x1 y1 : ℝ) :
    pole_in_box b o lat #[x0, y0, x1, y1] = true ↔
      let p := if o = Order.LonLat then b 0 lat 0 else b lat 0 0
      x0 < p.1 ∧ p.1 < x1 ∧ y0 < p.2.1 ∧ p.2.1 < y1 := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold pole_in_box
  cases o <;> simp [z, and_assoc] <;> tauto

/-- `find_previous_index` answers a place of the array, and either a value there that is not `HUGE` or, when the
walk went all the way round, the place it started from. -/
theorem BoundsB.find_previous_index_spec (index : Int) (data : Array ℝ) (h0 : 0 ≤ index) (h1 : index < data.size)
    (hf : data.size ≤ 1000000) :
    0 ≤ find_previous_index index data ∧ find_previous_index index data < data.size ∧
      (Rs.idx data (find_previous_index index data) ≠ (HUGE : ℝ) ∨ find_previous_index index data = index) := by
  unfold find_previous_index
  simp only [id_run, id_pure, bind_pure, Int.ofNat_eq_natCast]
  refine while_inv Rs.loopFuel _ _
    (fun p : Int => 0 ≤ p ∧ p < data.size)
    (fun p : Int => 0 ≤ p ∧ p < data.size ∧ (Rs.idx data p ≠ (HUGE : ℝ) ∨ p = index))
    (fun p : Int => (if index ≤ p then p - index else p - index + data.size).toNat) ?_ ?_ ?_
  · split_ifs <;> omega
  · have : Rs.loopFuel = 1000000 := rfl
    split_ifs <;> omega
  · rintro i p ⟨a, b⟩
    by_cases c : Num.eq (Rs.idx data p) (HUGE : ℝ) ∧ p ≠ index
    · refine Or.inr ⟨if p = 0 then (data.size : Int) - 1 else p - 1, ?_, ?_, ?_⟩
      · rw [if_neg (not_not_intro c)]
      · split_ifs <;> omega
      · have := c.2
        split_ifs <;> omega
    · refine Or.inl ⟨p, by rw [if_pos c], a, b, ?_⟩
      rcases not_and_or.mp c with c | c
      · exact Or.inl c
      · exact Or.inr (not_not.mp c)

/-- The neighbour just before is the answer when it is not `HUGE`. -/
theorem BoundsB.find_previous_index_adjacent (index : Int) (data : Array ℝ)
    (h : Rs.idx data (if index = 0 then (data.size : Int) - 1 else index - 1) ≠ (HUGE : ℝ)) :
    find_previous_index index data = if index = 0 then (data.size : Int) - 1 else index - 1 := by
  unfold find_previous_index
  simp only [id_run, id_pure, bind_pure, Int.ofNat_eq_natCast]
  refine while_inv Rs.loopFuel _ _ (fun p : Int => p = if index = 0 then (data.size : Int) - 1 else index - 1)
    (fun p : Int => p = if index = 0 then (data.size : Int) - 1 else index - 1) (fun _ => 0) rfl
    (by show 0 < 1000000; omega) ?_
  rintro i p rfl
  have c : ¬ (Num.eq (Rs.idx data (if index = 0 then (data.size : Int) - 1 else index - 1)) (HUGE : ℝ) ∧
      (if index = 0 then (data.size : Int) - 1 else index - 1) ≠ index) := fun c => h c.1
  exact Or.inl ⟨_, by rw [if_pos c], rfl⟩

end ProjModel.Gen.proj.bounds
