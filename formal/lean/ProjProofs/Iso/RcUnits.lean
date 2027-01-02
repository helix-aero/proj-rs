import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.crs_ops.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s04

/-! # Changing the unit of the axes, or the identifier, of a system -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111

open LotC Gen.iso19111.model

/-- `alter_id` puts the one identifier given in place of all those of the system, and keeps its name. -/
theorem model.Crs.alter_id_spec (c : Crs ℝ) (space code : String) :
    (c.alter_id space code).identifiers = #[Identifier.new (α := ℝ) space code] ∧ (c.alter_id space code).name = c.name := by
  cases c with
  | Geodetic g => cases g <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem crs_ops.replace_linear_axis_twice (a : Axis ℝ) (u v : UnitOfMeasure ℝ) (h : u.kind = .Linear) :
    replace_linear_axis (replace_linear_axis a u) v = replace_linear_axis a v := by
  unfold replace_linear_axis
  simp only [id_run, id_pure, id_bind]
  by_cases k : a.unit.kind = .Linear
  · simp [k, h]
  · simp [k]

/-- Every axis in turn is given the new unit when its unit is linear; the axes keep their number, and nothing else in the system changes. -/
theorem crs_ops.cartesian_with_unit_spec (cs : CartesianCS ℝ) (u : UnitOfMeasure ℝ) :
    cartesian_with_unit cs u = { cs with axes := cs.axes.map fun a => replace_linear_axis a u } := by
  have ext (x y : Array (Axis ℝ)) (h : x.size = y.size) (g : ∀ j : ℕ, j < x.size → Rs.idx x j = Rs.idx y j) : x = y := by
    apply Array.ext h
    intro j h1 h2
    have := g j h1
    rwa [idx_eq _ _ (by simpa using h1), idx_eq _ _ (by simpa using h2)] at this
  unfold cartesian_with_unit
  simp only [id_run, id_pure, id_bind]
  refine range_inv 0 (Int.ofNat cs.axes.size) (by simp) cs _
    (fun i s => s.identified = cs.identified ∧ s.axes.size = cs.axes.size ∧
      ∀ j : ℕ, j < cs.axes.size → Rs.idx s.axes j = if (j : Int) < i then replace_linear_axis (Rs.idx cs.axes j) u else Rs.idx cs.axes j)
    (fun s => s = _) ⟨rfl, rfl, fun j _ => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro ⟨i, x⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [h1, ext x (cs.axes.map fun a => replace_linear_axis a u) (by simpa using h2) fun j hj => ?_]
    have k : j < cs.axes.size := h2 ▸ hj
    rw [h3 j k, if_pos (by simpa using k), idx_eq _ _ (by simpa using k), idx_eq _ _ (by simpa using k)]
    simp
  · intro i s h0 hi ⟨h1, h2, h3⟩
    refine Or.inr ⟨_, rfl, h1, by simp [Rs.setIdx, h2], fun j hj => ?_⟩
    have hi : i < cs.axes.size := hi
    show Rs.idx (Rs.setIdx s.axes i _) j = _
    rw [idx_setIdx _ _ _ _ h0 (by omega) (by omega)]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    by_cases e : (k : Int) = j
    · obtain rfl : k = j := by omega
      rw [if_pos rfl, if_pos (by omega), h3 k hj, if_neg (by omega)]
    · rw [if_neg e, h3 j hj]
      by_cases l : (j : Int) < k
      · rw [if_pos l, if_pos (by omega)]
      · rw [if_neg l, if_neg (by omega)]

/-- Given two linear units one after the other, the axes keep the last one. -/
theorem crs_ops.cartesian_with_unit_twice (cs : CartesianCS ℝ) (u v : UnitOfMeasure ℝ) (h : u.kind = .Linear) :
    cartesian_with_unit (cartesian_with_unit cs u) v = cartesian_with_unit cs v := by
  rw [cartesian_with_unit_spec, cartesian_with_unit_spec, cartesian_with_unit_spec]
  simp [Array.map_map, Function.comp_def, replace_linear_axis_twice _ u v h]

end ProjModel.Gen.iso19111
