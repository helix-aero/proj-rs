import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s03

/-! # `+units`, `+to_meter` and `+proj=axisswap` in a projected pipeline -/

namespace ProjProofs.BuildK3

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

private theorem z0u : (0.0 : ℝ) = 0 := by norm_num
private theorem o1u : (1.0 : ℝ) = 1 := by norm_num

private def relabel (u : UnitOfMeasure ℝ) (a : Axis ℝ) : Axis ℝ :=
  if a.unit.kind = UnitKind.Linear then { a with unit := u } else a

/-- `unitconvert` onto the output of a projection: refused unless it starts from metres and names a unit;
otherwise every linear axis of a two-axis projected CRS takes that unit and nothing else changes. -/
theorem projected_unit_applied (p : ProjectedCRS ℝ) (x y : Axis ℝ) (step : PipeStep) (u : UnitOfMeasure ℝ)
    (hax : p.coordinate_system.axes = #[x, y])
    (hin : step_value (α := ℝ) step "xy_in" = "m")
    (hout : (step_value (α := ℝ) step "xy_out").isEmpty = false)
    (hu : unit_from_xy_out (α := ℝ) (step_value (α := ℝ) step "xy_out") = .ok u) :
    apply_projected_unit (.Projected p) step = .ok (.Projected { p with coordinate_system :=
      { p.coordinate_system with axes := #[
        if x.unit.kind = UnitKind.Linear then { x with unit := u } else x,
        if y.unit.kind = UnitKind.Linear then { y with unit := u } else y] } }) := by
  have r : Rs.rangeI 0 2 = #[0, 1] := by
    apply Array.toList_inj.1; simp [Rs.rangeI, List.range_succ]
  obtain ⟨id, base, conv, ⟨cid, axes⟩, imp⟩ := p
  simp only at hax
  subst hax
  unfold apply_projected_unit
  by_cases hx : x.unit.kind = UnitKind.Linear <;> by_cases hy : y.unit.kind = UnitKind.Linear <;>
    simp [hin, hout, hu, hx, hy, r, bind, Except.bind, pure, Except.pure, ← Array.forIn_toList,
      Rs.idx, Rs.setIdx]

/-- Input other than metres, or no output unit, is refused. -/
theorem projected_unit_refused (crs : Crs ℝ) (step : PipeStep)
    (h : step_value (α := ℝ) step "xy_in" ≠ "m" ∨ (step_value (α := ℝ) step "xy_out").isEmpty = true) :
    apply_projected_unit crs step = .error (.Invalid "unhandled values for xy_in and/or xy_out") := by
  unfold apply_projected_unit
  simp only [if_pos h]
  rfl

/-- A named `xy_out` unit is written back as the same `+units=`: km, m, ft, us-ft round-trip. -/
theorem units_round_trip (name : String) (h : name ∈ ["km", "m", "ft", "us-ft"]) :
    ∃ u, unit_from_xy_out (α := ℝ) name = .ok u ∧ u.kind = UnitKind.Linear ∧
      linear_unit_clause u = "+units=" ++ name := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
  · refine ⟨_, rfl, rfl, ?_⟩
    norm_num [linear_unit_clause, UnitOfMeasure.conversion_to_si, UnitOfMeasure.new,
      Gen.projections.conversions.linear_proj_unit, Gen.projections.conversions.named_units,
      num_ofScientific, z0u, o1u]

/-- `+proj=axisswap` is refused when inverted or when `order` has fewer than two entries, and only then. -/
theorem swap_order_accepts (steps : Array PipeStep) (i : ℤ) :
    (∃ o, swap_order (α := ℝ) steps (some i) = .ok o) ↔
      (Rs.idx steps i).inverted = false ∧
        2 ≤ (Rs.split (step_value (α := ℝ) (Rs.idx steps i) "order") (Rs.pChar ',')).size := by
  unfold swap_order
  have c : ((Int.ofNat (Rs.split (step_value (α := ℝ) (Rs.idx steps i) "order") (Rs.pChar ',')).size) < 2) ↔
      ¬ 2 ≤ (Rs.split (step_value (α := ℝ) (Rs.idx steps i) "order") (Rs.pChar ',')).size := by
    rw [Int.ofNat_eq_natCast]; omega
  by_cases hv : (Rs.idx steps i).inverted = true
  · simp [hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  by_cases h : 2 ≤ (Rs.split (step_value (α := ℝ) (Rs.idx steps i) "order") (Rs.pChar ',')).size
  · have h1 : ¬ (Int.ofNat (Rs.split (step_value (α := ℝ) (Rs.idx steps i) "order") (Rs.pChar ',')).size) < 2 := by
      rw [c]; exact not_not_intro h
    rw [Bool.not_eq_true] at hv
    simp only [hv, if_neg h1]
    exact ⟨fun _ => ⟨trivial, h⟩, fun _ => ⟨_, rfl⟩⟩
  · simp only [if_neg hv, if_pos (c.2 h)]
    constructor
    · rintro ⟨o, ho⟩; cases ho
    · exact fun k => absurd k.2 h

end ProjProofs.BuildK3
