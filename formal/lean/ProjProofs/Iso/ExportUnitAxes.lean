import ProjProofs.Iso.PipeHelmert
import ProjModel.Gen.iso19111.transform_export.s05

/-! # `iso19111::transform_export`: projected, geocentric and axis-reversal unit steps -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportUnitAxes
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjModel.Gen.iso19111.projstring ProjProofs.PipeHelmert LotC

theorem built_steps (f : PipelineFormatter) (n : String) (ps : List (String × String)) :
    built f n ps = { f with steps := f.steps ++ #[⟨n, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩] } := by
  unfold built; rw [Array.push_eq_append]

noncomputable def step (n : String) (ps : List (String × String)) : Step :=
  ⟨n, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩

/-- Whether the horizontal unit, and the height unit of a 3D system, are the metre. -/
noncomputable def metric (first : Axis ℝ) (height : Option (Axis ℝ)) : Bool :=
  units_equivalent (α := ℝ) first.unit (UnitOfMeasure.metre (α := ℝ)) &&
    (height.map fun h => units_equivalent (α := ℝ) h.unit (UnitOfMeasure.metre (α := ℝ))).getD true

noncomputable def cartParams (first : Axis ℝ) (height : Option (Axis ℝ)) : List (String × String) :=
  [("xy_in", "m")] ++ (if height.isSome then [("z_in", "m")] else []) ++
    [("xy_out", unit_text (α := ℝ) first.unit)] ++ height.toList.map fun h => ("z_out", unit_text (α := ℝ) h.unit)

/-- Metres to the units of a Cartesian system (nothing when metric), then its `axisswap` if it needs one. -/
noncomputable def cartSteps (axes : Array (Axis ℝ)) (first : Axis ℝ) : Array Step :=
  (if metric first (if axes.size = 3 then axes[2]? else none) = true then #[]
    else #[step "unitconvert" (cartParams first (if axes.size = 3 then axes[2]? else none))]) ++
  ((axes_order (α := ℝ) axes).toList.map fun o => step "axisswap" [("order", o)]).toArray

theorem cartesian_steps (axes : Array (Axis ℝ)) (first : Axis ℝ) (h0 : axes[0]? = some first)
    (f : PipelineFormatter) :
    cartesian_unit_and_axis_swap (α := ℝ) axes f = { f with steps := f.steps ++ cartSteps axes first } := by
  have g0 : Rs.getO axes 0 = some first := by simpa [Rs.getO] using h0
  have hh : (if (Int.ofNat axes.size) = 3 then (Rs.getO axes 2).map (Axis.unit' (α := ℝ)) else none) =
      (if axes.size = 3 then axes[2]? else none).map (fun a => a.unit) := by
    by_cases h : axes.size = 3
    · have e : (Int.ofNat axes.size) = 3 := by rw [h]; rfl
      have h2 : 2 < axes.size := by omega
      have g2 : Rs.getO axes 2 = some axes[2] := by simp [Rs.getO, h2]
      rw [if_pos e, if_pos h, g2]; simp [h2, Axis.unit']
    · have e : ¬(Int.ofNat axes.size) = 3 := fun c => h (by change (axes.size : ℤ) = 3 at c; omega)
      rw [if_neg e, if_neg h]; rfl
  unfold cartesian_unit_and_axis_swap cartSteps metric cartParams
  simp only [g0, hh, Id.run, id_pure, id_bind, Axis.unit']
  generalize (if axes.size = 3 then axes[2]? else none) = H
  rcases axes_order (α := ℝ) axes with _ | o <;> rcases H with _ | h <;>
    cases hm : units_equivalent (α := ℝ) first.unit (UnitOfMeasure.metre (α := ℝ)) <;>
    (try cases hz : units_equivalent (α := ℝ) h.unit (UnitOfMeasure.metre (α := ℝ))) <;>
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, Option.isSome_none,
      Option.isSome_some, Option.toList, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte, add_step_built, param_built, pure_bind,
      List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append] <;>
    simp [built, step, pure] <;> (try split_ifs) <;> (try simp_all) <;> (try (apply Array.toList_inj.mp; simp))

/-- A geocentric system in another unit than the metre gets one `unitconvert` from metres, the same unit for the three
axes; a metric one gets nothing. -/
theorem geocentric_unit_steps_eq (axes : Array (Axis ℝ)) (axis : Axis ℝ) (h0 : axes[0]? = some axis)
    (f : PipelineFormatter) :
    geocentric_unit_steps (α := ℝ) axes f = .ok
      (if units_equivalent (α := ℝ) axis.unit (UnitOfMeasure.metre (α := ℝ)) = true then f
       else built f "unitconvert" [("xy_in", "m"), ("z_in", "m"), ("xy_out", unit_text (α := ℝ) axis.unit),
         ("z_out", unit_text (α := ℝ) axis.unit)]) := by
  have g0 : Rs.getO axes 0 = some axis := by simpa [Rs.getO] using h0
  unfold geocentric_unit_steps
  simp only [g0]
  split_ifs with a b b <;> first
    | rfl
    | exact absurd a b
    | exact absurd b a
    | (rw [add_step_built, param_built, param_built, param_built, param_built]; rfl)

end ProjProofs.ExportUnitAxes
