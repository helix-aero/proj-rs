import ProjProofs.Iso.PipeHelmert
import ProjModel.Gen.iso19111.transform_export.s03
import ProjModel.Gen.iso19111.transform_export.s05

/-! # `iso19111::transform_export`: axis order reversal -/

namespace ProjProofs.ExportReversal
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjModel.Gen.iso19111.projstring ProjProofs.PipeHelmert LotC

theorem built_steps (f : PipelineFormatter) (n : String) (ps : List (String × String)) :
    built f n ps = { f with steps := f.steps ++ #[⟨n, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩] } := by
  unfold built; rw [Array.push_eq_append]

/-- The angular unit of the first axis of a geographic CRS. -/
noncomputable def angleOf (g : GeographicCRS ℝ) : UnitOfMeasure ℝ :=
  (Rs.idx (EllipsoidalCS.axes' (α := ℝ) (GeographicCRS.coordinate_system' (α := ℝ) g)) 0).unit

/-- Between two geographic CRSs: `axisswap +order=2,1`, then, only if the angular units differ, a `unitconvert` from
the source unit to the target unit (not the other way round). -/
theorem axis_order_reversal_steps (source target : Option (Crs ℝ)) (s t : GeographicCRS ℝ)
    (hs : source.bind (geographic_of (α := ℝ)) = some s) (ht : target.bind (geographic_of (α := ℝ)) = some t)
    (f : PipelineFormatter) :
    axis_order_reversal (α := ℝ) source target f = .ok
      (if units_equivalent (α := ℝ) (angleOf s) (angleOf t) = true then built f "axisswap" [("order", "2,1")]
       else built (built f "axisswap" [("order", "2,1")]) "unitconvert"
        [("xy_in", unit_text (α := ℝ) (angleOf s)), ("xy_out", unit_text (α := ℝ) (angleOf t))]) := by
  have first : (built f "axisswap" [("order", "2,1")]) =
      (PipelineFormatter.add_step (α := ℝ) f "axisswap").add_param (α := ℝ) "order" "2,1" := by
    rw [add_step_built, param_built]; rfl
  have second : ∀ (g : PipelineFormatter) (a b : String), built g "unitconvert" [("xy_in", a), ("xy_out", b)] =
      ((PipelineFormatter.add_step (α := ℝ) g "unitconvert").add_param (α := ℝ) "xy_in" a).add_param
        (α := ℝ) "xy_out" b := by
    intro g a b
    rw [add_step_built, param_built, param_built]; rfl
  unfold axis_order_reversal
  simp only [hs, ht, second, first]
  dsimp only [Axis.unit']
  change (if ¬units_equivalent (α := ℝ) (angleOf s) (angleOf t) = true then _ else _) = _
  by_cases h : units_equivalent (α := ℝ) (angleOf s) (angleOf t) = true
  · rw [if_neg (not_not_intro h), if_pos h]; rfl
  · rw [if_pos h, if_neg h]; rfl

end ProjProofs.ExportReversal
