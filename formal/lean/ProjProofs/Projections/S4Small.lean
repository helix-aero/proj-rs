import ProjProofs.Reals
import ProjModel.Gen.engine.failure_log.s00
import ProjModel.Gen.projections.calcofi.s02
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s01
import ProjModel.Gen.projections.gridshift.s04
import ProjModel.Gen.projections.gridshift.ntv2.s00
import ProjModel.Gen.projections.models.deformation.s09
import ProjModel.Gen.projections.sterea.s01

/-! # Small functions of `src/projections`: what a step declares, conversions of numbers, the clock, the grid files -/

namespace ProjModel.S4Small

open ProjModel Gen Gen.projections

variable {α : Type} [Num α]

/-- The operations that do not check the longitude and the latitude before they run are exactly these three. -/
theorem s4_skips_prepare (n : String) :
    engine.failure_log.skips_prepare (α := α) n = true ↔ n = "unitconvert" ∨ n = "axisswap" ∨ n = "pipeline" := by
  unfold engine.failure_log.skips_prepare
  split <;> simp_all

/-- By definition: the CalCOFI step takes radians and gives projected lengths; distances to it are taken on the ellipsoid of the
frame with a half-axis of 1. The step made of it declares the same. -/
theorem s4_calcofi_step (c : calcofi.Calcofi α) :
    c.input_kind = .Angular ∧ c.output_kind = .Projected ∧ c.distance_ellipsoid = (1.0, c.frame.earth.es) ∧
    c.toStep.input_kind = .Angular ∧ c.toStep.output_kind = .Projected ∧
    c.toStep.distance_ellipsoid = (1.0, c.frame.earth.es) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- By definition: distances of the deformation step are taken on its own ellipsoid, half-axis and squared eccentricity; the step
made of it declares the same. -/
theorem s4_deformation_step (d : models.deformation.Deformation α) :
    d.distance_ellipsoid = (d.earth.a, d.earth.es) ∧ d.toStep.distance_ellipsoid = (d.earth.a, d.earth.es) := ⟨rfl, rfl⟩

/-- By definition: a Gauss sphere that cannot be made is refused with PROJ's code 4096 and no text. -/
theorem s4_gauss_failure : sterea.gauss_failure (α := α) = .Rejected 4096 "" := rfl

/-- By definition: the conversion to `f32` is one rounding, the same in both files. Over the reals it changes nothing: the
rounding is not in the theorems. -/
theorem s4_f32_from_f64 (v : α) (x : ℝ) :
    gridshift.f32_from_f64 v = Num.toF32 v ∧ gridshift.ntv2.f32_from_f64 v = gridshift.f32_from_f64 v ∧
    gridshift.f32_from_f64 (α := ℝ) x = x ∧ gridshift.ntv2.f32_from_f64 (α := ℝ) x = x := ⟨rfl, rfl, rfl, rfl⟩

/-- Over the reals: the number is that of the integer, so the order and the differences are kept. -/
theorem s4_f64_u64 (a b : Int) :
    gridshift.f64_u64 (α := ℝ) a = a ∧ (gridshift.f64_u64 (α := ℝ) a < gridshift.f64_u64 (α := ℝ) b ↔ a < b) ∧
    gridshift.f64_u64 (α := ℝ) a - gridshift.f64_u64 (α := ℝ) b = ((a - b : Int) : ℝ) := by
  have e : ∀ n : Int, gridshift.f64_u64 (α := ℝ) n = n := fun _ => rfl
  refine ⟨rfl, ?_, ?_⟩
  · rw [e, e]; exact Int.cast_lt
  · rw [e, e]; push_cast; rfl

/-- Over the reals: the decimal year of the clock is 1970 and the seconds since then in years of 365.25 days; the seconds of the
clock are not known to the model. -/
theorem s4_now_year : gridshift.now_year (α := ℝ) = 1970 + (outside.unix_seconds (α := ℝ) : ℝ) / 31557600 := by
  have e : gridshift.now_year (α := ℝ) =
      (1970.0 : ℝ) + ((outside.unix_seconds (α := ℝ) : Int) : ℝ) / (((365.25 : ℝ) * (24.0 : ℝ)) * (3600.0 : ℝ)) := rfl
  rw [e]
  norm_num

/-- By definition: the file behind the lock, the value of the body. The lock, and the flag that keeps the
files open while the body runs, are not in the model. -/
theorem s4_files {T : Type} [Inhabited T] (f : grid_file.GridFile α) (b : Unit → T) :
    gridshift.lock_file f = f ∧ gridshift.with_files_kept_open (α := α) b = b () := ⟨rfl, rfl⟩

end ProjModel.S4Small
