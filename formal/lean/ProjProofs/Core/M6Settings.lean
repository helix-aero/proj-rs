import ProjProofs.LemmasC
import ProjModel.Gen.crs.s01
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_iso.s17

/-! # `proj`, `crs`, `proj_iso`, `engine`: the last settings, the units of a table, and what a step reads and writes

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6Settings

open LotC

variable {α : Type} [Num α]

/-- The factor of a unit is the one of its row; a unit without a factor is refused, never taken as 1; a failure of the
database is kept. -/
theorem m6_factor_of (c : Gen.outside.Connection α) (code : String) :
    (∀ e, Gen.crs.unit_of (α := α) c "EPSG" code = .error e → Gen.crs.factor_of (α := α) c code = .error e) ∧
    (∀ k f n, Gen.crs.unit_of (α := α) c "EPSG" code = .ok (k, some f, n) → Gen.crs.factor_of (α := α) c code = .ok f) ∧
    (∀ k n, Gen.crs.unit_of (α := α) c "EPSG" code = .ok (k, none, n) → ∃ e, Gen.crs.factor_of (α := α) c code = .error e) := by
  refine ⟨fun e h => ?_, fun k f n h => ?_, fun k n h => ?_⟩
  · unfold Gen.crs.factor_of; rw [h]; rfl
  · unfold Gen.crs.factor_of; rw [h]; rfl
  · unfold Gen.crs.factor_of; rw [h]; exact ⟨_, rfl⟩

/-- The step to geocentric coordinates and the one back are the same words, but for `+inv` in front. -/
theorem m6_cart_step (e : Gen.crs.Earth α) :
    Gen.crs.cart_step .Inverse e = "+inv " ++ Gen.crs.cart_step .Forward e := by
  unfold Gen.crs.cart_step
  dsimp only
  rw [String.append_assoc, String.append_assoc, String.empty_append]

/-- A pair is said to have no inverse only when the inverse of the point (0, 0) fails for that reason: any other failure,
a point out of the domain for one, does not tell it. -/
theorem m6_has_inverse (p : Gen.proj_iso.IsoPipeline α) :
    p.has_inverse = false ↔ p.run (Gen.engine.Coord.xy (0.0 : α) (0.0 : α)) .Inverse #[] = .error (.Step .NoInverse) := by
  unfold Gen.proj_iso.IsoPipeline.has_inverse
  dsimp only
  cases h : p.run (Gen.engine.Coord.xy (0.0 : α) (0.0 : α)) .Inverse #[] with
  | ok a => cases p.route <;> simp [id_run, id_pure, Except.map]
  | error e =>
    cases p.route <;> cases e <;> first
      | (simp [id_run, id_pure, Except.map]; done)
      | (rename_i t; cases t <;> simp [id_run, id_pure, Except.map])

/-- The rules of `+init` and the functions for the files are kept by the builder, and touch neither its paths nor its
network; taking the writable directory away leaves the paths. -/
theorem m6_builder_rest (b : Gen.proj.ProjBuilder α) (r : Gen.iso19111.json.InitRules) (a : Gen.file_api.FileApi α) :
    (b.set_init_rules r).net.init_rules = some r ∧ (b.set_init_rules r).search_paths = b.search_paths ∧
      (b.set_init_rules r).net.enabled = b.net.enabled ∧ (b.set_file_api a).net.file_api.isSome = true ∧
      (b.set_file_api a).search_paths = b.search_paths ∧ (b.set_file_api a).net.enabled = b.net.enabled ∧
      b.clear_user_writable_directory.search_paths = b.search_paths :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.M6Settings
