import ProjProofs.Reals
import ProjModel.Gen.proj_iso.s00
import ProjModel.Gen.proj_iso.s04
import ProjModel.Gen.proj_iso.s17

/-! # `src/proj_iso.rs`: the pair of CRSs, one point through it, a year in a text -/

namespace ProjModel.S4Route

open ProjModel Gen.proj_iso Gen.iso19111.model

variable {α : Type} [Num α]

/-- The operation reported is the one chosen, and the CRSs of the pair are the two ends of that operation, whatever its kind. -/
theorem s4_ends (p : IsoPipeline α) :
    p.chosen' = p.chosen ∧ p.source_crs = p.chosen'.source_crs ∧ p.target_crs = p.chosen'.target_crs ∧
    (∀ c, p.chosen = .Conversion c → p.source_crs = c.source ∧ p.target_crs = c.target) ∧
    (∀ t, p.chosen = .Transformation t → p.source_crs = t.source ∧ p.target_crs = t.target) ∧
    (∀ o, p.chosen = .Concatenated o → p.source_crs = o.source ∧ p.target_crs = o.target) := by
  refine ⟨rfl, rfl, rfl, fun c h => ?_, fun c h => ?_, fun c h => ?_⟩ <;>
    exact ⟨by unfold IsoPipeline.source_crs; rw [h]; rfl, by unfold IsoPipeline.target_crs; rw [h]; rfl⟩

/-- The side where a point comes in and the side where it goes out. -/
def s4_sides (p : IsoPipeline α) : Gen.proj.Direction → Side × Side
  | .Forward => (p.source, p.target)
  | .Inverse => (p.target, p.source)

/-- One point: it is given the epoch of the pair, put in the axis order of the side it comes from, run, and put back in the
order of the side it goes to. An answer and its log are those of the run, and there is an answer exactly when the run gives one;
otherwise the error is that of the run. -/
theorem s4_map_logged (p : IsoPipeline α) (c : Gen.engine.Coord α) (w : Gen.proj.Direction)
    (g : Array Gen.iso19111.alternatives.LogLine) :
    (∀ o l, p.map_logged c w g = .ok (o, l) ↔
      ∃ x, p.run ((s4_sides p w).1.in_pipeline_order (p.at_epoch c)) w g = .ok (x, l) ∧ o = (s4_sides p w).2.in_pipeline_order x) ∧
    (∀ e, p.map_logged c w g = .error e ↔ p.run ((s4_sides p w).1.in_pipeline_order (p.at_epoch c)) w g = .error e) := by
  have u : p.map_undated (p.at_epoch c) w g =
      (p.run ((s4_sides p w).1.in_pipeline_order (p.at_epoch c)) w g).map
        fun r => ((s4_sides p w).2.in_pipeline_order r.1, r.2) := by
    unfold IsoPipeline.map_undated
    cases w <;> dsimp only [s4_sides]
    · rcases p.run (p.source.in_pipeline_order (p.at_epoch c)) .Forward g with e | ⟨x, l⟩ <;> rfl
    · rcases p.run (p.target.in_pipeline_order (p.at_epoch c)) .Inverse g with e | ⟨x, l⟩ <;> rfl
  unfold IsoPipeline.map_logged
  dsimp only
  rw [u]
  rcases p.run ((s4_sides p w).1.in_pipeline_order (p.at_epoch c)) w g with e | ⟨x, l⟩
  · refine ⟨fun o l => ⟨fun h => (by cases h), fun ⟨x, h, _⟩ => (by cases h)⟩, fun e' => ?_⟩
    show Except.error e = Except.error e' ↔ _
    simp
  · refine ⟨fun o l' => ?_, fun e' => ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
    show Except.ok ((s4_sides p w).2.in_pipeline_order x, l) = Except.ok (o, l') ↔ _
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨x, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

/-- Over the reals: a whole year is written with no decimal, any other one with the shortest text that reads back. -/
theorem s4_format_year (y : ℝ) :
    ((∃ n : ℤ, y = n) → format_year (α := ℝ) y = Num.fixed 0 y) ∧
    ((¬ ∃ n : ℤ, y = n) → format_year (α := ℝ) y = Num.disp y) := by
  have t : (Num.eq (y - Num.trunc y) (0.0 : ℝ)) ↔ ∃ n : ℤ, y = n := by
    rw [num_eq]
    show y - Real'.trunc y = (0.0 : ℝ) ↔ _
    have z : (0.0 : ℝ) = 0 := by norm_num
    rw [z, sub_eq_zero]
    constructor
    · intro h
      unfold Real'.trunc at h
      split at h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    · rintro ⟨n, rfl⟩
      unfold Real'.trunc
      split <;> simp
  unfold format_year
  constructor
  · intro h; rw [ite_eq_left ⟨rfl, t.2 h⟩]
  · intro h; rw [ite_eq_right fun k => h (t.1 k.2)]

end ProjModel.S4Route
