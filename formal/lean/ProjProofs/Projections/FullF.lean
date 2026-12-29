import ProjProofs.Core.UnitsAxis
import ProjProofs.Projections.Axisswap

/-! # `axisswap`: from the parameters to the round trip -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.axisswap

/-- What `build` establishes (`WellFormed`) gives what the permutation theorems assume (`Valid`). -/
theorem AxisSwap.WellFormed.valid_full {a : AxisSwap ℝ} (h : a.WellFormed) : a.Valid :=
  ⟨⟨le_trans (by norm_num) h.count.1, h.count.2⟩, h.range, h.inj, h.sign, h.plain⟩

/-- Every `+proj=axisswap` that `build` accepts is undone by its inverse, both ways, on every coordinate. -/
theorem axisswap_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : build "axisswap" params f = .ok (some st)) (c : Gen.engine.Coord ℝ) :
    (∀ d, st.forward c = .ok d → st.inverse d = .ok c) ∧ (∀ d, st.inverse c = .ok d → st.forward d = .ok c) := by
  obtain ⟨a, rfl, w⟩ := build_wellFormed params f st hb
  have r := a.round_trip w.valid_full c
  constructor
  · intro d h
    change Except.ok (a.permute c false) = _ at h
    cases h
    show Except.ok (a.permute (a.permute c false) true) = _
    rw [r.1]
  · intro d h
    change Except.ok (a.permute c true) = _ at h
    cases h
    show Except.ok (a.permute (a.permute c true) false) = _
    rw [r.2]

end ProjModel.Gen.projections.axisswap
