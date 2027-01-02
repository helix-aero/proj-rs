import ProjProofs.LemmasC
import ProjModel.Gen.engine.datum_ops.s03

/-! # `datum_ops`: the Molodensky build, the refusal of `+transpose` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.datum_ops

open LotC

/-- `+proj=molodensky` needs the five shifts, and takes the abridged form only when `+abridged` is on. -/
theorem molodensky_built (p : Params) (frame : Frame ℝ) (step : Step ℝ) (ok : molodensky p frame = .ok step) :
    ∃ dx dy dz da df form sw,
      required_number (α := ℝ) p "dx" = .ok dx ∧ required_number (α := ℝ) p "dy" = .ok dy ∧
      required_number (α := ℝ) p "dz" = .ok dz ∧ required_number (α := ℝ) p "da" = .ok da ∧
      required_number (α := ℝ) p "df" = .ok df ∧ switch (α := ℝ) p "abridged" = .ok sw ∧
      (form = .Abridged ↔ sw = some .On) ∧
      step = Molodensky.toStep ⟨frame, dx, dy, dz, da, df, form⟩ := by
  unfold molodensky at ok
  obtain ⟨sw, hs, ok⟩ := bind_eq_ok ok
  have ok' : ∃ form : MolodenskyForm, (form = .Abridged ↔ sw = some .On) ∧ (do
      let dx ← required_number (α := ℝ) p "dx"
      let dy ← required_number (α := ℝ) p "dy"
      let dz ← required_number (α := ℝ) p "dz"
      let da ← required_number (α := ℝ) p "da"
      let df ← required_number (α := ℝ) p "df"
      pure (Molodensky.toStep ⟨frame, dx, dy, dz, da, df, form⟩)) = .ok step := by
    rcases sw with _ | sw
    · exact ⟨.Standard, by simp, ok⟩
    · cases sw
      · exact ⟨.Standard, by simp, ok⟩
      · exact ⟨.Abridged, by simp, ok⟩
  obtain ⟨form, hf, ok⟩ := ok'
  obtain ⟨dx, hx, ok⟩ := bind_eq_ok ok
  obtain ⟨dy, hy, ok⟩ := bind_eq_ok ok
  obtain ⟨dz, hz, ok⟩ := bind_eq_ok ok
  obtain ⟨da, ha, ok⟩ := bind_eq_ok ok
  obtain ⟨df, hd, ok⟩ := bind_eq_ok ok
  cases ok
  exact ⟨dx, dy, dz, da, df, form, sw, hx, hy, hz, ha, hd, hs, hf, rfl⟩

/-- `+transpose`, gone from PROJ, is refused before anything else is read. -/
theorem helmert_transpose_refused (p : Params) (frame : Frame ℝ)
    (h : switch (α := ℝ) p "transpose" = .ok (some .On)) : ∃ e, helmert p frame = .error e := by
  unfold helmert
  rw [h]
  exact ⟨_, rfl⟩

end ProjModel.Gen.engine.datum_ops
