import ProjProofs.Core.DatumParse
import ProjProofs.Core.DatumMolodensky

/-! # `+proj=molodensky` with a null datum shift, from its parameters -/

namespace ProjModel.Gen.engine.datum_ops

open LotC

/-- `+dx=0 +dy=0 +dz=0 +da=0 +df=0`, abridged or not: wherever the forward answers (without `+lon_wrap`), longitude and
latitude are the prepared input, unchanged by the shift, and the height is only shifted by the vertical origin and
unit. -/
theorem molodensky_null_final (p : Params) (frame : Frame ℝ) (step : Step ℝ) (ok : molodensky p frame = .ok step)
    (hx : required_number (α := ℝ) p "dx" = .ok 0) (hy : required_number (α := ℝ) p "dy" = .ok 0)
    (hz : required_number (α := ℝ) p "dz" = .ok 0) (ha : required_number (α := ℝ) p "da" = .ok 0)
    (hf : required_number (α := ℝ) p "df" = .ok 0) (hw : frame.lon_wrap = none)
    (c d : Coord ℝ) (hd : step.forward c = .ok d) :
    Gen.engine.prepare_forward frame c.x c.y = .ok (d.x, d.y) ∧ d.z = frame.vfr_meter * (c.z + frame.z0) ∧
      d.t = c.t := by
  obtain ⟨dx, dy, dz, da, df, form, sw, ex, ey, ez, ea, ef, -, -, rfl⟩ := molodensky_built p frame step ok
  obtain rfl : (0 : ℝ) = dx := Except.ok.inj (hx.symm.trans ex)
  obtain rfl : (0 : ℝ) = dy := Except.ok.inj (hy.symm.trans ey)
  obtain rfl : (0 : ℝ) = dz := Except.ok.inj (hz.symm.trans ez)
  obtain rfl : (0 : ℝ) = da := Except.ok.inj (ha.symm.trans ea)
  obtain rfl : (0 : ℝ) = df := Except.ok.inj (hf.symm.trans ef)
  change Molodensky.forward ⟨frame, 0, 0, 0, 0, 0, form⟩ c = .ok d at hd
  obtain ⟨lam, phi, dlam, dphi, dh, hp, hdel, e1, e2, e3, e4⟩ := Molodensky.forward_adds _ c d hd
  obtain ⟨n1, n2, n3⟩ := Molodensky.deltas_null _ lam phi c.z dlam dphi dh rfl rfl rfl rfl rfl hdel
  subst n1 n2 n3
  have e1' : d.x = lam := by
    rw [e1]
    show Gen.engine.wrap_longitude frame.lon_wrap (lam + 0) = lam
    rw [hw, add_zero]
    rfl
  have e2' : d.y = phi := by rw [e2, add_zero]
  refine ⟨?_, ?_, e4⟩
  · rw [e1', e2']; exact hp
  · rw [e3, add_zero]

/-- The same parameters in the inverse: longitude and latitude only go back through the frame, the height only through
the vertical unit and origin. -/
theorem molodensky_null_inverse_final (p : Params) (frame : Frame ℝ) (step : Step ℝ)
    (ok : molodensky p frame = .ok step)
    (hx : required_number (α := ℝ) p "dx" = .ok 0) (hy : required_number (α := ℝ) p "dy" = .ok 0)
    (hz : required_number (α := ℝ) p "dz" = .ok 0) (ha : required_number (α := ℝ) p "da" = .ok 0)
    (hf : required_number (α := ℝ) p "df" = .ok 0) (c d : Coord ℝ) (hd : step.inverse c = .ok d) :
    (d.x, d.y) = Gen.engine.finish_angular frame c.x c.y ∧ d.z = frame.vto_meter * c.z - frame.z0 ∧ d.t = c.t := by
  obtain ⟨dx, dy, dz, da, df, form, sw, ex, ey, ez, ea, ef, -, -, rfl⟩ := molodensky_built p frame step ok
  obtain rfl : (0 : ℝ) = dx := Except.ok.inj (hx.symm.trans ex)
  obtain rfl : (0 : ℝ) = dy := Except.ok.inj (hy.symm.trans ey)
  obtain rfl : (0 : ℝ) = dz := Except.ok.inj (hz.symm.trans ez)
  obtain rfl : (0 : ℝ) = da := Except.ok.inj (ha.symm.trans ea)
  obtain rfl : (0 : ℝ) = df := Except.ok.inj (hf.symm.trans ef)
  change Molodensky.inverse ⟨frame, 0, 0, 0, 0, 0, form⟩ c = .ok d at hd
  obtain ⟨dlam, dphi, dh, hdel, e1, e2, e3⟩ := Molodensky.inverse_subtracts _ c d hd
  obtain ⟨n1, n2, n3⟩ := Molodensky.deltas_null _ c.x c.y _ dlam dphi dh rfl rfl rfl rfl rfl hdel
  subst n1 n2 n3
  rw [sub_zero, sub_zero] at e1
  rw [sub_zero] at e2
  exact ⟨e1, e2, e3⟩

end ProjModel.Gen.engine.datum_ops
