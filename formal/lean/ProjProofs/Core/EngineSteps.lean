import ProjProofs.Core.Infinite
import ProjProofs.Core.Frame

/-! # The steps of `engine.rs` written there: the classic frame, `geocent`, `longlat`, the native frame -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine

open LotC

private theorem steps_ok_bind' {β γ : Type} (a : β) (k : β → Except TransformError γ) : ((Except.ok a : Except TransformError β) >>= k) = k a := rfl

private theorem steps_bind_ok {β γ : Type} {x : Except TransformError β} {k : β → Except TransformError γ} {r : γ} (h : (x >>= k) = .ok r) :
    ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The longitude that enters a step comes back when the step leaves the frame, wrapping included. -/
private theorem lon_back (f : Frame ℝ) (lon : ℝ) (hlon : |lon| < Real.pi - 1.0e-12) (ho : f.over = false) (w : ℝ)
    (hw : ∃ k : ℤ, w = lon - f.from_greenwich - f.lam0 + 2 * Real.pi * k) :
    angle.adjlon (w + f.from_greenwich + f.lam0) = lon := by
  obtain ⟨k, hk⟩ := hw
  rw [hk, show lon - f.from_greenwich - f.lam0 + 2 * Real.pi * k + f.from_greenwich + f.lam0 = lon + 2 * Real.pi * k by ring,
    angle.adjlon_add_turns lon _ hlon]

private theorem back_frame (f : Frame ℝ) (c : Coord ℝ) (lam phi : ℝ) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2) (hp : prepare_forward f c.x c.y = .ok (lam, phi)) :
    (if f.over = true then lam + f.from_greenwich + f.lam0 else angle.adjlon (lam + f.from_greenwich + f.lam0)) = c.x ∧ phi = c.y := by
  have back := finish_prepare f c.x c.y lam phi hr hg hx hy hp
  have e : finish_angular f lam phi =
      (if f.over = true then lam + f.from_greenwich + f.lam0 else angle.adjlon (lam + f.from_greenwich + f.lam0), phi) := by
    unfold finish_angular
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  exact back

/-- The frame around a classic kernel: with an inverse of the kernel at the prepared point, the inverse of the step gives the
point back, height included, whatever the false origin, the units, the central and prime meridians. -/
theorem Classic.round_trip (self : Classic ℝ) (c d : Coord ℝ) (ha : self.frame.earth.a * self.frame.earth.ra = 1)
    (hu : self.frame.fr_meter * self.frame.to_meter = 1) (hv : self.frame.vfr_meter * self.frame.vto_meter = 1)
    (hr : self.frame.prepare = .Run) (hg : self.frame.geoc = false) (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2)
    (hk : ∀ lam phi x y, prepare_forward self.frame c.x c.y = .ok (lam, phi) → self.kernel.forward lam phi = .ok (x, y) →
      self.kernel.inverse x y = .ok (lam, phi))
    (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  have hu' : self.frame.to_meter * self.frame.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : self.frame.vto_meter * self.frame.vfr_meter = 1 := by rw [mul_comm]; exact hv
  unfold Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, ite_false] at ok
  obtain ⟨⟨lam, phi⟩, hp, ok⟩ := steps_bind_ok ok
  obtain ⟨⟨x, y⟩, hf, ok⟩ := steps_bind_ok ok
  cases ok
  obtain ⟨b1, b2⟩ := back_frame self.frame c lam phi hr hg hx hy hp
  have cancel : ∀ v off : ℝ, (self.frame.to_meter * (self.frame.fr_meter * (self.frame.earth.a * v + off)) - off) *
      self.frame.earth.ra = v := by
    intro v off
    rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
  unfold Classic.inverse
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, ellipsoid.Ellipsoid.a', ellipsoid.Ellipsoid.ra', cancel,
    hk lam phi x y hp hf, steps_ok_bind', hg, num_add]
  have hz : self.frame.vto_meter * (self.frame.vfr_meter * (c.z + self.frame.z0)) - self.frame.z0 = c.z := by
    rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
  obtain ⟨X, Y, z, t⟩ := c
  simp only at b1 b2 hz ⊢
  cases ho : self.frame.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true, ite_false] at b1 ⊢ <;>
    simp only [b1, b2, hz] <;> rfl

/-- `geocent` there and back: longitude and latitude come back; the height comes back as `vto * z - z0`, so only when
`vto_meter = 1` and `z_0 = 0` (PROJ 9.9.1 does the same). -/
theorem GeocentIdentity.round_trip (self : GeocentIdentity ℝ) (c d : Coord ℝ) (hu : self.frame.fr_meter * self.frame.to_meter = 1)
    (hr : self.frame.prepare = .Run) (hg : self.frame.geoc = false) (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2)
    (ok : self.forward c = .ok d) :
    self.inverse d = .ok { c with z := self.frame.vto_meter * c.z - self.frame.z0 } := by
  have hu' : self.frame.to_meter * self.frame.fr_meter = 1 := by rw [mul_comm]; exact hu
  unfold GeocentIdentity.forward at ok
  obtain ⟨⟨lam, phi⟩, hp, ok⟩ := steps_bind_ok ok
  cases ok
  obtain ⟨b1, b2⟩ := back_frame self.frame c lam phi hr hg hx hy hp
  unfold GeocentIdentity.inverse
  simp only [num_mul, num_sub, ← mul_assoc self.frame.to_meter self.frame.fr_meter, hu', one_mul, hg, Bool.false_eq_true, ite_false, num_add]
  obtain ⟨X, Y, z, t⟩ := c
  simp only at b1 b2 ⊢
  cases ho : self.frame.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true, ite_false] at b1 ⊢ <;>
    simp only [b1, b2] <;> rfl

/-- `longlat` with any `+lon_wrap`: the inverse gives the point back, although the forward may answer a turn away. -/
theorem LongLat.round_trip (self : LongLat ℝ) (c d : Coord ℝ) (hv : self.frame.vfr_meter * self.frame.vto_meter = 1)
    (hr : self.frame.prepare = .Run) (hg : self.frame.geoc = false) (ho : self.frame.over = false)
    (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2) (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  have hx' : |c.x| < Real.pi := by norm_num at hx; linarith
  have hv' : self.frame.vto_meter * self.frame.vfr_meter = 1 := by rw [mul_comm]; exact hv
  unfold LongLat.forward at ok
  rw [prepare_forward_ok self.frame c.x c.y hr hg hx'.le hy] at ok
  simp only [ho, Bool.false_eq_true, ite_false, steps_ok_bind'] at ok
  cases ok
  have hw : ∃ k : ℤ, wrap_longitude self.frame.lon_wrap (angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0)) =
      c.x - self.frame.from_greenwich - self.frame.lam0 + 2 * Real.pi * k := by
    obtain ⟨k, hk⟩ := angle.adjlon_congr (c.x - self.frame.from_greenwich - self.frame.lam0)
    cases hc : self.frame.lon_wrap with
    | none => exact ⟨-k, by simp only [wrap_longitude, id_run, id_pure]; rw [hk]; push_cast; ring⟩
    | some center =>
      obtain ⟨j, hj⟩ := (wrap_longitude_spec center (angle.adjlon (c.x - self.frame.from_greenwich - self.frame.lam0))).1
      exact ⟨-k - j, by rw [hj, hk]; push_cast; ring⟩
  unfold LongLat.inverse
  simp only [hg, ho, Bool.false_eq_true, not_false_eq_true, ite_true, ite_false, num_add, num_mul, num_sub]
  rw [lon_back self.frame c.x hx ho _ hw]
  have hz : self.frame.vto_meter * (self.frame.vfr_meter * (c.z + self.frame.z0)) - self.frame.z0 = c.z := by
    rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
  rw [hz]
  rfl

private theorem rad_deg (x : ℝ) : Rs.toRadians (Rs.toDegrees x) = x := by
  unfold Rs.toRadians Rs.toDegrees
  simp only [num_mul, num_div, num_pi]
  have := Real.pi_ne_zero
  field_simp

/-- The frame of a native kernel (metres in and out, degrees back): when the two closures undo each other, so does the step.
`pm` is put back without wrapping. -/
theorem NativeProjected.round_trip (self : NativeProjected ℝ) (c d : Coord ℝ) (hu : self.frame.fr_meter * self.frame.to_meter = 1)
    (hv : self.frame.vfr_meter * self.frame.vto_meter = 1) (hy : |c.y| ≤ Real.pi / 2)
    (hk : ∀ p, self.forward_xy (c.x - self.frame.from_greenwich) c.y = .ok p →
      self.inverse_xy p = .ok ⟨Rs.toDegrees (c.x - self.frame.from_greenwich), Rs.toDegrees c.y⟩)
    (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  have hu' : self.frame.to_meter * self.frame.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : self.frame.vto_meter * self.frame.vfr_meter = 1 := by rw [mul_comm]; exact hv
  unfold NativeProjected.forward at ok
  rw [ite_eq_right (by simp)] at ok
  rw [num_refuse_infinite_then, latitude_gate_ok c.y hy] at ok
  simp only [steps_ok_bind', num_sub] at ok
  cases hf : self.forward_xy (c.x - self.frame.from_greenwich) c.y with
  | error e => rw [hf] at ok; cases ok
  | ok p =>
    rw [hf] at ok
    cases ok
    unfold NativeProjected.inverse
    simp only [num_refuse_infinite_then, num_mul, ← mul_assoc self.frame.to_meter self.frame.fr_meter, hu', one_mul]
    rw [hk p hf]
    have hz : self.frame.vto_meter * (self.frame.vfr_meter * (c.z + self.frame.z0)) - self.frame.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    simp only [Except.mapError, steps_ok_bind', rad_deg, num_add, num_sub, num_mul, sub_add_cancel, hz]
    rfl

end ProjModel.Gen.engine
