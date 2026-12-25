import ProjProofs.Core.Frame
import ProjModel.Gen.engine.framed.s02
import ProjModel.Gen.engine.legacy.s02

/-! # `framed.rs` and `legacy.rs`: the origin, the units and the datum around a step -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine

open LotC

/-- `back` gives the point that `go` answered for. -/
def Undoes (go back : Coord ℝ → Except TransformError (Coord ℝ)) : Prop := ∀ c d, go c = .ok d → back d = .ok c

theorem ok_bind' {β γ : Type} (a : β) (k : β → Except TransformError γ) : ((Except.ok a : Except TransformError β) >>= k) = k a := rfl
theorem ok_pure {β : Type} (a : β) : (pure a : Except TransformError β) = Except.ok a := rfl
theorem bind_id {β : Type} (x : Except TransformError β) : (x >>= fun t => Except.ok t) = x := by cases x <;> rfl
theorem bind_ok {β γ : Type} {x : Except TransformError β} {k : β → Except TransformError γ} {r : γ} (h : (x >>= k) = .ok r) :
    ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem framed.Framed.leave_enter (self : framed.Framed ℝ) (c : Coord ℝ) (h1 : self.frame.fr_meter * self.frame.to_meter = 1)
    (h2 : self.frame.vfr_meter * self.frame.vto_meter = 1) (hw : self.frame.lon_wrap = none) :
    self.enter_inverse (self.leave_forward c) = c := by
  have h1' : self.frame.to_meter * self.frame.fr_meter = 1 := by rw [mul_comm]; exact h1
  have h2' : self.frame.vto_meter * self.frame.vfr_meter = 1 := by rw [mul_comm]; exact h2
  obtain ⟨x, y, z, t⟩ := c
  unfold framed.Framed.enter_inverse framed.Framed.leave_forward
  cases self.inner.output_kind <;> simp only [num_add, num_sub, num_mul, wrap_longitude, hw, id_run, id_pure, mul_assoc, h1, mul_one] <;>
    simp only [← mul_assoc, h1', h2', one_mul, add_sub_cancel_right]

/-- A grid or a deformation in its frame (central and prime meridians, false origin, units): the inverse undoes the forward as
soon as the bare step does. -/
theorem framed.Framed.round_trip (self : framed.Framed ℝ) (c d : Coord ℝ) (h1 : self.frame.fr_meter * self.frame.to_meter = 1)
    (h2 : self.frame.vfr_meter * self.frame.vto_meter = 1) (hw : self.frame.lon_wrap = none) (hr : self.frame.prepare = .Run)
    (hg : self.frame.geoc = false) (hu : Undoes self.inner.forward self.inner.inverse)
    (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2) (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  unfold framed.Framed.forward at ok
  obtain ⟨a, ha, ok⟩ := bind_ok ok
  obtain ⟨b, hb, ok⟩ := bind_ok ok
  cases ok
  unfold framed.Framed.inverse
  rw [self.leave_enter b h1 h2 hw, hu a b hb, ok_bind']
  obtain ⟨x, y, z, t⟩ := c
  unfold framed.Framed.enter_forward at ha
  unfold framed.Framed.leave_inverse
  by_cases hk : self.inner.input_kind = IoKind.Angular
  · simp only [hk, num_isNan, ne_eq, not_true_eq_false, Bool.false_eq_true, or_self, if_false] at ha ⊢
    obtain ⟨⟨l, p⟩, hp, ha⟩ := bind_ok ha
    cases ha
    simp only [finish_prepare self.frame x y l p hr hg hx hy hp]
    rfl
  · simp only [hk, ne_eq, not_false_eq_true, true_or, if_true] at ha ⊢
    cases ha
    rfl

/-- Every optional step of `s` is undone by its own inverse. -/
def UndoesO (s : Option (Step ℝ)) : Prop := ∀ x, s = some x → Undoes x.forward x.inverse ∧ Undoes x.inverse x.forward

/-- The datum shift of `+nadgrids`, `+towgs84` and `+datum`: the way back undoes the way in, step by step in reverse order. -/
theorem legacy.Legacy.datum_round_trip (self : legacy.Legacy ℝ) (hh : UndoesO self.horizontal)
    (hd : ∀ x, self.datum = some x → Undoes x.wgs84.forward x.wgs84.inverse ∧ Undoes x.local'.inverse x.local'.forward ∧ UndoesO x.helmert) :
    Undoes self.datum_forward self.datum_inverse := by
  intro c d ok
  unfold legacy.Legacy.datum_forward at ok
  unfold legacy.Legacy.datum_inverse
  cases h : self.horizontal with
  | some g =>
    simp only [h] at ok ⊢
    exact (hh g h).2 c d ok
  | none =>
    simp only [h] at ok ⊢
    cases e : self.datum with
    | none => simp only [e] at ok ⊢; cases ok; rfl
    | some x =>
      obtain ⟨u1, u2, u3⟩ := hd x e
      simp only [e] at ok ⊢
      cases k : x.helmert with
      | none =>
        simp only [k, ok_bind', ok_pure] at ok ⊢
        obtain ⟨a, ha, ok⟩ := bind_ok ok
        rw [u2 a d ((bind_id _).symm.trans ok)]
        simp only [ok_bind']
        exact (bind_id _).trans (u1 c a ha)
      | some m =>
        simp only [k, ok_bind', ok_pure] at ok ⊢
        obtain ⟨a, ha, ok⟩ := bind_ok ok
        obtain ⟨b, hb, ok⟩ := bind_ok ok
        rw [u2 b d ((bind_id _).symm.trans ok)]
        simp only [ok_bind']
        rw [(u3 m k).2 a b hb]
        simp only [ok_bind']
        exact (bind_id _).trans (u1 c a ha)

/-- `+towgs84`, `+nadgrids`, `+geoidgrids` and `+axis` around an operation on angles: the inverse undoes the forward as soon as
each part does. The entry frame has no meridian: the longitude goes in and out as it is. -/
theorem legacy.Legacy.round_trip (self : legacy.Legacy ℝ) (c d : Coord ℝ) (hk : self.in_kind = .Angular) (hr : self.prepare = .Run)
    (he : self.entry.prepare = .Run) (hl : self.entry.lam0 = 0) (hf : self.entry.from_greenwich = 0) (hg : self.entry.geoc = false)
    (hi : Undoes self.inner.forward self.inner.inverse) (hh : UndoesO self.horizontal) (hv : UndoesO self.vertical) (ha : UndoesO self.axis)
    (hd : ∀ x, self.datum = some x → Undoes x.wgs84.forward x.wgs84.inverse ∧ Undoes x.local'.inverse x.local'.forward ∧ UndoesO x.helmert)
    (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2) (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  have hx' : |c.x| < Real.pi := by norm_num at hx; linarith
  have hp : prepare_forward self.entry c.x c.y = .ok (c.x, c.y) := by
    rw [prepare_forward_ok self.entry c.x c.y he hg hx'.le hy, hl, hf, sub_zero, sub_zero]
    have := finish_prepare self.entry c.x c.y _ _ he hg hx hy (prepare_forward_ok self.entry c.x c.y he hg hx'.le hy)
    rw [hl, hf, sub_zero, sub_zero] at this
    cases ho : self.entry.over
    · have e : angle.adjlon c.x = c.x := angle.adjlon_of_lt c.x hx'
      simp only [Bool.false_eq_true, if_false, e]
    · simp only [if_true]
  have nohel : self.cartesian_helmert = none := by
    unfold legacy.Legacy.cartesian_helmert
    simp [hk]
  unfold legacy.Legacy.forward at ok
  obtain ⟨a, h1, ok⟩ := bind_ok ok
  obtain ⟨b, h2, ok⟩ := bind_ok ok
  unfold legacy.Legacy.before_inner at h1
  simp only [nohel, hr, hk, num_isNan, ne_eq, not_true_eq_false, reduceCtorEq, Bool.false_eq_true, or_self, if_false, ok_bind', ok_pure] at h1
  rw [hp] at h1
  simp only [ok_bind'] at h1
  obtain ⟨a', h3, h1⟩ := bind_ok h1
  have back : self.axis_back = self.axis := by
    unfold legacy.Legacy.axis_back; rw [hr]; cases self.axis <;> simp
  have e1 : (match self.axis with
      | some axis => axis.inverse d
      | none => Except.ok d) = .ok b := by
    cases h : self.axis with
    | none => simp only [h] at ok ⊢; cases ok; rfl
    | some x => simp only [h] at ok ⊢; exact (ha x h).1 b d ok
  have e2 : (match self.vertical with
      | some v => v.inverse a
      | none => Except.ok a) = .ok a' := by
    cases h : self.vertical with
    | none => simp only [h] at h1 ⊢; cases h1; rfl
    | some x =>
      simp only [h] at h1 ⊢
      exact (hv x h).1 a' a ((bind_id _).symm.trans h1)
  have e3 := self.datum_round_trip hh hd _ _ h3
  have after : self.after_inner a = .ok c := by
    unfold legacy.Legacy.after_inner
    simp only [hk, hg, ne_eq, not_true_eq_false, if_false, Bool.false_eq_true]
    cases h : self.vertical with
    | none =>
      simp only [h] at e2 ⊢; cases e2
      try simp only [ok_pure, ok_bind']
      rw [e3]; rfl
    | some x =>
      simp only [h] at e2 ⊢
      rw [e2]; try simp only [ok_bind', ok_pure]
      rw [e3]; rfl
  unfold legacy.Legacy.inverse
  rw [back]
  cases h : self.axis with
  | none =>
    simp only [h] at e1 ⊢
    have e1 : d = b := by cases e1; rfl
    rw [e1]
    try simp only [ok_pure, ok_bind']
    rw [hi a b h2]; exact after
  | some x =>
    simp only [h] at e1 ⊢
    rw [e1]; try simp only [ok_bind', ok_pure]
    rw [hi a b h2]; exact after

/-- `+axis` on `unitconvert` is applied on the way in and not taken off on the way back (`skip_inv_prepare`): PROJ does the same. -/
theorem legacy.Legacy.skip_keeps_axis (self : legacy.Legacy ℝ) (c : Coord ℝ) (hr : self.prepare = .Skip) (hk : self.in_kind ≠ .Angular) :
    self.inverse c = self.inner.inverse c := by
  have back : self.axis_back = none := by
    unfold legacy.Legacy.axis_back; rw [hr]; cases self.axis <;> simp
  unfold legacy.Legacy.inverse
  simp only [back, ok_pure, ok_bind']
  cases h : self.inner.inverse c with
  | error e => rfl
  | ok a =>
    simp only [ok_bind']
    unfold legacy.Legacy.after_inner
    simp only [hk, ne_eq, not_false_eq_true, if_true]; rfl

/-- The Helmert step of a Cartesian input is run on the way in, and nothing undoes it on the way back: PROJ does the same. -/
theorem legacy.Legacy.cartesian_keeps_shift (self : legacy.Legacy ℝ) (c d : Coord ℝ) (hk : self.in_kind = .Cartesian) (hax : self.axis = none)
    (hi : Undoes self.inner.forward self.inner.inverse) (ok : self.forward c = .ok d) : self.inverse d = self.before_inner c := by
  unfold legacy.Legacy.forward at ok
  obtain ⟨a, h1, ok⟩ := bind_ok ok
  simp only [hax] at ok
  have h2 : self.inner.forward a = .ok d := by
    obtain ⟨b, h2, ok⟩ := bind_ok ok
    cases ok; exact h2
  have back : self.axis_back = none := by unfold legacy.Legacy.axis_back; rw [hax]; rfl
  unfold legacy.Legacy.inverse
  simp only [back, ok_pure, ok_bind']
  rw [hi a d h2, h1]
  simp only [ok_bind']
  unfold legacy.Legacy.after_inner
  simp only [hk, ne_eq, reduceCtorEq, not_false_eq_true, if_true]; rfl

end ProjModel.Gen.engine
