import ProjProofs.Core.Helmert
import ProjModel.Gen.engine.nkg.s03

/-! # `nkg`: the unit of a database value, the Helmert at the epoch of the point, the chain -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.nkg

open LotC ProjModel.Gen.engine

/-- A database value converts by the ratio of the two units. Zero needs no unit; otherwise a missing unit or a
null target is refused, and nothing else. -/
theorem scale_to_ok (value target r : ℝ) (source : Option ℝ) :
    scale_to value source target = .ok r ↔
      (value = 0 ∧ r = 0) ∨ (value ≠ 0 ∧ ∃ s, source = some s ∧ target ≠ 0 ∧ r = value * s / target) := by
  unfold scale_to
  by_cases hv : value = 0
  · simp [hv, zero_lit, pure, Except.pure, eq_comm]
  cases source with
  | none => simp [hv, zero_lit, Rs.okOr, bind, Except.bind]
  | some s =>
    by_cases ht : target = 0 <;>
      simp [hv, ht, zero_lit, Rs.okOr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, eq_comm]

/-- A shift is at its own epoch when it has no rate or when the point has time zero: `dt` is then zero. -/
theorem helmert_at_static (shift : Shift ℝ) (t : ℝ) (h : shift.rated = false ∨ t = 0) :
    helmert_at shift t = helmert_at shift shift.epoch := by
  have a : ∀ u : ℝ, (if (shift.rated = true ∧ Num.isFinite u = true) ∧ ¬Num.eq u (0.0 : ℝ) then u else shift.epoch) = shift.epoch →
      (if (shift.rated = true ∧ Num.isFinite u = true) ∧ ¬Num.eq u (0.0 : ℝ) then u else shift.epoch) =
      (if (shift.rated = true ∧ Num.isFinite shift.epoch = true) ∧ ¬Num.eq shift.epoch (0.0 : ℝ) then shift.epoch else shift.epoch) := by
    intro u hu; rw [hu, ite_self]
  have b : (if (shift.rated = true ∧ Num.isFinite t = true) ∧ ¬Num.eq t (0.0 : ℝ) then t else shift.epoch) = shift.epoch := by
    rcases h with h | h <;> simp [h, zero_lit]
  unfold helmert_at
  simp only [a t b]

/-- A Helmert returned for a step has a non zero scale factor. -/
theorem helmert_at_ok (shift : Shift ℝ) (t : ℝ) (h : Gen.helmert.Helmert ℝ) (ok : helmert_at shift t = .ok h) :
    h.scale ≠ 0 := by
  unfold helmert_at at ok
  simp only [num_isFinite, not_true_eq_false, or_false, except_throw, except_bind_error, except_bind_ok] at ok
  generalize (if (shift.rated = true ∧ True) ∧ ¬Num.eq t (0.0 : ℝ) then t else shift.epoch) = tobs at ok
  split_ifs at ok with hs
  all_goals try (cases ok; done)
  obtain ⟨g, e, hz, -⟩ := Gen.helmert.Helmert.try_new_ok
    ⟨shift.tx + shift.dx * (tobs - shift.epoch), shift.ty + shift.dy * (tobs - shift.epoch),
      shift.tz + shift.dz * (tobs - shift.epoch), shift.rx + shift.drx * (tobs - shift.epoch),
      shift.ry + shift.dry * (tobs - shift.epoch), shift.rz + shift.drz * (tobs - shift.epoch),
      shift.scale + shift.ds * (tobs - shift.epoch), shift.convention⟩
  simp only [num_add, num_sub, num_mul, except_bind_ok, pure, Except.pure] at ok
  rw [e] at ok
  cases ok
  rw [Ne, hz]
  intro c
  change shift.scale + shift.ds * (tobs - shift.epoch) = -1000000 at c
  apply hs
  rw [c]; norm_num

/-- Inverse after forward of one NKG step: the same Helmert at the same time, off only by the second order
term of the first order rotation. -/
theorem apply_shift_round_trip (shift : Shift ℝ) (c d p : Coord ℝ)
    (hd : apply_shift shift c .Forward = .ok d) (hp : apply_shift shift d .Inverse = .ok p) :
    ∃ h, helmert_at shift c.t = .ok h ∧ p.t = c.t ∧
      (p.x - c.x) ^ 2 + (p.y - c.y) ^ 2 + (p.z - c.z) ^ 2 ≤
        (h.rx ^ 2 + h.ry ^ 2 + h.rz ^ 2) ^ 2 * (c.x ^ 2 + c.y ^ 2 + c.z ^ 2) := by
  unfold apply_shift at hd hp
  obtain ⟨h, e, hd⟩ := bind_eq_ok hd
  cases hd
  obtain ⟨h', e', hp⟩ := bind_eq_ok hp
  change helmert_at shift c.t = .ok h' at e'
  rw [e] at e'
  cases e'
  cases hp
  exact ⟨h, e, rfl, h.round_trip_error c.x c.y c.z (helmert_at_ok shift c.t h e)⟩

/-- Reversing the sense of a link twice gives the link back. -/
theorem with_sense_twice (link : Link ℝ) : (link.with_sense .Reverse).with_sense .Reverse = link := by
  cases link with
  | Helmert s => cases s <;> rfl
  | Proj s => cases s <;> rfl

/-- A chain whose links each undo themselves is undone by its inverse, which takes them in reverse order. -/
theorem Chain.round_trip (self : Chain ℝ) (c d : Coord ℝ)
    (h : ∀ link ∈ self.links.toList, ∀ a b, link.forward a = .ok b → link.inverse b = .ok a)
    (ok : self.forward c = .ok d) : self.inverse d = .ok c := by
  have fw : ∀ (l : List (Baked ℝ)) (a : Coord ℝ),
      (forIn l a fun link s => do
        let t ← Baked.forward link s
        pure (ForInStep.yield t)) = l.foldlM (fun s link => Baked.forward link s) a := by
    intro l a
    induction l generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons, List.foldlM_cons]
      cases Baked.forward x a with
      | error e => rfl
      | ok b => exact ih b
  have bw : ∀ (l : List (Baked ℝ)) (a : Coord ℝ),
      (forIn l a fun link s => do
        let t ← Baked.inverse link s
        pure (ForInStep.yield t)) = l.foldlM (fun s link => Baked.inverse link s) a := by
    intro l a
    induction l generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons, List.foldlM_cons]
      cases Baked.inverse x a with
      | error e => rfl
      | ok b => exact ih b
  have undo : ∀ (l : List (Baked ℝ)), (∀ link ∈ l, ∀ a b, link.forward a = .ok b → link.inverse b = .ok a) →
      ∀ a b, l.foldlM (fun s link => Baked.forward link s) a = .ok b →
        l.reverse.foldlM (fun s link => Baked.inverse link s) b = .ok a := by
    intro l
    induction l with
    | nil => intro _ a b e; cases e; rfl
    | cons x xs ih =>
      intro hl a b e
      rw [List.foldlM_cons] at e
      obtain ⟨m, e1, e2⟩ := bind_eq_ok e
      rw [List.reverse_cons, List.foldlM_append,
        ih (fun link hm => hl link (List.mem_cons_of_mem _ hm)) m b e2]
      simp [except_bind_ok, hl x (List.mem_cons_self ..) a m e1]
  unfold Chain.forward at ok
  unfold Chain.inverse
  simp only [← Array.forIn_toList, fw, bw, Array.toList_reverse] at ok ⊢
  obtain ⟨m, e1, e2⟩ := bind_eq_ok ok
  cases e2
  rw [undo _ h c d e1]
  rfl

end ProjModel.Gen.engine.nkg
