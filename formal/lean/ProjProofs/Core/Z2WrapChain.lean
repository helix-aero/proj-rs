import ProjProofs.Core.Infinite
import ProjProofs.Core.Z2WrapForth
import ProjProofs.Core.ChainRound
import ProjModel.Gen.engine.s03

/-! # Pipelines whose steps move longitudes by whole turns

A step is undone "up to whole turns" when its inverse gives back a point it took, whole turns away, from any point whole turns away from the
one it gave. A pipeline of such steps is undone up to whole turns. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine Gen.engine.plan Gen.projections.conversions Gen.projections.axisswap

/-- Which points stand for one another at a joint of a pipeline. -/
abbrev Z2WrapJoint := Coord ℝ → Coord ℝ → Prop

/-- `d` is `c` with its longitude moved by whole turns of `T` (`2π`, `360`), and `P` holds of it. -/
def Z2WrapTurns (T : ℝ) (P : ℝ → Prop) : Z2WrapJoint := fun c d => (∃ k : ℤ, d = { c with x := c.x + T * k }) ∧ P d.x

/-- At `c`, `bwd` undoes `fwd`: from any point that stands for `fwd c` it gives a point that stands for `c`. -/
def Z2WrapUndoes (fwd bwd : Coord ℝ → Except TransformError (Coord ℝ)) (R R' : Z2WrapJoint) (c : Coord ℝ) : Prop :=
  ∀ d, fwd c = .ok d → ∀ d', R' d d' → ∃ c', bwd d' = .ok c' ∧ R c c'

/-- Along the path of `c` through the steps, each one is undone, from one joint to the next; `R` is the joint before the first step and `E`
the one after the last. -/
def Z2WrapPath (E : Z2WrapJoint) : Z2WrapJoint → List (PipeStep ℝ) → Coord ℝ → Prop
  | R, [], c => ∀ c', E c c' → R c c'
  | R, s :: t, c => ∃ R', Z2WrapUndoes (fun p => stepPoint false p s) (fun p => stepPoint true p s) R R' c ∧
      ∀ d, stepPoint false c s = .ok d → Z2WrapPath E R' t d

/-- A round trip up to whole turns, by an inverse that does not see whole turns, is what the joints ask. -/
theorem z2_wrap_undoes_of (fwd bwd : Coord ℝ → Except TransformError (Coord ℝ)) (T T' : ℝ) (c : Coord ℝ)
    (back : ∀ d, fwd c = .ok d → ∃ k : ℤ, bwd d = .ok { c with x := c.x + T * k })
    (blind : ∀ d, ∀ k : ℤ, ∀ b, bwd d = .ok b → ∃ j : ℤ, bwd { d with x := d.x + T' * k } = .ok { b with x := b.x + T * j }) :
    Z2WrapUndoes fwd bwd (Z2WrapTurns T fun _ => True) (Z2WrapTurns T' fun _ => True) c := by
  rintro d hd d' ⟨⟨k, rfl⟩, -⟩
  obtain ⟨i, hi⟩ := back d hd
  obtain ⟨j, hj⟩ := blind d k _ hi
  exact ⟨_, hj, ⟨i + j, by push_cast; congr 1; ring⟩, trivial⟩

/-- The joints may ask less before a step and give more after it. -/
theorem z2_wrap_undoes_mono {fwd bwd : Coord ℝ → Except TransformError (Coord ℝ)} {R S R' S' : Z2WrapJoint} {c : Coord ℝ}
    (h : Z2WrapUndoes fwd bwd R R' c) (h1 : ∀ c', R c c' → S c c') (h2 : ∀ d d', S' d d' → R' d d') :
    Z2WrapUndoes fwd bwd S S' c := by
  intro d hd d' hd'
  obtain ⟨c', e, r⟩ := h d hd d' (h2 d d' hd')
  exact ⟨c', e, h1 c' r⟩

/-- Steps undone one by one are undone together. -/
theorem z2_wrap_path_back (E R : Z2WrapJoint) (l : List (PipeStep ℝ)) (c e e' : Coord ℝ) (h : Z2WrapPath E R l c)
    (ok : l.foldlM (stepPoint false) c = .ok e) (he : E e e') : ∃ c', l.reverse.foldlM (stepPoint true) e' = .ok c' ∧ R c c' := by
  induction l generalizing c R with
  | nil => cases ok; exact ⟨e', rfl, h e' he⟩
  | cons s t ih =>
    obtain ⟨R', hs, ht⟩ := h
    rw [List.foldlM_cons] at ok
    cases hd : stepPoint false c s with
    | error err => rw [hd] at ok; cases ok
    | ok d =>
      rw [hd] at ok
      obtain ⟨d', f, r⟩ := ih R' d (ht d hd) ok
      obtain ⟨c', g, r'⟩ := hs d hd d' r
      refine ⟨c', ?_, r'⟩
      rw [List.reverse_cons, List.foldlM_append, f]
      show [s].foldlM (stepPoint true) d' = .ok c'
      simp only [List.foldlM_cons, List.foldlM_nil]
      show (stepPoint true d' s >>= fun x => pure x) = _
      rw [show stepPoint true d' s = .ok c' from g]; rfl

/-- A pipeline without stack whose steps are undone up to whole turns is undone up to whole turns: the inverse, run from any point `e'`
that stands for what the forward gave, gives a point that stands for `c`. -/
theorem z2_wrap_pipeline (p : Pipeline ℝ) (hf : p.forward_plan = plan p.steps false) (hi : p.inverse_plan = plan p.steps true)
    (hu : p.uses_stack = false) (haff : ∀ s ∈ p.steps, Faithful s.inner) (ho : ∀ s ∈ p.steps, s.omit_fwd = s.omit_inv) (E R : Z2WrapJoint)
    (c e e' : Coord ℝ) (h : Z2WrapPath E R (ordered p.steps false).toList c) (ok : p.forward c = .ok e) (he : E e e') :
    ∃ c', p.inverse e' = .ok c' ∧ R c c' := by
  have fw : p.forward c = run p.forward_plan c := by
    unfold Pipeline.forward
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  have bw : p.inverse e' = run p.inverse_plan e' := by
    unfold Pipeline.inverse
    simp only [hu, Bool.false_eq_true, not_false_eq_true, if_true]
  rw [fw, hf, plan_correct p.steps false haff] at ok
  rw [bw, hi, plan_correct p.steps true haff, ordered_reverse _ ho]
  exact z2_wrap_path_back E R _ c e e' h ok he

/-! ## The steps -/

/-- Radians, and no longitude beyond the 10 rad that a step accepts. -/
abbrev Z2WrapRad : Z2WrapJoint := Z2WrapTurns (2 * π) fun x => |x| ≤ 10

/-- Radians, whatever the longitude. -/
abbrev Z2WrapRadAny : Z2WrapJoint := Z2WrapTurns (2 * π) fun _ => True

/-- Radians, in the turn where an inverse without `+over` writes. -/
abbrev Z2WrapRadTurn : Z2WrapJoint := Z2WrapTurns (2 * π) fun x => |x| < π + 1.0e-12

theorem z2_wrap_turn_accepted (c d : Coord ℝ) (h : Z2WrapRadTurn c d) : Z2WrapRad c d := by
  refine ⟨h.1, ?_⟩
  have := h.2
  have := pi_lt_four
  norm_num at *; linarith

/-- The frame of a step in a pipeline of turns: `+lon_0`, `+pm`, units and a wrap of at most 6.85 rad (392 degrees) as they come; no
`+over`, no `+geoc`. -/
structure Z2WrapPlain (f : Frame ℝ) : Prop where
  run : f.prepare = .Run
  no_over : f.over = false
  geoc : f.geoc = false
  vertical : f.vfr_meter * f.vto_meter = 1
  wrap : ∀ w, f.lon_wrap = some w → |w| ≤ 6.85

private theorem Z2WrapPlain.vertical' {f : Frame ℝ} (h : Z2WrapPlain f) : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact h.vertical

/-- In and out of a plain frame. -/
private theorem plain_back {f : Frame ℝ} (h : Z2WrapPlain f) (c : Coord ℝ) (lam phi : ℝ) (m : ℤ) (hy : |c.y| ≤ π / 2)
    (ok : prepare_forward f c.x c.y = .ok (lam, phi)) :
    phi = c.y ∧ Z2WrapRadTurn c ⟨(finish_angular f (lam + 2 * π * m) phi).1, (finish_angular f (lam + 2 * π * m) phi).2, c.z, c.t⟩ := by
  have b := z2_wrap_frame_back f c 0 lam phi m h.run ok (fun ho => by rw [h.no_over] at ho; cases ho)
  obtain ⟨-, -, -, t, ht, hphi⟩ := z2_wrap_enter f c.x c.y lam phi h.run ok
  rw [latitude_gate_ok c.y hy] at ht
  cases ht
  have e : phi = c.y := by rw [hphi]; simp [z2_wrap_lat_in, h.geoc]
  refine ⟨e, ?_⟩
  obtain ⟨k, hk⟩ := b.turns
  have r := b.range h.no_over
  have hl : (finish_angular f (lam + 2 * π * m) phi).2 = c.y := by
    obtain ⟨t, ht, hy'⟩ := b.lat
    rw [latitude_gate_ok c.y hy] at ht
    cases ht
    simpa [z2_wrap_lat_in, z2_wrap_lat_out, h.geoc] using hy'
  simp only at hk r
  exact ⟨⟨k, by rw [hk, hl]⟩, r⟩

/-- Out of a plain frame, whole turns away, and in again. -/
private theorem plain_forth {f : Frame ℝ} (h : Z2WrapPlain f) (l phi x' : ℝ) (k : ℤ) (hy : |phi| ≤ π / 2)
    (hx' : x' = (finish_angular f l phi).1 + 2 * π * k) (b : |x'| ≤ 10) :
    (finish_angular f l phi).2 = phi ∧ ∃ j : ℤ, prepare_forward f x' phi = .ok (l + 2 * π * j, phi) ∧ |l + 2 * π * j| < π + 1.0e-12 := by
  obtain ⟨i, hi, -, -⟩ := z2_wrap_leave f (l + f.from_greenwich + f.lam0) phi 0
  rw [show l + f.from_greenwich + f.lam0 - f.from_greenwich - f.lam0 + 2 * π * ((0 : ℤ) : ℝ) = l by push_cast; ring] at hi
  refine ⟨by rw [hi]; simp [z2_wrap_lat_out, h.geoc], ?_⟩
  obtain ⟨lam, hl⟩ := z2_wrap_prepare f x' phi h.run b hy
  rw [show z2_wrap_lat_in f phi = phi by simp [z2_wrap_lat_in, h.geoc]] at hl
  obtain ⟨-, ⟨n, hn, -⟩, r, -⟩ := z2_wrap_enter f _ _ lam phi h.run hl
  have e : lam = l + 2 * π * ((i + k + n : ℤ) : ℝ) := by rw [hn, hx', hi]; push_cast; ring
  exact ⟨i + k + n, by rw [hl, e], by rw [← e]; exact r h.no_over⟩

/-- What a plain frame writes is a longitude that the next step accepts. -/
private theorem plain_wrap {f : Frame ℝ} (h : Z2WrapPlain f) (l : ℝ) (b : |l| ≤ 10) : |wrap_longitude f.lon_wrap l| ≤ 10 := by
  cases hw : f.lon_wrap with
  | none => simpa [wrap_longitude] using b
  | some w =>
    have s := (wrap_longitude_spec w l).2
    have t := abs_add_le (wrap_longitude (some w) l - w) w
    rw [sub_add_cancel] at t
    have g := pi_lt_d4
    have hw' := h.wrap w hw
    norm_num at hw' s t g ⊢; linarith

private theorem entered' {f : Frame ℝ} {c q : Coord ℝ} {k : ℝ × ℝ → Except TransformError (Coord ℝ)}
    (ok : (prepare_forward f c.x c.y >>= k) = .ok q) : ∃ lam phi, prepare_forward f c.x c.y = .ok (lam, phi) ∧ k (lam, phi) = .ok q := by
  cases hp : prepare_forward f c.x c.y with
  | error e => rw [hp] at ok; cases ok
  | ok p => rw [hp] at ok; exact ⟨p.1, p.2, rfl, ok⟩

/-- `longlat`. -/
theorem z2_wrap_undoes_longlat (self : LongLat ℝ) (h : Z2WrapPlain self.frame) (c : Coord ℝ) (hy : |c.y| ≤ π / 2) :
    Z2WrapUndoes self.forward self.inverse Z2WrapRadTurn Z2WrapRadAny c := by
  rintro d hd d' ⟨⟨k, rfl⟩, -⟩
  unfold LongLat.forward at hd
  obtain ⟨lam, phi, hp, hd⟩ := entered' hd
  cases hd
  obtain ⟨m, hm⟩ := z1_wrap_turns self.frame.lon_wrap lam
  obtain ⟨-, b⟩ := plain_back h c lam phi (m + k) hy hp
  refine ⟨_, z2_wrap_longlat_inverse self _, ?_⟩
  simp only [hm, num_mul, num_add, num_sub, ← mul_assoc, h.vertical', one_mul, add_sub_cancel_right]
  rw [show lam + 2 * π * m + 2 * π * k = lam + 2 * π * ((m + k : ℤ) : ℝ) by push_cast; ring]
  exact b

/-- `+inv longlat`. -/
theorem z2_wrap_undoes_longlat_inv (self : LongLat ℝ) (h : Z2WrapPlain self.frame) (c : Coord ℝ) (hy : |c.y| ≤ π / 2) :
    Z2WrapUndoes self.inverse self.forward Z2WrapRad Z2WrapRad c := by
  rintro d hd d' ⟨⟨k, rfl⟩, hb⟩
  rw [z2_wrap_longlat_inverse] at hd
  cases hd
  simp only at hb
  obtain ⟨e, j, hj, r⟩ := plain_forth h c.x c.y _ k hy rfl hb
  obtain ⟨m, hm⟩ := z1_wrap_turns self.frame.lon_wrap (c.x + 2 * π * j)
  have b := plain_wrap h (c.x + 2 * π * j) (by have := pi_lt_four; norm_num at r ⊢; linarith)
  refine ⟨{ c with x := wrap_longitude self.frame.lon_wrap (c.x + 2 * π * j) }, ?_, ⟨j + m, by rw [hm]; push_cast; congr 1; ring⟩, b⟩
  unfold LongLat.forward
  simp only [e, hj, num_mul, num_add, num_sub, sub_add_cancel, ← mul_assoc, h.vertical, one_mul, bind, Except.bind, pure, Except.pure]

/-- What `geogoffset_from` builds. -/
structure Z2WrapShift (a : Gen.projections.affine.Affine ℝ) : Prop where
  plain : Z2WrapPlain a.frame
  angular : a.angular = true
  forward : a.forward = .identity
  reverse : a.reverse = some .identity
  time : a.off.t = 0

private theorem shift_forward {a : Gen.projections.affine.Affine ℝ} (h : Z2WrapShift a) (c : Coord ℝ) (lam phi : ℝ)
    (hp : prepare_forward a.frame c.x c.y = .ok (lam, phi)) : a.forward' c = .ok ⟨wrap_longitude a.frame.lon_wrap (a.off.x + lam), a.off.y + phi,
      a.frame.vfr_meter * (a.off.z + c.z + a.frame.z0), c.t⟩ := by
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular Gen.projections.affine.Affine.forward_raw
  simp only [h.angular, if_true, hp, h.forward, Gen.projections.affine.apply_forward, Gen.projections.affine.Coeffs.identity, num_add, num_sub,
    num_mul, zl, ol, h.time, zero_mul, add_zero, zero_add, one_mul, bind, Except.bind, pure, Except.pure]

private theorem shift_inverse {a : Gen.projections.affine.Affine ℝ} (h : Z2WrapShift a) (q : Coord ℝ) :
    a.inverse q = .ok ⟨(finish_angular a.frame (q.x - a.off.x) (q.y - a.off.y)).1, (finish_angular a.frame (q.x - a.off.x) (q.y - a.off.y)).2,
      a.frame.vto_meter * q.z - a.frame.z0 - a.off.z, q.t⟩ := by
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  have fin : ∀ l p, Gen.projections.affine.finish_angular a.frame l p = finish_angular a.frame l p := fun _ _ => rfl
  unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw
  simp only [h.angular, if_true, h.reverse, Gen.projections.affine.apply_reverse, Gen.projections.affine.Coeffs.identity, num_add, num_sub,
    num_mul, zl, ol, h.time, zero_mul, add_zero, zero_add, one_mul, sub_zero, bind, Except.bind, pure, Except.pure, fin]

/-- `geogoffset`. -/
theorem z2_wrap_undoes_geogoffset (a : Gen.projections.affine.Affine ℝ) (h : Z2WrapShift a) (c : Coord ℝ) (hy : |c.y| ≤ π / 2) :
    Z2WrapUndoes a.forward' a.inverse Z2WrapRadTurn Z2WrapRadAny c := by
  rintro d hd d' ⟨⟨k, rfl⟩, -⟩
  have hd0 := hd
  unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular at hd0
  simp only [h.angular, if_true] at hd0
  obtain ⟨lam, phi, hp, -⟩ := entered' hd0
  rw [shift_forward h c lam phi hp] at hd
  cases hd
  obtain ⟨m, hm⟩ := z1_wrap_turns a.frame.lon_wrap (a.off.x + lam)
  obtain ⟨-, b⟩ := plain_back h.plain c lam phi (m + k) hy hp
  refine ⟨_, shift_inverse h _, ?_⟩
  simp only [hm]
  rw [show a.off.x + lam + 2 * π * m + 2 * π * k - a.off.x = lam + 2 * π * ((m + k : ℤ) : ℝ) by push_cast; ring, add_sub_cancel_left,
    show a.frame.vto_meter * (a.frame.vfr_meter * (a.off.z + c.z + a.frame.z0)) - a.frame.z0 - a.off.z = c.z by
      rw [← mul_assoc, h.plain.vertical']; ring]
  exact b

/-- `+inv geogoffset`, for an offset in longitude of at most 6.85 rad and a latitude that stays between the poles. -/
theorem z2_wrap_undoes_geogoffset_inv (a : Gen.projections.affine.Affine ℝ) (h : Z2WrapShift a) (hx : |a.off.x| ≤ 6.85) (c : Coord ℝ)
    (hy : |c.y - a.off.y| ≤ π / 2) : Z2WrapUndoes a.inverse a.forward' Z2WrapRad Z2WrapRad c := by
  rintro d hd d' ⟨⟨k, rfl⟩, hb⟩
  rw [shift_inverse h] at hd
  cases hd
  simp only at hb
  obtain ⟨e, j, hj, r⟩ := plain_forth h.plain (c.x - a.off.x) (c.y - a.off.y) _ k hy rfl hb
  obtain ⟨m, hm⟩ := z1_wrap_turns a.frame.lon_wrap (a.off.x + (c.x - a.off.x + 2 * π * j))
  have b := plain_wrap h.plain (a.off.x + (c.x - a.off.x + 2 * π * j)) (by
    refine (abs_add_le _ _).trans ?_
    have := pi_lt_d4
    norm_num at r hx this ⊢; linarith)
  refine ⟨_, shift_forward h _ _ _ (by simp only [e]; exact hj), ⟨j + m, ?_⟩, b⟩
  rw [hm, show a.frame.vfr_meter * (a.off.z + (a.frame.vto_meter * c.z - a.frame.z0 - a.off.z) + a.frame.z0) = c.z by
    rw [show a.off.z + (a.frame.vto_meter * c.z - a.frame.z0 - a.off.z) + a.frame.z0 = a.frame.vto_meter * c.z by ring, ← mul_assoc,
      h.plain.vertical, one_mul]]
  simp only [add_sub_cancel]
  push_cast; congr 1; ring

/-- `geoc`. -/
theorem z2_wrap_undoes_geoc (self : Gen.projections.spheroid.Geoc ℝ) (h : Z2WrapPlain self.frame) (e0 : 0 < self.frame.earth.one_es)
    (e1 : self.frame.earth.one_es ≤ 1) (c : Coord ℝ) (hy : |c.y| ≤ π / 2) :
    Z2WrapUndoes self.forward self.inverse Z2WrapRadTurn Z2WrapRadAny c := by
  rintro d hd d' ⟨⟨k, rfl⟩, -⟩
  unfold Gen.projections.spheroid.Geoc.forward at hd
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false] at hd
  obtain ⟨lam, phi, hp, hd⟩ := entered' hd
  cases hd
  obtain ⟨m, hm⟩ := z1_wrap_turns self.frame.lon_wrap lam
  obtain ⟨-, b⟩ := plain_back h c lam phi (m + k) hy hp
  refine ⟨_, ?_, b⟩
  unfold Gen.projections.spheroid.Geoc.inverse finish_angular
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, z2_wrap_geographic_there phi _ e0 e1, hm, num_mul, num_add, num_sub,
    ← mul_assoc, h.vertical', one_mul, add_sub_cancel_right, h.no_over, h.geoc, not_false_eq_true, if_true, id_run, id_pure, pure, Except.pure]
  rw [show lam + 2 * π * m + 2 * π * k = lam + 2 * π * ((m + k : ℤ) : ℝ) by push_cast; ring]

/-- `unitconvert` to radians from any unit, any `+lon_wrap`: in the turns of the unit, and in the turn that the next step gives back. -/
theorem z2_wrap_undoes_to_radians (u : UnitConvert ℝ) (hxy : u.xy_factor ≠ 0) (hz : u.z_factor ≠ 0) (ti : u.t_in = none) (tu : u.t_out = none)
    (hr : u.right = .Radians) (v : u.vfr_meter = 1) (z0 : u.z0 = 0) (hl : u.left ≠ .Radians) (P : ℝ → Prop)
    (c : Coord ℝ) : Z2WrapUndoes u.forward u.inverse (Z2WrapTurns (2 * π / u.xy_factor) fun x => P (x * u.xy_factor)) (Z2WrapTurns (2 * π) P)
      c := by
  have free : Z2WrapUndoes u.forward u.inverse (Z2WrapTurns (2 * π / u.xy_factor) fun _ => True) Z2WrapRadAny c := by
    refine z2_wrap_undoes_of _ _ _ _ c (fun d hd => ?_) (fun d k b hb => ⟨k, ?_⟩)
    · obtain ⟨k, h, -⟩ := z1_unitconvert_round_trip u c d hxy hz ti tu (fun _ => ⟨v, z0⟩) hl hd
      exact ⟨k, h⟩
    · have inv (q : Coord ℝ) : u.inverse q = .ok ⟨q.x * (1 / u.xy_factor), q.y * (1 / u.xy_factor), q.z * (1 / u.z_factor), q.t⟩ := by
        unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time
        simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, hl, num_mul, num_div, num_ofScientific, one_lit, id_run, id_pure, pure,
          Except.pure, if_false]
      rw [inv] at hb ⊢
      cases hb
      simp only [Except.ok.injEq, Coord.mk.injEq, and_true]
      field_simp
  intro d hd d' hd'
  obtain ⟨c', e, t, -⟩ := free d hd d' ⟨hd'.1, trivial⟩
  refine ⟨c', e, t, ?_⟩
  have x : c'.x = d'.x * (1 / u.xy_factor) := by
    unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time at e
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, hl, num_mul, num_div, num_ofScientific, one_lit, id_run, id_pure, pure,
      Except.pure, if_false] at e
    cases e; rfl
  show P (c'.x * u.xy_factor)
  rw [x, show d'.x * (1 / u.xy_factor) * u.xy_factor = d'.x by field_simp]
  exact hd'.2

/-- `unitconvert` from radians to any other unit, with nothing of `+lon_0`, `+pm`, `+geoc` and `+over`. -/
theorem z2_wrap_undoes_from_radians (u : UnitConvert ℝ) (hxy : u.xy_factor ≠ 0) (hz : u.z_factor ≠ 0) (ti : u.t_in = none) (tu : u.t_out = none)
    (hr : u.right ≠ .Radians) (hl : u.left = .Radians) (g0 : u.from_greenwich + u.lam0 = 0) (ho : u.over = false) (hg : u.geoc = false)
    (c : Coord ℝ) : Z2WrapUndoes u.forward u.inverse Z2WrapRadTurn (Z2WrapTurns (2 * π * u.xy_factor) fun _ => True) c := by
  rintro d hd d' ⟨⟨k, rfl⟩, -⟩
  have hf : u.forward c = .ok ⟨c.x * u.xy_factor, c.y * u.xy_factor, c.z * u.z_factor, c.t⟩ := by
    unfold UnitConvert.forward UnitConvert.convert convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, hr, if_false]
  rw [hf] at hd
  cases hd
  obtain ⟨i, hi⟩ := angle.adjlon_congr (c.x + 2 * π * k)
  have r := angle.adjlon_range (c.x + 2 * π * k)
  refine ⟨⟨angle.adjlon (c.x + 2 * π * k), c.y, c.z, c.t⟩, ?_, ⟨k - i, ?_⟩, r⟩
  · unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, num_div, id_run, id_pure, num_ofScientific, one_lit, hl,
      if_true, g0, add_zero, ho, hg, Bool.false_eq_true, not_false_eq_true, pure, Except.pure]
    rw [show (c.x * u.xy_factor + 2 * π * u.xy_factor * k) * (1 / u.xy_factor) = c.x + 2 * π * k by field_simp,
      show c.y * u.xy_factor * (1 / u.xy_factor) = c.y by field_simp, show c.z * u.z_factor * (1 / u.z_factor) = c.z by field_simp]
  · rw [hi]; push_cast; congr 1; ring

/-- `axisswap`, whatever the axis that holds the longitude: two points stand for one another before it when they do after it. -/
theorem z2_wrap_undoes_axisswap (a : AxisSwap ℝ) (ha : a.Valid) (R : Z2WrapJoint) (c : Coord ℝ) :
    Z2WrapUndoes a.toStep.forward a.toStep.inverse (fun p q => R (a.permute p false) (a.permute q false)) R c := by
  intro d hd d' hd'
  have hd : Except.ok (a.permute c false) = Except.ok d := hd
  cases hd
  refine ⟨a.permute d' true, rfl, ?_⟩
  show R (a.permute c false) (a.permute (a.permute d' true) false)
  rw [(AxisSwap.round_trip a ha d').2]
  exact hd'

/-- A projection, where its kernel undoes itself: nothing but the turns of the longitude is lost. -/
theorem z2_wrap_undoes_projection (f : Frame ℝ) (K : Kernel ℝ) (h : Z2WrapPlain f) (ha : f.earth.a' * f.earth.ra' = 1)
    (hu : f.fr_meter * f.to_meter = 1) (c : Coord ℝ) (hy : |c.y| ≤ π / 2)
    (hk : ∀ lam phi X Y, prepare_forward f c.x c.y = .ok (lam, phi) → K.forward lam phi = .ok (X, Y) → K.inverse X Y = .ok (lam, phi)) :
    Z2WrapUndoes (Classic.new f K).forward (Classic.new f K).inverse Z2WrapRadTurn Eq c := by
  rintro d hd d' rfl
  unfold Classic.forward Classic.new at hd
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false] at hd
  obtain ⟨lam, phi, hp, hd⟩ := entered' hd
  cases hf : K.forward lam phi with
  | error e => simp only [hf, bind, Except.bind] at hd; cases hd
  | ok P =>
    obtain ⟨X, Y⟩ := P
    simp only [hf, bind, Except.bind, pure, Except.pure] at hd
    cases hd
    obtain ⟨-, b⟩ := plain_back h c lam phi 0 hy hp
    have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
    have cancel : ∀ v off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a' * v + off)) - off) * f.earth.ra' = v := by
      intro v off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_comm, ← mul_assoc, mul_comm f.earth.ra', ha, one_mul]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, h.vertical', one_mul, add_sub_cancel_right]
    refine ⟨_, ?_, b⟩
    unfold Classic.inverse Classic.new finish_angular
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, num_mul, num_sub, num_add, cancel, hk lam phi X Y hp hf, h.no_over, h.geoc,
      hz, bind, Except.bind, pure, Except.pure, not_false_eq_true, if_true, id_run, id_pure,
      Int.cast_zero, mul_zero, add_zero]

/-- `+inv` of a projection, where its kernel finds the plane point back from a longitude off the edge of its turn: that point comes back itself,
whatever the turn of the longitude. -/
theorem z2_wrap_undoes_projection_inv (f : Frame ℝ) (K : Kernel ℝ) (h : Z2WrapPlain f) (ha : f.earth.a' * f.earth.ra' = 1)
    (hu : f.fr_meter * f.to_meter = 1) (c : Coord ℝ)
    (hk : ∀ lam phi, K.inverse ((f.to_meter * c.x - f.x0) * f.earth.ra') ((f.to_meter * c.y - f.y0) * f.earth.ra') = .ok (lam, phi) →
      |lam| < π - 1.0e-12 ∧ |phi| ≤ π / 2 ∧
        K.forward lam phi = .ok ((f.to_meter * c.x - f.x0) * f.earth.ra', (f.to_meter * c.y - f.y0) * f.earth.ra')) :
    Z2WrapUndoes (Classic.new f K).inverse (Classic.new f K).forward Eq Z2WrapRad c := by
  rintro d hd d' ⟨⟨k, rfl⟩, hb⟩
  unfold Classic.inverse Classic.new at hd
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false, num_mul, num_sub] at hd
  cases hi : K.inverse ((f.to_meter * c.x - f.x0) * f.earth.ra') ((f.to_meter * c.y - f.y0) * f.earth.ra') with
  | error e => simp only [hi, bind, Except.bind] at hd; cases hd
  | ok P =>
    obtain ⟨lam, phi⟩ := P
    obtain ⟨b1, b2, hf⟩ := hk lam phi hi
    simp only [hi, bind, Except.bind, pure, Except.pure, h.no_over, h.geoc, Bool.false_eq_true, not_false_eq_true, if_true, if_false] at hd
    cases hd
    have fin : finish_angular f lam phi = (angle.adjlon (lam + f.from_greenwich + f.lam0), phi) := by
      unfold finish_angular
      simp only [h.no_over, h.geoc, Bool.false_eq_true, not_false_eq_true, if_true, if_false, num_add, id_run, id_pure]
    obtain ⟨-, j, hj, r⟩ := plain_forth h lam phi _ k b2 rfl (by rw [fin]; exact hb)
    have j0 := z2_wrap_zero_turns 0 lam j (by simpa using b1) (by simpa using r)
    rw [fin, j0] at hj
    simp only [Int.cast_zero, mul_zero, add_zero] at hj
    refine ⟨c, ?_, rfl⟩
    have undo : ∀ v off : ℝ, f.fr_meter * (f.earth.a' * ((f.to_meter * v - off) * f.earth.ra') + off) = v := by
      intro v off
      rw [show f.earth.a' * ((f.to_meter * v - off) * f.earth.ra') = (f.earth.a' * f.earth.ra') * (f.to_meter * v - off) by ring, ha, one_mul,
        sub_add_cancel, ← mul_assoc, hu, one_mul]
    have hz : f.vfr_meter * (f.vto_meter * c.z - f.z0 + f.z0) = c.z := by rw [sub_add_cancel, ← mul_assoc, h.vertical, one_mul]
    unfold Classic.forward Classic.new
    simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false, num_mul, num_sub, num_add] at hj ⊢
    simp only [hj, hf, undo, hz, bind, Except.bind, pure, Except.pure]

/-- `cart`, where the conversion to geocentric coordinates is undone. -/
theorem z2_wrap_undoes_cart (s : CartStep ℝ) (h : Z2WrapPlain s.frame) (hu : s.frame.fr_meter * s.frame.to_meter = 1) (c : Coord ℝ)
    (hy : |c.y| ≤ π / 2)
    (hk : ∀ lam phi, prepare_forward s.frame c.x c.y = .ok (lam, phi) →
      cartesian_to_geodetic s.frame.earth (geodetic_to_cartesian s.frame.earth lam phi c.z).1
        (geodetic_to_cartesian s.frame.earth lam phi c.z).2.1 (geodetic_to_cartesian s.frame.earth lam phi c.z).2.2 = (lam, phi, c.z)) :
    Z2WrapUndoes s.forward s.inverse Z2WrapRadTurn Eq c := by
  rintro d hd d' rfl
  unfold CartStep.forward at hd
  obtain ⟨lam, phi, hp, hd⟩ := entered' hd
  obtain ⟨X, Y, Z, hG⟩ : ∃ X Y Z, geodetic_to_cartesian s.frame.earth lam phi c.z = (X, Y, Z) := ⟨_, _, _, rfl⟩
  have hk' := hk lam phi hp
  rw [hG] at hk'
  simp only [hG, pure, Except.pure] at hd
  cases hd
  obtain ⟨-, b⟩ := plain_back h c lam phi 0 hy hp
  have cu (v : ℝ) : s.frame.to_meter * (s.frame.fr_meter * v) = v := by rw [← mul_assoc, mul_comm s.frame.to_meter, hu, one_mul]
  refine ⟨_, ?_, b⟩
  unfold CartStep.inverse finish_angular
  simp only [num_mul, num_sub, num_add, cu, hk', h.no_over, h.geoc, Bool.false_eq_true, pure, Except.pure,
    not_false_eq_true, if_true, if_false, id_run, id_pure, Int.cast_zero, mul_zero, add_zero]

/-- `+inv cart`, where the way back finds the geocentric point again: that point comes back itself, whatever the turn of the longitude. -/
theorem z2_wrap_undoes_cart_inv (s : CartStep ℝ) (h : Z2WrapPlain s.frame) (hu : s.frame.fr_meter * s.frame.to_meter = 1) (c : Coord ℝ)
    (hk : ∀ lam phi z, cartesian_to_geodetic s.frame.earth (s.frame.to_meter * c.x) (s.frame.to_meter * c.y) (s.frame.to_meter * c.z) =
      (lam, phi, z) → |phi| ≤ π / 2 ∧
        geodetic_to_cartesian s.frame.earth lam phi z = (s.frame.to_meter * c.x, s.frame.to_meter * c.y, s.frame.to_meter * c.z)) :
    Z2WrapUndoes s.inverse s.forward Eq Z2WrapRad c := by
  rintro d hd d' ⟨⟨k, rfl⟩, hb⟩
  obtain ⟨lam, phi, z, hi⟩ : ∃ lam phi z, cartesian_to_geodetic s.frame.earth (s.frame.to_meter * c.x) (s.frame.to_meter * c.y)
    (s.frame.to_meter * c.z) = (lam, phi, z) := ⟨_, _, _, rfl⟩
  obtain ⟨b2, hf⟩ := hk lam phi z hi
  unfold CartStep.inverse at hd
  simp only [num_mul, hi, pure, Except.pure, h.no_over, h.geoc, Bool.false_eq_true, not_false_eq_true, if_true, if_false] at hd
  cases hd
  have fin : finish_angular s.frame lam phi = (angle.adjlon (lam + s.frame.from_greenwich + s.frame.lam0), phi) := by
    unfold finish_angular
    simp only [h.no_over, h.geoc, Bool.false_eq_true, not_false_eq_true, if_true, if_false, num_add, id_run, id_pure]
  obtain ⟨-, j, hj, r⟩ := plain_forth h lam phi _ k b2 rfl (by rw [fin]; exact hb)
  have turn : geodetic_to_cartesian s.frame.earth (lam + 2 * π * j) phi z = geodetic_to_cartesian s.frame.earth lam phi z := by
    have e : lam + 2 * π * j = lam + j * (2 * π) := by ring
    unfold geodetic_to_cartesian
    simp only [num_sin, num_cos, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ⟨c, ?_, rfl⟩
  rw [fin] at hj
  have cu (v : ℝ) : s.frame.fr_meter * (s.frame.to_meter * v) = v := by rw [← mul_assoc, hu, one_mul]
  unfold CartStep.forward
  simp only [num_mul, num_add] at hj ⊢
  simp only [hj, turn, hf, cu, bind, Except.bind, pure, Except.pure]

end ProjModel
