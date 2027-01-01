import ProjProofs.Core.Infinite
import ProjProofs.Core.Z3Latitude
import ProjProofs.Core.Z2WrapPipelines
import ProjProofs.Projections.Z3Steps

/-! # Pipelines of radian steps with any `+lon_wrap`, however far

A wrap beyond 392 degrees can write a longitude that the next step refuses (`|lon| > 10` rad). These theorems ask nothing of the wraps: the
way back is refused, or gives the point back up to whole turns, and never another place. They also say which step refuses. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine Gen.engine.plan Gen.projections.conversions

/-- At `c`, `bwd` never mistakes `fwd`: from any point that stands for `fwd c`, whatever it answers stands for `c`. -/
def Z3Undoes (fwd bwd : Coord ℝ → Except TransformError (Coord ℝ)) (R R' : Z2WrapJoint) (c : Coord ℝ) : Prop :=
  ∀ d, fwd c = .ok d → ∀ d', R' d d' → ∀ c', bwd d' = .ok c' → R c c'

theorem z3_undoes_of {fwd bwd : Coord ℝ → Except TransformError (Coord ℝ)} {R R' : Z2WrapJoint} {c : Coord ℝ}
    (h : Z2WrapUndoes fwd bwd R R' c) : Z3Undoes fwd bwd R R' c := by
  intro d hd d' hd' c' hc'
  obtain ⟨b, e, r⟩ := h d hd d' hd'
  rw [e] at hc'; cases hc'; exact r

/-- Along the path of `c` through the steps, no step is mistaken. -/
def Z3Path (E : Z2WrapJoint) : Z2WrapJoint → List (PipeStep ℝ) → Coord ℝ → Prop
  | R, [], c => ∀ c', E c c' → R c c'
  | R, s :: t, c => ∃ R', Z3Undoes (fun p => stepPoint false p s) (fun p => stepPoint true p s) R R' c ∧
      ∀ d, stepPoint false c s = .ok d → Z3Path E R' t d

/-- Steps never mistaken one by one are never mistaken together. -/
theorem z3_path_back (E R : Z2WrapJoint) (l : List (PipeStep ℝ)) (c e e' c' : Coord ℝ) (h : Z3Path E R l c)
    (ok : l.foldlM (stepPoint false) c = .ok e) (he : E e e') (back : l.reverse.foldlM (stepPoint true) e' = .ok c') : R c c' := by
  induction l generalizing c c' R with
  | nil => cases ok; cases back; exact h e' he
  | cons s t ih =>
    obtain ⟨R', hs, ht⟩ := h
    rw [List.foldlM_cons] at ok
    rw [List.reverse_cons, List.foldlM_append] at back
    cases hd : stepPoint false c s with
    | error err => rw [hd] at ok; cases ok
    | ok d =>
      rw [hd] at ok
      cases hd' : t.reverse.foldlM (stepPoint true) e' with
      | error err => rw [hd'] at back; cases back
      | ok d' =>
        rw [hd'] at back
        have back : (stepPoint true d' s >>= fun x => pure x) = .ok c' := back
        cases hc : stepPoint true d' s with
        | error err => rw [hc] at back; cases back
        | ok b => rw [hc] at back; cases back; exact hs d hd d' (ih R' d d' (ht d hd) ok hd') _ hc

private theorem run_both (p : Pipeline ℝ) (h : Z2WrapPlanned p) (haff : ∀ s ∈ p.steps, Faithful s.inner)
    (no : ∀ s ∈ p.steps, s.omit_fwd = false ∧ s.omit_inv = false) (c : Coord ℝ) :
    p.forward c = p.steps.toList.foldlM (stepPoint false) c ∧ p.inverse c = p.steps.toList.reverse.foldlM (stepPoint true) c := by
  have o : (ordered p.steps false).toList = p.steps.toList := by
    unfold ordered
    simp only [Bool.false_eq_true, if_false, Array.toList_filter]
    exact List.filter_eq_self.mpr fun s hs => by simp [(no s (by simpa using hs)).1]
  have fw : p.forward c = run p.forward_plan c := by
    unfold Pipeline.forward
    simp only [h.stack, Bool.false_eq_true, not_false_eq_true, if_true]
  have bw : p.inverse c = run p.inverse_plan c := by
    unfold Pipeline.inverse
    simp only [h.stack, Bool.false_eq_true, not_false_eq_true, if_true]
  rw [fw, bw, h.forward, h.inverse, plan_correct p.steps false haff, plan_correct p.steps true haff,
    ordered_reverse _ (fun s hs => by rw [(no s hs).1, (no s hs).2]), o]
  exact ⟨rfl, rfl⟩

/-- A pipeline without stack whose steps are never mistaken: whatever its inverse answers, from any point that stands for what the forward
gave, stands for the point that came in. -/
theorem z3_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (haff : ∀ s ∈ p.steps, Faithful s.inner)
    (no : ∀ s ∈ p.steps, s.omit_fwd = false ∧ s.omit_inv = false) (E R : Z2WrapJoint) (c e e' c' : Coord ℝ)
    (path : Z3Path E R p.steps.toList c) (ok : p.forward c = .ok e) (he : E e e') (back : p.inverse e' = .ok c') : R c c' := by
  rw [(run_both p h haff no c).1] at ok
  rw [(run_both p h haff no e').2] at back
  exact z3_path_back E R _ c e e' c' path ok he back

/-! ## The steps from radians to radians -/

/-- The frame of such a step: `+lon_0`, `+pm`, units, any `+lon_wrap`, `+over` or not; no `+geoc`. -/
structure Z3Plain (f : Frame ℝ) : Prop where
  run : f.prepare = .Run
  geoc : f.geoc = false
  vertical : f.vfr_meter * f.vto_meter = 1

/-- `longlat` and `geogoffset`, `+inv` or not, and `geoc`, without `+omit_fwd` or `+omit_inv`: no limit on a wrap or an offset. -/
def Z3Angular (s : PipeStep ℝ) : Prop :=
  (s.omit_fwd = false ∧ s.omit_inv = false) ∧
    ((∃ l : LongLat ℝ, s.inner = l.toStep ∧ Z3Plain l.frame) ∨
      (∃ a : Gen.projections.affine.Affine ℝ, s.inner = a.toStep ∧ Z3Plain a.frame ∧ a.angular = true ∧ a.forward = .identity ∧
        a.reverse = some .identity ∧ a.off.t = 0) ∨
      (∃ g : Gen.projections.spheroid.Geoc ℝ, s.inner = g.toStep ∧ s.inverted = false ∧ Z3Plain g.frame ∧ 0 < g.frame.earth.one_es ∧
        g.frame.earth.one_es ≤ 1))

theorem z3_angular_faithful (s : PipeStep ℝ) (h : Z3Angular s) : Faithful s.inner := by
  have no {s : Step ℝ} (h : ∀ inv, s.affine inv = none) : Faithful s := by
    intro inv a e
    rw [h inv] at e
    cases e
  rcases h.2 with ⟨l, e, -⟩ | ⟨a, e, -⟩ | ⟨g, e, -⟩ <;> rw [e] <;> exact no fun _ => rfl

private theorem in3 {f : Frame ℝ} (h : Z3Plain f) (c : Coord ℝ) (lam phi : ℝ) (hy : |c.y| ≤ π / 2)
    (ok : prepare_forward f c.x c.y = .ok (lam, phi)) : phi = c.y ∧ ∃ k : ℤ, lam = c.x + (-f.from_greenwich - f.lam0) + 2 * π * k := by
  obtain ⟨-, ⟨k, hk, -⟩, -, t, ht, hp⟩ := z2_wrap_enter f c.x c.y lam phi h.run ok
  rw [latitude_gate_ok c.y hy] at ht
  cases ht
  exact ⟨by rw [hp]; simp [z2_wrap_lat_in, h.geoc], k, by rw [hk]; ring⟩

private theorem out3 {f : Frame ℝ} (h : Z3Plain f) (l phi : ℝ) :
    ∃ k : ℤ, finish_angular f l phi = (l - (-f.from_greenwich - f.lam0) + 2 * π * k, phi) := by
  obtain ⟨i, hi, -, -⟩ := z2_wrap_leave f (l + f.from_greenwich + f.lam0) phi 0
  rw [show l + f.from_greenwich + f.lam0 - f.from_greenwich - f.lam0 + 2 * π * ((0 : ℤ) : ℝ) = l by push_cast; ring] at hi
  exact ⟨i, by rw [hi, Prod.mk.injEq]; exact ⟨by ring, by simp [z2_wrap_lat_out, h.geoc]⟩⟩

private theorem entered4 {f : Frame ℝ} {c q : Coord ℝ} {k : ℝ × ℝ → Except TransformError (Coord ℝ)}
    (ok : (prepare_forward f c.x c.y >>= k) = .ok q) : ∃ lam phi, prepare_forward f c.x c.y = .ok (lam, phi) ∧ k (lam, phi) = .ok q := by
  cases hp : prepare_forward f c.x c.y with
  | error e => rw [hp] at ok; cases ok
  | ok p => rw [hp] at ok; exact ⟨p.1, p.2, rfl, ok⟩

/-- What the inner step and its inverse do: a constant in longitude and whole turns; the latitude and the height by `Y`, `Z` there and `Y'`,
`Z'` back. The inverse answers everything; the forward answers, between the poles, exactly the longitudes up to 10 rad. -/
private structure Moves (s : Step ℝ) (Y Y' Z Z' : ℝ → ℝ) (A : ℝ) : Prop where
  there : ∀ c d, |c.y| ≤ π / 2 → s.forward c = .ok d → ∃ k : ℤ, d = ⟨c.x + A + 2 * π * k, Y c.y, Z c.z, c.t⟩
  back : ∀ c, ∃ k : ℤ, s.inverse c = .ok ⟨c.x - A + 2 * π * k, Y' c.y, Z' c.z, c.t⟩
  height : (∀ z, Z' (Z z) = z) ∧ ∀ z, Z (Z' z) = z
  latitude : ∀ y, Y' (Y y) = y
  answers : ∀ c : Coord ℝ, |c.y| ≤ π / 2 → ((∃ d, s.forward c = .ok d) ↔ |c.x| ≤ 10)

private theorem answers_of (f : Frame ℝ) (h : Z3Plain f) (fwd : Coord ℝ → Except TransformError (Coord ℝ)) (g : Coord ℝ → ℝ × ℝ → Coord ℝ)
    (e : ∀ c, fwd c = prepare_forward f c.x c.y >>= fun p => .ok (g c p)) (c : Coord ℝ) (hy : |c.y| ≤ π / 2) :
    (∃ d, fwd c = .ok d) ↔ |c.x| ≤ 10 := by
  constructor
  · rintro ⟨d, hd⟩
    rw [e] at hd
    obtain ⟨lam, phi, hp, -⟩ := entered4 hd
    exact (z2_wrap_enter f c.x c.y lam phi h.run hp).1
  · intro hx
    obtain ⟨lam, hl⟩ := z2_wrap_prepare f c.x c.y h.run hx hy
    exact ⟨_, by rw [e, hl]; rfl⟩

private theorem longlat_moves (l : LongLat ℝ) (h : Z3Plain l.frame) :
    Moves l.toStep id id (fun z => l.frame.vfr_meter * (z + l.frame.z0)) (fun z => l.frame.vto_meter * z - l.frame.z0)
      (-l.frame.from_greenwich - l.frame.lam0) := by
  have v' : l.frame.vto_meter * l.frame.vfr_meter = 1 := by rw [mul_comm]; exact h.vertical
  refine ⟨fun c d hy ok => ?_, fun c => ?_, ⟨fun z => ?_, fun z => ?_⟩, fun _ => rfl, answers_of l.frame h _ (fun c p =>
    ⟨wrap_longitude l.frame.lon_wrap p.1, p.2, l.frame.vfr_meter * (c.z + l.frame.z0), c.t⟩) fun c => rfl⟩
  · change l.forward c = .ok d at ok
    unfold LongLat.forward at ok
    obtain ⟨lam, phi, hp, ok⟩ := entered4 ok
    cases ok
    obtain ⟨e, k, hk⟩ := in3 h c lam phi hy hp
    obtain ⟨m, hm⟩ := z1_wrap_turns l.frame.lon_wrap lam
    refine ⟨k + m, ?_⟩
    rw [Coord.mk.injEq]
    exact ⟨by show wrap_longitude _ lam = _; rw [hm, hk]; push_cast; ring, e, rfl, rfl⟩
  · obtain ⟨k, hk⟩ := out3 h c.x c.y
    exact ⟨k, by rw [show l.toStep.inverse c = l.inverse c from rfl, z2_wrap_longlat_inverse, hk]; rfl⟩
  · simp only [← mul_assoc, v', one_mul, add_sub_cancel_right]
  · simp only [sub_add_cancel, ← mul_assoc, h.vertical, one_mul]

private theorem shift_moves (a : Gen.projections.affine.Affine ℝ) (h : Z3Plain a.frame) (ha : a.angular = true) (hfw : a.forward = .identity)
    (hrv : a.reverse = some .identity) (ht : a.off.t = 0) :
    Moves a.toStep (fun y => a.off.y + y) (fun y => y - a.off.y) (fun z => a.frame.vfr_meter * (a.off.z + z + a.frame.z0))
      (fun z => a.frame.vto_meter * z - a.frame.z0 - a.off.z) (a.off.x + (-a.frame.from_greenwich - a.frame.lam0)) := by
  have v' : a.frame.vto_meter * a.frame.vfr_meter = 1 := by rw [mul_comm]; exact h.vertical
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  have fw (c : Coord ℝ) : a.forward' c = prepare_forward a.frame c.x c.y >>= fun p =>
      .ok ⟨wrap_longitude a.frame.lon_wrap (a.off.x + p.1), a.off.y + p.2, a.frame.vfr_meter * (a.off.z + c.z + a.frame.z0), c.t⟩ := by
    unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular Gen.projections.affine.Affine.forward_raw
    simp only [ha, if_true, hfw, Gen.projections.affine.apply_forward, Gen.projections.affine.Coeffs.identity, num_add, num_mul, zl, ol, ht,
      zero_mul, add_zero, zero_add, one_mul, pure, Except.pure]
  refine ⟨fun c d hy ok => ?_, fun c => ?_, ⟨fun z => ?_, fun z => ?_⟩, fun y => by simp, answers_of a.frame h _ _ fw⟩
  · change a.forward' c = .ok d at ok
    rw [fw] at ok
    obtain ⟨lam, phi, hp, ok⟩ := entered4 ok
    cases ok
    obtain ⟨e, k, hk⟩ := in3 h c lam phi hy hp
    obtain ⟨m, hm⟩ := z1_wrap_turns a.frame.lon_wrap (a.off.x + lam)
    refine ⟨k + m, ?_⟩
    rw [Coord.mk.injEq]
    exact ⟨by show wrap_longitude _ (a.off.x + lam) = _; rw [hm, hk]; push_cast; ring, by show a.off.y + phi = _; rw [e], rfl, rfl⟩
  · obtain ⟨k, hk⟩ := out3 h (c.x - a.off.x) (c.y - a.off.y)
    have fin : ∀ l p, Gen.projections.affine.finish_angular a.frame l p = finish_angular a.frame l p := fun _ _ => rfl
    refine ⟨k, ?_⟩
    show a.inverse c = _
    unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw
    simp only [ha, if_true, hrv, Gen.projections.affine.apply_reverse, Gen.projections.affine.Coeffs.identity, num_add, num_sub, num_mul, zl,
      ol, ht, zero_mul, add_zero, zero_add, one_mul, sub_zero, bind, Except.bind, pure, Except.pure, fin, hk, Except.ok.injEq, Coord.mk.injEq,
      and_true]
    ring
  · simp only [← mul_assoc, v', one_mul]; ring
  · simp only [add_sub_cancel, sub_add_cancel, ← mul_assoc, h.vertical, one_mul]

private theorem geoc_moves (g : Gen.projections.spheroid.Geoc ℝ) (h : Z3Plain g.frame) (e0 : 0 < g.frame.earth.one_es)
    (e1 : g.frame.earth.one_es ≤ 1) :
    Moves g.toStep (fun y => geographic_to_geocentric y g.frame.earth.one_es) (fun y => geocentric_to_geographic y g.frame.earth.one_es)
      (fun z => g.frame.vfr_meter * (z + g.frame.z0)) (fun z => g.frame.vto_meter * z - g.frame.z0)
      (-g.frame.from_greenwich - g.frame.lam0) := by
  have v' : g.frame.vto_meter * g.frame.vfr_meter = 1 := by rw [mul_comm]; exact h.vertical
  have fw (c : Coord ℝ) : g.forward c = prepare_forward g.frame c.x c.y >>= fun p =>
      .ok ⟨wrap_longitude g.frame.lon_wrap p.1, geographic_to_geocentric p.2 g.frame.earth.one_es, g.frame.vfr_meter * (c.z + g.frame.z0),
        c.t⟩ := by
    unfold Gen.projections.spheroid.Geoc.forward
    simp only [num_isNan, Bool.false_eq_true, or_self, if_false]
    rfl
  refine ⟨fun c d hy ok => ?_, fun c => ?_, ⟨fun z => ?_, fun z => ?_⟩, fun y => z2_wrap_geographic_there y _ e0 e1, answers_of g.frame h _ _ fw⟩
  · change g.forward c = .ok d at ok
    rw [fw] at ok
    obtain ⟨lam, phi, hp, ok⟩ := entered4 ok
    cases ok
    obtain ⟨e, k, hk⟩ := in3 h c lam phi hy hp
    obtain ⟨m, hm⟩ := z1_wrap_turns g.frame.lon_wrap lam
    refine ⟨k + m, ?_⟩
    rw [Coord.mk.injEq]
    exact ⟨by show wrap_longitude _ lam = _; rw [hm, hk]; push_cast; ring, by show geographic_to_geocentric phi _ = _; rw [e], rfl, rfl⟩
  · obtain ⟨k, hk⟩ := out3 h c.x (geocentric_to_geographic c.y g.frame.earth.one_es)
    refine ⟨k, ?_⟩
    have inv : g.inverse c = .ok ⟨(finish_angular g.frame c.x (geocentric_to_geographic c.y g.frame.earth.one_es)).1,
        (finish_angular g.frame c.x (geocentric_to_geographic c.y g.frame.earth.one_es)).2, g.frame.vto_meter * c.z - g.frame.z0, c.t⟩ := by
      unfold Gen.projections.spheroid.Geoc.inverse finish_angular
      simp only [num_isNan, Bool.false_eq_true, or_self, if_false]
      by_cases h1 : g.frame.over = true <;> by_cases h2 : g.frame.geoc = true <;>
        simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl
    show g.inverse c = _
    rw [inv, hk]
  · simp only [← mul_assoc, v', one_mul, add_sub_cancel_right]
  · simp only [sub_add_cancel, ← mul_assoc, h.vertical, one_mul]

private theorem angular_moves (s : PipeStep ℝ) (h : Z3Angular s) : ∃ Y Y' Z Z' A, Moves s.inner Y Y' Z Z' A ∧
    (s.inverted = true → ∀ y, Y (Y' y) = y) := by
  rcases h.2 with ⟨l, e, hp⟩ | ⟨a, e, hp, ha, hfw, hrv, ht⟩ | ⟨g, e, hi, hp, e0, e1⟩
  · exact ⟨_, _, _, _, _, by rw [e]; exact longlat_moves l hp, fun _ _ => rfl⟩
  · exact ⟨_, _, _, _, _, by rw [e]; exact shift_moves a hp ha hfw hrv ht, fun _ y => by simp⟩
  · exact ⟨_, _, _, _, _, by rw [e]; exact geoc_moves g hp e0 e1, fun h => by rw [hi] at h; cases h⟩

/-- No such step is ever mistaken, from any name of its longitude, whatever its wrap, with or without `+over`. -/
theorem z3_angular_undoes (s : PipeStep ℝ) (h : Z3Angular s) (c : Coord ℝ) (hy : |c.y| ≤ π / 2)
    (hd : ∀ d, stepPoint false c s = .ok d → |d.y| ≤ π / 2) :
    Z3Undoes (fun p => stepPoint false p s) (fun p => stepPoint true p s) Z2WrapRadAny Z2WrapRadAny c := by
  obtain ⟨Y, Y', Z, Z', A, m, inv⟩ := angular_moves s h
  rintro d ok d' ⟨⟨k, rfl⟩, -⟩ c' bk
  have pole := hd d ok
  cases hi : s.inverted
  · have ok : s.inner.forward c = .ok d := (show stepPoint false c s = s.inner.forward c by simp only [stepPoint, hi]; rfl).symm.trans ok
    have bk : s.inner.inverse { d with x := d.x + 2 * π * k } = .ok c' := (show stepPoint true { d with x := d.x + 2 * π * k } s = s.inner.inverse { d with x := d.x + 2 * π * k } by simp only [stepPoint, hi]; rfl).symm.trans bk
    obtain ⟨i, rfl⟩ := m.there c d hy ok
    obtain ⟨j, hj⟩ := m.back { (⟨c.x + A + 2 * π * i, Y c.y, Z c.z, c.t⟩ : Coord ℝ) with x := c.x + A + 2 * π * i + 2 * π * k }
    rw [hj] at bk
    cases bk
    refine ⟨⟨i + k + j, ?_⟩, trivial⟩
    simp only [m.latitude, m.height.1, Coord.mk.injEq, and_true]
    push_cast; ring
  · have ok : s.inner.inverse c = .ok d := (show stepPoint false c s = s.inner.inverse c by simp only [stepPoint, hi]; rfl).symm.trans ok
    have bk : s.inner.forward { d with x := d.x + 2 * π * k } = .ok c' := (show stepPoint true { d with x := d.x + 2 * π * k } s = s.inner.forward { d with x := d.x + 2 * π * k } by simp only [stepPoint, hi]; rfl).symm.trans bk
    obtain ⟨i, e⟩ := m.back c
    rw [e] at ok
    cases ok
    obtain ⟨j, rfl⟩ := (fun q (hq : |q.y| ≤ π / 2) (h : s.inner.forward q = .ok c') => m.there q c' hq h)
      ⟨c.x - A + 2 * π * i + 2 * π * k, Y' c.y, Z' c.z, c.t⟩ pole bk
    refine ⟨⟨i + k + j, ?_⟩, trivial⟩
    simp only [inv hi, m.height.2, Coord.mk.injEq, and_true]
    push_cast; ring

/-- What the way back through such a step refuses, between the poles: nothing without `+inv`; with `+inv`, exactly the longitudes beyond
10 rad. -/
theorem z3_angular_answers (s : PipeStep ℝ) (h : Z3Angular s) (d : Coord ℝ) (hy : |d.y| ≤ π / 2) :
    (∃ c, stepPoint true d s = .ok c) ↔ (s.inverted = true → |d.x| ≤ 10) := by
  obtain ⟨Y, Y', Z, Z', A, m, -⟩ := angular_moves s h
  cases hi : s.inverted
  · obtain ⟨k, hk⟩ := m.back d
    exact ⟨fun _ h => absurd h (by simp), fun _ => ⟨_, (show stepPoint true d s = s.inner.inverse d by simp only [stepPoint, hi]; rfl).trans hk⟩⟩
  · have := m.answers d hy
    have e : stepPoint true d s = s.inner.forward d := by simp only [stepPoint, hi]; rfl
    rw [e, this]; simp

/-- Any number of them may stand in front of steps that are never mistaken. -/
theorem z3_path_angular (E : Z2WrapJoint) (l t : List (PipeStep ℝ)) (c : Coord ℝ) (hl : ∀ s ∈ l, Z3Angular s) (hp : Z2WrapPoles l c)
    (ht : ∀ d, l.foldlM (stepPoint false) c = .ok d → Z3Path E Z2WrapRadAny t d) : Z3Path E Z2WrapRadAny (l ++ t) c := by
  induction l generalizing c with
  | nil => exact ht c rfl
  | cons s l ih =>
    refine ⟨Z2WrapRadAny, z3_angular_undoes s (hl s (by simp)) c hp.1 (fun d hd => (hp.2 d hd).1), fun d hd => ?_⟩
    refine ih d (fun s' hs' => hl s' (by simp [hs'])) (hp.2 d hd).2 (fun e he => ht e ?_)
    rw [List.foldlM_cons, hd]; exact he

/-- A pipeline of any number of steps from radians to radians, each with any `+lon_wrap`, `+over` or not: from any name of the answer, the
inverse is refused or gives the point back, its longitude whole turns away. Never another place. -/
theorem z3_radians_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (hl : ∀ s ∈ p.steps, Z3Angular s) (c e c' : Coord ℝ) (k : ℤ)
    (hp : Z2WrapPoles p.steps.toList c) (ok : p.forward c = .ok e) (back : p.inverse { e with x := e.x + 2 * π * k } = .ok c') :
    ∃ n : ℤ, c' = { c with x := c.x + 2 * π * n } := by
  have path := z3_path_angular Z2WrapRadAny p.steps.toList [] c (fun s hs => hl s (by simpa using hs)) hp (fun d _ c' h => h)
  rw [List.append_nil] at path
  exact (z3_pipeline p h (fun s hs => z3_angular_faithful s (hl s hs)) (fun s hs => (hl s hs).1) Z2WrapRadAny Z2WrapRadAny c e _ c' path ok
    ⟨⟨k, rfl⟩, trivial⟩ back).1

/-- Whatever the way back through `s` gives, a step accepts it. -/
def Z3Near (s : PipeStep ℝ) : Prop := ∀ d c, stepPoint true d s = .ok c → |c.x| ≤ 10

/-- Where the way back of a list of steps can be refused: only where a `+inv` step receives a longitude, from the step after it, or from
outside (`x`) when it is the last one. -/
def Z3Fits (x : ℝ) : List (PipeStep ℝ) → Prop
  | [] => True
  | [s] => s.inverted = true → |x| ≤ 10
  | s :: t :: l => (s.inverted = true → Z3Near t) ∧ Z3Fits x (t :: l)

private theorem written (f : Frame ℝ) (l phi : ℝ) (ho : f.over = false) : |(finish_angular f l phi).1| ≤ 10 := by
  obtain ⟨j, hj, -, r⟩ := z2_wrap_leave f (l + f.from_greenwich + f.lam0) phi 0
  rw [show l + f.from_greenwich + f.lam0 - f.from_greenwich - f.lam0 + 2 * π * ((0 : ℤ) : ℝ) = l by push_cast; ring] at hj
  have := r ho
  have := pi_lt_four
  rw [hj]
  norm_num at *; linarith

/-- A way back reduces its longitude when the step has no `+inv` and no `+over`: `longlat`, `geogoffset`, `geoc`. -/
theorem z3_near_back (s : PipeStep ℝ) (hi : s.inverted = false)
    (h : (∃ l : LongLat ℝ, s.inner = l.toStep ∧ l.frame.over = false) ∨
      (∃ a : Gen.projections.affine.Affine ℝ, s.inner = a.toStep ∧ a.frame.over = false ∧ a.angular = true ∧ a.reverse = some .identity) ∨
      (∃ g : Gen.projections.spheroid.Geoc ℝ, s.inner = g.toStep ∧ g.frame.over = false)) : Z3Near s := by
  intro d c ok
  have ok : s.inner.inverse d = .ok c := (show stepPoint true d s = s.inner.inverse d by simp only [stepPoint, hi]; rfl).symm.trans ok
  rcases h with ⟨l, e, ho⟩ | ⟨a, e, ho, ha, hrv⟩ | ⟨g, e, ho⟩
  · rw [e] at ok
    have ok : l.inverse d = .ok c := ok
    rw [z2_wrap_longlat_inverse] at ok
    cases ok
    exact written l.frame _ _ ho
  · rw [e] at ok
    have ok : a.inverse d = .ok c := ok
    have fin : ∀ l p, Gen.projections.affine.finish_angular a.frame l p = finish_angular a.frame l p := fun _ _ => rfl
    unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw at ok
    simp only [ha, if_true, hrv, bind, Except.bind, pure, Except.pure, fin] at ok
    cases ok
    exact written a.frame _ _ ho
  · rw [e] at ok
    have ok : g.inverse d = .ok c := ok
    have inv : g.inverse d = .ok ⟨(finish_angular g.frame d.x (geocentric_to_geographic d.y g.frame.earth.one_es)).1,
        (finish_angular g.frame d.x (geocentric_to_geographic d.y g.frame.earth.one_es)).2, g.frame.vto_meter * d.z - g.frame.z0, d.t⟩ := by
      unfold Gen.projections.spheroid.Geoc.inverse finish_angular
      simp only [num_isNan, Bool.false_eq_true, or_self, if_false]
      by_cases h1 : g.frame.over = true <;> by_cases h2 : g.frame.geoc = true <;>
        simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl
    rw [inv] at ok
    cases ok
    exact written g.frame _ _ ho

/-- With `+inv`, no wrap and no `+over`, it does too. -/
theorem z3_near_none (l : LongLat ℝ) (n : String) (o1 o2 : Bool) (hw : l.frame.lon_wrap = none) (hr : l.frame.prepare = .Run)
    (ho : l.frame.over = false) : Z3Near ⟨n, true, o1, o2, l.toStep⟩ := by
  intro d c ok
  have ok : l.forward d = .ok c := ok
  unfold LongLat.forward at ok
  obtain ⟨lam, phi, hp, ok⟩ := entered4 ok
  cases ok
  have := (z2_wrap_enter l.frame d.x d.y lam phi hr hp).2.2.1 ho
  have := pi_lt_four
  have e : wrap_longitude l.frame.lon_wrap lam = lam := by rw [hw]; rfl
  show |wrap_longitude l.frame.lon_wrap lam| ≤ 10
  rw [e]
  norm_num at *; linarith

/-- With `+inv` the way back writes around its wrap: at most 10 rad for a wrap of at most 6.85 rad (392 degrees). -/
theorem z3_near_wrap (l : LongLat ℝ) (n : String) (o1 o2 : Bool) (w : ℝ) (hw : l.frame.lon_wrap = some w) (h : |w| ≤ 6.85) :
    Z3Near ⟨n, true, o1, o2, l.toStep⟩ := by
  intro d c ok
  have ok : l.forward d = .ok c := ok
  unfold LongLat.forward at ok
  obtain ⟨lam, phi, -, ok⟩ := entered4 ok
  cases ok
  have s := (wrap_longitude_spec w lam).2
  have t := abs_add_le (wrap_longitude (some w) lam - w) w
  rw [sub_add_cancel] at t
  have g := pi_lt_d4
  simp only [hw]
  norm_num at h s t g ⊢; linarith

/-- So where no `+inv` step receives a longitude beyond 10 rad, the way back answers, and gives the point back up to whole turns. -/
theorem z3_radians_answers (p : Pipeline ℝ) (h : Z2WrapPlanned p) (hl : ∀ s ∈ p.steps, Z3Angular s) (c e : Coord ℝ) (k : ℤ)
    (hp : Z2WrapPoles p.steps.toList c) (ok : p.forward c = .ok e) (fits : Z3Fits (e.x + 2 * π * k) p.steps.toList) :
    ∃ n : ℤ, p.inverse { e with x := e.x + 2 * π * k } = .ok { c with x := c.x + 2 * π * n } := by
  have faith : ∀ s ∈ p.steps, Faithful s.inner := fun s hs => z3_angular_faithful s (hl s hs)
  have no : ∀ s ∈ p.steps, s.omit_fwd = false ∧ s.omit_inv = false := fun s hs => (hl s hs).1
  have go : ∀ (l : List (PipeStep ℝ)) (c : Coord ℝ), (∀ s ∈ l, Z3Angular s) → Z2WrapPoles l c → l.foldlM (stepPoint false) c = .ok e →
      Z3Fits (e.x + 2 * π * k) l → ∃ c', l.reverse.foldlM (stepPoint true) { e with x := e.x + 2 * π * k } = .ok c' ∧ Z2WrapRadAny c c' ∧
        (l = [] → c'.x = e.x + 2 * π * k) ∧ (∀ s ∈ l.head?, ∃ d, stepPoint true d s = .ok c') := by
    intro l
    induction l with
    | nil => intro c _ _ ok _; cases ok; exact ⟨_, rfl, ⟨⟨k, rfl⟩, trivial⟩, fun _ => rfl, by simp⟩
    | cons s t ih =>
      intro c hl hp ok fits
      rw [List.foldlM_cons] at ok
      cases hd : stepPoint false c s with
      | error err => rw [hd] at ok; cases ok
      | ok d =>
        rw [hd] at ok
        obtain ⟨yd, pt⟩ := hp.2 d hd
        have ft : Z3Fits (e.x + 2 * π * k) t := by
          cases t with
          | nil => trivial
          | cons _ _ => exact fits.2
        obtain ⟨d', f1, f2, f3, f4⟩ := ih d (fun s' hs' => hl s' (by simp [hs'])) pt ok ft
        have yd' : d'.y = d.y := by obtain ⟨⟨n, hn⟩, -⟩ := f2; rw [hn]
        have near : s.inverted = true → |d'.x| ≤ 10 := by
          intro hi
          cases t with
          | nil => rw [f3 rfl]; exact fits hi
          | cons b _ => obtain ⟨q, hq⟩ := f4 b (by simp); exact fits.1 hi q d' hq
        obtain ⟨c', hc⟩ := (z3_angular_answers s (hl s (by simp)) d' (by rw [yd']; exact yd)).mpr near
        refine ⟨c', ?_, z3_angular_undoes s (hl s (by simp)) c hp.1 (fun d hd => (hp.2 d hd).1) d hd d' f2 c' hc, by simp, ?_⟩
        · rw [List.reverse_cons, List.foldlM_append, f1]
          show (stepPoint true d' s >>= fun x => pure x) = _
          rw [hc]; rfl
        · intro b hb
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb; exact ⟨d', hc⟩
  have ok' := ok
  rw [(run_both p h faith no c).1] at ok'
  obtain ⟨c', f1, ⟨⟨n, rfl⟩, -⟩, -⟩ := go p.steps.toList c (fun s hs => hl s (by simpa using hs)) hp ok' fits
  exact ⟨n, by rw [(run_both p h faith no _).2, f1]⟩

/-- Degrees or any unit to radians with any `+lon_wrap`, any number of these steps with theirs, then a projection in any frame without `+geoc`,
`+over` or not, whose kernel undoes itself at the point it receives: the inverse is refused, or gives the point back, its longitude whole
turns of its unit away. -/
theorem z3_to_projection_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (u : UnitConvert ℝ) (hu : Z2WrapToRadians u)
    (l : List (PipeStep ℝ)) (hl : ∀ s ∈ l, Z3Angular s) (f : Frame ℝ) (K : Kernel ℝ) (hf : Z3Plain f) (ha : f.earth.a' * f.earth.ra' = 1)
    (hm : f.fr_meter * f.to_meter = 1) (n1 n2 : String)
    (hS : p.steps.toList = z2_wrap_step n1 u.toStep :: (l ++ [z2_wrap_step n2 (Classic.new f K).toStep])) (c e c' : Coord ℝ)
    (hp : ∀ d, u.forward c = .ok d → Z2WrapPoles l d)
    (hk : ∀ d q, u.forward c = .ok d → l.foldlM (stepPoint false) d = .ok q → Z2WrapKernelAt f K q) (ok : p.forward c = .ok e)
    (back : p.inverse e = .ok c') : ∃ k : ℤ, c' = { c with x := c.x + 2 * π / u.xy_factor * k } := by
  have mem : ∀ s ∈ p.steps, s = z2_wrap_step n1 u.toStep ∨ s ∈ l ∨ s = z2_wrap_step n2 (Classic.new f K).toStep := by
    intro s hs
    have : s ∈ p.steps.toList := by simpa using hs
    rw [hS] at this
    simpa using this
  refine (z3_pipeline p h (fun s hs => ?_) (fun s hs => ?_) Eq (Z2WrapTurns (2 * π / u.xy_factor) fun _ => True) c e e c' ?_ ok rfl back).1
  · rcases mem s hs with rfl | h | rfl
    · exact UnitConvert.affine_faithful u
    · exact z3_angular_faithful s (hl s h)
    · intro inv a e
      exact absurd (show (none : Option (Affine ℝ)) = some a from e) (by simp)
  · rcases mem s hs with rfl | h | rfl
    · exact ⟨rfl, rfl⟩
    · exact (hl s h).1
    · exact ⟨rfl, rfl⟩
  · rw [hS]
    refine ⟨Z2WrapRadAny, z3_undoes_of (z2_wrap_undoes_to_radians u hu.xy hu.z hu.t_in hu.t_out hu.right hu.vertical hu.origin hu.left
      (fun _ => True) c), fun d hd => z3_path_angular Eq l _ d hl (hp d hd) fun q hq => ?_⟩
    obtain ⟨b1, b2⟩ := hk d q hd hq
    refine ⟨Eq, ?_, fun _ _ _ h => h⟩
    rintro b hb b' rfl q' hq'
    obtain ⟨x', e1, ⟨i, hi, -⟩⟩ := z3_projection f K ha hm hf.vertical hf.run hf.geoc q b q.y b1 hb
      fun lam X Y h1 h2 _ _ => ⟨0, by simpa using b2 lam q.y X Y h1 h2, fun _ => rfl⟩
    have hq' : (Classic.new f K).inverse b = .ok q' := hq'
    rw [e1] at hq'
    cases hq'
    exact ⟨⟨i, by rw [hi]⟩, trivial⟩

/-- From one projection to another through any number of these steps, no `+over` in the first projection: the inverse is refused, or gives the
plane point back ITSELF. -/
theorem z3_between_projections_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (f g : Frame ℝ) (K L : Kernel ℝ) (hf : Z3Plain f)
    (ho : f.over = false) (ha : f.earth.a' * f.earth.ra' = 1) (hm : f.fr_meter * f.to_meter = 1) (hg : Z3Plain g)
    (ga : g.earth.a' * g.earth.ra' = 1) (gm : g.fr_meter * g.to_meter = 1) (l : List (PipeStep ℝ)) (hl : ∀ s ∈ l, Z3Angular s)
    (n1 n2 : String)
    (hS : p.steps.toList = z2_wrap_step_inv n1 (Classic.new f K).toStep :: (l ++ [z2_wrap_step n2 (Classic.new g L).toStep]))
    (c e c' : Coord ℝ)
    (hK : ∀ lam phi, K.inverse ((f.to_meter * c.x - f.x0) * f.earth.ra') ((f.to_meter * c.y - f.y0) * f.earth.ra') = .ok (lam, phi) →
      |lam| < π - 1.0e-12 ∧ |phi| ≤ π / 2 ∧
        K.forward lam phi = .ok ((f.to_meter * c.x - f.x0) * f.earth.ra', (f.to_meter * c.y - f.y0) * f.earth.ra'))
    (hp : ∀ d, (Classic.new f K).inverse c = .ok d → Z2WrapPoles l d)
    (hL : ∀ d q, (Classic.new f K).inverse c = .ok d → l.foldlM (stepPoint false) d = .ok q → Z2WrapKernelAt g L q)
    (ok : p.forward c = .ok e) (back : p.inverse e = .ok c') : c' = c := by
  have mem : ∀ s ∈ p.steps, s = z2_wrap_step_inv n1 (Classic.new f K).toStep ∨ s ∈ l ∨ s = z2_wrap_step n2 (Classic.new g L).toStep := by
    intro s hs
    have : s ∈ p.steps.toList := by simpa using hs
    rw [hS] at this
    simpa using this
  refine (z3_pipeline p h (fun s hs => ?_) (fun s hs => ?_) Eq Eq c e e c' ?_ ok rfl back).symm
  · rcases mem s hs with rfl | h | rfl
    · intro inv a e
      exact absurd (show (none : Option (Affine ℝ)) = some a from e) (by simp)
    · exact z3_angular_faithful s (hl s h)
    · intro inv a e
      exact absurd (show (none : Option (Affine ℝ)) = some a from e) (by simp)
  · rcases mem s hs with rfl | h | rfl
    · exact ⟨rfl, rfl⟩
    · exact (hl s h).1
    · exact ⟨rfl, rfl⟩
  · rw [hS]
    refine ⟨Z2WrapRadAny, ?_, fun d hd => z3_path_angular Eq l _ d hl (hp d hd) fun q hq => ?_⟩
    · rintro d hd d' ⟨t, -⟩ b hb
      have hd : (Classic.new f K).inverse c = .ok d := hd
      have hb : (Classic.new f K).forward d' = .ok b := hb
      have ten : |d'.x| ≤ 10 := by
        have hb' := hb
        unfold Classic.forward Classic.new at hb'
        simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false] at hb'
        obtain ⟨lam, phi, hp, -⟩ := entered4 hb'
        exact (z2_wrap_enter f d'.x d'.y lam phi hf.run hp).1
      have und := z2_wrap_undoes_projection_inv { f with lon_wrap := none } K ⟨hf.run, ho, hf.geoc, hf.vertical, by simp⟩ ha hm c hK d hd d'
        ⟨t, ten⟩
      obtain ⟨b', e1, e2⟩ := und
      have e1 : (Classic.new f K).forward d' = .ok b' := e1
      rw [hb] at e1
      cases e1
      exact e2
    · obtain ⟨b1, b2⟩ := hL d q hd hq
      refine ⟨Eq, ?_, fun _ _ _ h => h⟩
      rintro b hb b' rfl q' hq'
      obtain ⟨x', e1, ⟨i, hi, -⟩⟩ := z3_projection g L ga gm hg.vertical hg.run hg.geoc q b q.y b1 hb
        fun lam X Y h1 h2 _ _ => ⟨0, by simpa using b2 lam q.y X Y h1 h2, fun _ => rfl⟩
      have hq' : (Classic.new g L).inverse b = .ok q' := hq'
      rw [e1] at hq'
      cases hq'
      exact ⟨⟨i, by rw [hi]⟩, trivial⟩

end ProjModel
