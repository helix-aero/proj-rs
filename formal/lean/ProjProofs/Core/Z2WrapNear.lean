import ProjProofs.Core.Infinite
import ProjProofs.Core.Z2WrapPipelines
import ProjProofs.Core.Z2WrapUtm

/-! # Pipelines with `+lon_wrap` that end with `utm`

The kernel of `utm` is undone within `1e-13` rad, not exactly. The steps before it only add constants and whole turns, so they pass that
error on as it is. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine Gen.engine.plan Gen.projections.conversions

/-- `d` is `c` within `m` in longitude and latitude, and its longitude whole turns of `T` away; height and time are the same; `P` holds of the
longitude. -/
def Z2WrapNear (T m : ℝ) (P : ℝ → Prop) : Z2WrapJoint := fun c d =>
  (∃ k : ℤ, |d.x - (c.x + T * k)| ≤ m) ∧ |d.y - c.y| ≤ m ∧ d.z = c.z ∧ d.t = c.t ∧ P d.x

/-- The steps that only add: `longlat` and `geogoffset`, `+inv` or not. -/
def Z2WrapAdds (s : PipeStep ℝ) : Prop :=
  (s.omit_fwd = false ∧ s.omit_inv = false) ∧
    ((∃ l : LongLat ℝ, s.inner = l.toStep ∧ Z2WrapPlain l.frame) ∨
      (∃ a : Gen.projections.affine.Affine ℝ, s.inner = a.toStep ∧ Z2WrapShift a ∧ |a.off.x| ≤ 6.85))

theorem z2_wrap_adds_angular (s : PipeStep ℝ) (h : Z2WrapAdds s) : Z2WrapAngular s :=
  ⟨h.1, h.2.elim Or.inl fun h => Or.inr (Or.inl h)⟩

/-- Along the path of `c`, no latitude nearer to a pole than `m`. -/
def Z2WrapPolesBy (m : ℝ) : List (PipeStep ℝ) → Coord ℝ → Prop
  | [], _ => True
  | s :: t, c => |c.y| ≤ π / 2 - m ∧ ∀ d, stepPoint false c s = .ok d → |d.y| ≤ π / 2 - m ∧ Z2WrapPolesBy m t d

private theorem frame_in {f : Frame ℝ} (h : Z2WrapPlain f) (c : Coord ℝ) (hx : |c.x| ≤ 10) (hy : |c.y| ≤ π / 2) :
    ∃ k : ℤ, prepare_forward f c.x c.y = .ok (c.x - f.from_greenwich - f.lam0 + 2 * π * k, c.y) := by
  obtain ⟨lam, hl⟩ := z2_wrap_prepare f c.x c.y h.run hx hy
  rw [show z2_wrap_lat_in f c.y = c.y by simp [z2_wrap_lat_in, h.geoc]] at hl
  obtain ⟨-, ⟨k, hk, -⟩, -⟩ := z2_wrap_enter f _ _ lam _ h.run hl
  exact ⟨k, by rw [hl, hk]⟩

private theorem frame_out {f : Frame ℝ} (h : Z2WrapPlain f) (l phi : ℝ) :
    ∃ k : ℤ, finish_angular f l phi = (l + f.from_greenwich + f.lam0 + 2 * π * k, phi) := by
  obtain ⟨i, hi, -, -⟩ := z2_wrap_leave f (l + f.from_greenwich + f.lam0) phi 0
  rw [show l + f.from_greenwich + f.lam0 - f.from_greenwich - f.lam0 + 2 * π * ((0 : ℤ) : ℝ) = l by push_cast; ring] at hi
  exact ⟨i, by rw [hi]; simp [z2_wrap_lat_out, h.geoc]⟩

/-- Such a step answers every longitude up to 10 rad (any with `+inv`) and every latitude up to the poles, adds the same constants to all of them, and moves the
longitude by whole turns. -/
theorem z2_wrap_adds (s : PipeStep ℝ) (h : Z2WrapAdds s) : ∃ A B : ℝ, ∃ Z : ℝ → ℝ, ∀ c : Coord ℝ, (s.inverted = false → |c.x| ≤ 10) → |c.y| ≤ π / 2 →
    ∃ k : ℤ, stepPoint false c s = .ok ⟨c.x + A + 2 * π * k, c.y + B, Z c.z, c.t⟩ := by
  have zl : (0.0 : ℝ) = 0 := by norm_num
  have ol : (1.0 : ℝ) = 1 := by norm_num
  rcases h.2 with ⟨l, e, hp⟩ | ⟨a, e, hp, -⟩
  · cases hi : s.inverted
    · refine ⟨-l.frame.from_greenwich - l.frame.lam0, 0, fun z => l.frame.vfr_meter * (z + l.frame.z0), fun c hx hy => ?_⟩
      have f1 : stepPoint false c s = l.forward c := by simp only [stepPoint, hi, e]; rfl
      obtain ⟨k, hk⟩ := frame_in hp c (hx rfl) hy
      obtain ⟨m, hm⟩ := z1_wrap_turns l.frame.lon_wrap (c.x - l.frame.from_greenwich - l.frame.lam0 + 2 * π * k)
      refine ⟨k + m, ?_⟩
      rw [f1]
      unfold LongLat.forward
      simp only [hk, hm, num_mul, num_add, add_zero, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Coord.mk.injEq, and_true]
      push_cast; ring
    · refine ⟨l.frame.from_greenwich + l.frame.lam0, 0, fun z => l.frame.vto_meter * z - l.frame.z0, fun c hx hy => ?_⟩
      have f1 : stepPoint false c s = l.inverse c := by simp only [stepPoint, hi, e]; rfl
      obtain ⟨k, hk⟩ := frame_out hp c.x c.y
      refine ⟨k, ?_⟩
      rw [f1, z2_wrap_longlat_inverse, hk]
      simp only [add_zero, Except.ok.injEq, Coord.mk.injEq, and_true]
      ring
  · cases hi : s.inverted
    · refine ⟨a.off.x - a.frame.from_greenwich - a.frame.lam0, a.off.y, fun z => a.frame.vfr_meter * (a.off.z + z + a.frame.z0),
        fun c hx hy => ?_⟩
      have f1 : stepPoint false c s = a.forward' c := by simp only [stepPoint, hi, e]; rfl
      obtain ⟨k, hk⟩ := frame_in hp.plain c (hx rfl) hy
      obtain ⟨m, hm⟩ := z1_wrap_turns a.frame.lon_wrap (a.off.x + (c.x - a.frame.from_greenwich - a.frame.lam0 + 2 * π * k))
      refine ⟨k + m, ?_⟩
      rw [f1]
      unfold Gen.projections.affine.Affine.forward' Gen.projections.affine.Affine.forward_angular Gen.projections.affine.Affine.forward_raw
      simp only [hp.angular, if_true, hk, hp.forward, Gen.projections.affine.apply_forward, Gen.projections.affine.Coeffs.identity, num_add,
        num_mul, zl, ol, hp.time, zero_mul, add_zero, zero_add, one_mul, bind, Except.bind, pure, Except.pure, hm, Except.ok.injEq,
        Coord.mk.injEq, and_true]
      exact ⟨by push_cast; ring, by ring⟩
    · refine ⟨a.frame.from_greenwich + a.frame.lam0 - a.off.x, -a.off.y, fun z => a.frame.vto_meter * z - a.frame.z0 - a.off.z,
        fun c hx hy => ?_⟩
      have f1 : stepPoint false c s = a.inverse c := by simp only [stepPoint, hi, e]; rfl
      obtain ⟨k, hk⟩ := frame_out hp.plain (c.x - a.off.x) (c.y - a.off.y)
      have fin : ∀ l p, Gen.projections.affine.finish_angular a.frame l p = finish_angular a.frame l p := fun _ _ => rfl
      refine ⟨k, ?_⟩
      rw [f1]
      unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw
      simp only [hp.angular, if_true, hp.reverse, Gen.projections.affine.apply_reverse, Gen.projections.affine.Coeffs.identity, num_add, num_sub,
        num_mul, zl, ol, hp.time, zero_mul, add_zero, zero_add, one_mul, sub_zero, bind, Except.bind, pure, Except.pure, fin, hk,
        Except.ok.injEq, Coord.mk.injEq, and_true]
      exact ⟨by ring, by ring⟩

/-- Without `+inv`, an answer means a longitude of at most 10 rad. -/
theorem z2_wrap_adds_accepts (s : PipeStep ℝ) (h : Z2WrapAdds s) (c d : Coord ℝ) (ok : stepPoint false c s = .ok d) (hi : s.inverted = false) :
    |c.x| ≤ 10 := by
  have go (f : Frame ℝ) (hr : f.prepare = .Run) (k : ℝ × ℝ → Except TransformError (Coord ℝ)) (ok : (prepare_forward f c.x c.y >>= k) = .ok d) :
      |c.x| ≤ 10 := by
    cases hp : prepare_forward f c.x c.y with
    | error e => rw [hp] at ok; cases ok
    | ok p => exact (z2_wrap_enter f c.x c.y p.1 p.2 hr hp).1
  rcases h.2 with ⟨l, e, hp⟩ | ⟨a, e, hp, -⟩
  · have f1 : stepPoint false c s = l.forward c := by simp only [stepPoint, hi, e]; rfl
    rw [f1] at ok
    exact go l.frame hp.run _ ok
  · have f1 : stepPoint false c s = a.forward' c := by simp only [stepPoint, hi, e]; rfl
    rw [f1] at ok
    unfold Gen.projections.affine.Affine.forward' at ok
    rw [if_pos hp.angular] at ok
    exact go a.frame hp.plain.run _ ok

/-- Hence it passes on an error of at most `m` as it is. -/
theorem z2_wrap_adds_undoes (s : PipeStep ℝ) (h : Z2WrapAdds s) (m : ℝ) (c : Coord ℝ) (hy : |c.y| ≤ π / 2 - m) (h0 : 0 ≤ m)
    (hd : ∀ d, stepPoint false c s = .ok d → |d.y| ≤ π / 2 - m) :
    Z2WrapUndoes (fun p => stepPoint false p s) (fun p => stepPoint true p s) (Z2WrapNear (2 * π) m fun x => |x| ≤ 10)
      (Z2WrapNear (2 * π) m fun x => |x| ≤ 10) c := by
  rintro d ok d' ⟨⟨k, kx⟩, ky, kz, kt, kb⟩
  obtain ⟨A, B, Z, add⟩ := z2_wrap_adds s h
  obtain ⟨i, hi⟩ := add c (z2_wrap_adds_accepts s h c d ok) (hy.trans (by linarith))
  have ok' := hd d ok
  have e : d = ⟨c.x + A + 2 * π * i, c.y + B, Z c.z, c.t⟩ := by
    have ok : stepPoint false c s = .ok d := ok
    rw [hi] at ok; cases ok; rfl
  subst e
  simp only at kx ky kz kt ok'
  obtain ⟨u, hu⟩ : ∃ u, u = d'.x - (c.x + A + 2 * π * i + 2 * π * k) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = d'.y - (c.y + B) := ⟨_, rfl⟩
  rw [← hu] at kx
  rw [← hv] at ky
  obtain ⟨j, hj⟩ := angle.adjlon_congr (c.x + u)
  have r := angle.adjlon_range (c.x + u)
  have bx : |angle.adjlon (c.x + u)| ≤ 10 := by
    have := pi_lt_four
    norm_num at r ⊢; linarith
  have by' : |c.y + v| ≤ π / 2 := (abs_add_le _ _).trans (by linarith)
  have bd : |c.y + v + B| ≤ π / 2 := by
    rw [show c.y + v + B = c.y + B + v by ring]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := add ⟨angle.adjlon (c.x + u), c.y + v, c.z, c.t⟩ (fun _ => bx) by'
  obtain ⟨c', e1, ⟨w, rfl⟩, b⟩ := z2_wrap_angular_undoes s (z2_wrap_adds_angular s h) ⟨angle.adjlon (c.x + u), c.y + v, c.z, c.t⟩ by'
    (fun q hq => by rw [hn] at hq; cases hq; exact bd) _ hn d' ⟨⟨i + k + j - n, by
      obtain ⟨x', y', z', t'⟩ := d'
      simp only at hu hv kz kt
      rw [Coord.mk.injEq]
      refine ⟨?_, by rw [hv]; ring, kz, kt⟩
      simp only [hj]
      rw [hu]; push_cast; ring⟩, kb⟩
  refine ⟨_, e1, ⟨w - j, ?_⟩, ?_, rfl, rfl, b⟩
  · simp only
    rw [hj, show c.x + u - 2 * π * j + 2 * π * w - (c.x + 2 * π * ((w - j : ℤ) : ℝ)) = u by push_cast; ring]
    exact kx
  · simp only
    rw [add_sub_cancel_left]; exact ky

/-- Any number of them in front of steps that are undone from radians within `m`. -/
theorem z2_wrap_path_adds (E : Z2WrapJoint) (m : ℝ) (h0 : 0 ≤ m) (l t : List (PipeStep ℝ)) (c : Coord ℝ) (hl : ∀ s ∈ l, Z2WrapAdds s)
    (hp : Z2WrapPolesBy m l c)
    (ht : ∀ d, l.foldlM (stepPoint false) c = .ok d → Z2WrapPath E (Z2WrapNear (2 * π) m fun x => |x| ≤ 10) t d) :
    Z2WrapPath E (Z2WrapNear (2 * π) m fun x => |x| ≤ 10) (l ++ t) c := by
  induction l generalizing c with
  | nil => exact ht c rfl
  | cons s l ih =>
    refine ⟨_, z2_wrap_adds_undoes s (hl s (by simp)) m c hp.1 h0 (fun d hd => (hp.2 d hd).1), fun d hd => ?_⟩
    refine ih d (fun s' hs' => hl s' (by simp [hs'])) (hp.2 d hd).2 (fun e he => ht e ?_)
    rw [List.foldlM_cons, hd]; exact he

/-- The `utm` step at the end: what its kernel loses, and whole turns. -/
theorem z2_wrap_undoes_utm (f : Frame ℝ) (h : Z2WrapMetres f) (hn : |f.earth.n'| ≤ 1 / 500) (hk : f.k0 ≠ 0) (c : Coord ℝ) (hy : |c.y| ≤ 3 / 2)
    (hl : ∀ lam phi, prepare_forward f c.x c.y = .ok (lam, phi) → |lam| ≤ 9 / 100) :
    Z2WrapUndoes (classic_tmerc f).forward (classic_tmerc f).inverse (Z2WrapNear (2 * π) (1 / 10000000000000) fun x => |x| ≤ 10) Eq c := by
  rintro d hd d' rfl
  have hpi := pi_gt_d4
  have yy : |c.y| ≤ π / 2 := by linarith
  have ok := hd
  change (Classic.new f _).forward c = .ok d at ok
  unfold Classic.forward Classic.new at ok
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false] at ok
  cases hp : prepare_forward f c.x c.y with
  | error e => simp only [hp, bind, Except.bind] at ok; cases ok
  | ok p =>
    obtain ⟨lam, phi⟩ := p
    obtain ⟨-, -, -, t, ht, hphi⟩ := z2_wrap_enter f c.x c.y lam phi h.plain.run hp
    rw [latitude_gate_ok c.y yy] at ht
    cases ht
    have e : phi = c.y := by rw [hphi]; simp [z2_wrap_lat_in, h.plain.geoc]
    have near := hl lam phi hp
    rw [e] at hp
    obtain ⟨q, c', k, a1, a2, b1, b2, b3, b4, -, r⟩ := z2_wrap_utm_step f (by rw [mul_comm]; exact h.radius) hn hk h.units h.plain.vertical
      h.plain.run h.plain.geoc c lam hp hy near
    rw [hd] at a1
    cases a1
    refine ⟨c', a2, ⟨k, b1⟩, b2, b3, b4, ?_⟩
    have := r h.plain.no_over
    have := pi_lt_four
    norm_num at *; linarith

/-- `unitconvert` to radians in front: the error is turned into its unit. -/
theorem z2_wrap_undoes_to_radians_near (u : UnitConvert ℝ) (h : Z2WrapToRadians u) (m : ℝ) (c : Coord ℝ) :
    Z2WrapUndoes u.forward u.inverse (Z2WrapNear (2 * π / u.xy_factor) (m / |u.xy_factor|) fun _ => True)
      (Z2WrapNear (2 * π) m fun x => |x| ≤ 10) c := by
  rintro d hd d' ⟨⟨k, kx⟩, ky, kz, kt, -⟩
  have hx := h.xy
  have hz := h.z
  have a0 : 0 < |u.xy_factor| := abs_pos.mpr hx
  obtain ⟨n, hn⟩ := z1_wrap_turns u.lon_wrap (c.x * u.xy_factor)
  have uf : u.forward c = .ok ⟨c.x * u.xy_factor + 2 * π * n, c.y * u.xy_factor, c.z * u.z_factor, c.t⟩ := by
    unfold UnitConvert.forward UnitConvert.convert convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, h.t_in, h.t_out, num_mul, num_add, id_run, id_pure, pure, Except.pure, h.right, if_true,
      h.vertical, h.origin, one_mul, add_zero, hn]
  rw [uf] at hd
  cases hd
  simp only at kx ky kz kt
  have scale (a : ℝ) (b : ℝ) (hab : |a| ≤ m) (e : b = a * (1 / u.xy_factor)) : |b| ≤ m / |u.xy_factor| := by
    rw [e, abs_mul, abs_div, abs_one, mul_one_div]
    exact div_le_div_of_nonneg_right hab a0.le
  refine ⟨⟨d'.x * (1 / u.xy_factor), d'.y * (1 / u.xy_factor), d'.z * (1 / u.z_factor), d'.t⟩, ?_, ⟨n + k, scale _ _ kx ?_⟩, scale _ _ ky ?_,
    ?_, kt, trivial⟩
  · unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, h.t_in, h.t_out, h.left, num_mul, num_div, num_ofScientific, one_lit, id_run, id_pure,
      pure, Except.pure, if_false]
  · simp only; field_simp; push_cast; ring
  · simp only; field_simp
  · simp only [kz]; field_simp

/-- Degrees (or any unit) to radians with any `+lon_wrap`, any number of `longlat` and `geogoffset` steps with theirs, `+inv` or not, then `utm`:
the inverse gives the point back within `1e-13` rad in its unit, its longitude whole turns away, height and time exactly. -/
theorem z2_wrap_to_utm_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (u : UnitConvert ℝ) (hu : Z2WrapToRadians u) (l : List (PipeStep ℝ))
    (hl : ∀ s ∈ l, Z2WrapAdds s) (f : Frame ℝ) (hf : Z2WrapMetres f) (hn : |f.earth.n'| ≤ 1 / 500) (hk : f.k0 ≠ 0) (n1 n2 : String)
    (hS : p.steps.toList = z2_wrap_step n1 u.toStep :: (l ++ [z2_wrap_step n2 (classic_tmerc f)])) (c e : Coord ℝ)
    (hp : ∀ d, u.forward c = .ok d → Z2WrapPolesBy (1 / 10000000000000) l d)
    (hq : ∀ d q, u.forward c = .ok d → l.foldlM (stepPoint false) d = .ok q → |q.y| ≤ 3 / 2 ∧
      ∀ lam phi, prepare_forward f q.x q.y = .ok (lam, phi) → |lam| ≤ 9 / 100) (ok : p.forward c = .ok e) :
    ∃ c', ∃ k : ℤ, p.inverse e = .ok c' ∧ |c'.x - (c.x + 2 * π / u.xy_factor * k)| ≤ 1 / 10000000000000 / |u.xy_factor| ∧
      |c'.y - c.y| ≤ 1 / 10000000000000 / |u.xy_factor| ∧ c'.z = c.z ∧ c'.t = c.t := by
  have mem : ∀ s ∈ p.steps, s = z2_wrap_step n1 u.toStep ∨ s ∈ l ∨ s = z2_wrap_step n2 (classic_tmerc f) := by
    intro s hs
    have : s ∈ p.steps.toList := by simpa using hs
    rw [hS] at this
    simpa using this
  have no : ∀ s ∈ p.steps, s.omit_fwd = false ∧ s.omit_inv = false := by
    intro s hs
    rcases mem s hs with rfl | h | rfl
    · exact ⟨rfl, rfl⟩
    · exact (hl s h).1
    · exact ⟨rfl, rfl⟩
  have faith : ∀ s ∈ p.steps, Faithful s.inner := by
    intro s hs
    rcases mem s hs with rfl | h | rfl
    · exact UnitConvert.affine_faithful u
    · exact z2_wrap_angular_faithful s (z2_wrap_adds_angular s (hl s h))
    · intro inv a e
      exact absurd (show (none : Option (Affine ℝ)) = some a from e) (by simp)
  have o : (ordered p.steps false).toList = p.steps.toList := by
    unfold ordered
    simp only [Bool.false_eq_true, if_false, Array.toList_filter]
    exact List.filter_eq_self.mpr fun s hs => by simp [(no s (by simpa using hs)).1]
  have path : Z2WrapPath Eq (Z2WrapNear (2 * π / u.xy_factor) (1 / 10000000000000 / |u.xy_factor|) fun _ => True)
      (ordered p.steps false).toList c := by
    rw [o, hS]
    refine ⟨_, z2_wrap_undoes_to_radians_near u hu (1 / 10000000000000) c, fun d hd => ?_⟩
    refine z2_wrap_path_adds Eq _ (by norm_num) l _ d hl (hp d hd) (fun q h => ?_)
    obtain ⟨b1, b2⟩ := hq d q hd h
    exact ⟨Eq, z2_wrap_undoes_utm f hf hn hk q b1 b2, fun _ _ _ h => h⟩
  obtain ⟨c', e1, ⟨k, kx⟩, ky, kz, kt, -⟩ := z2_wrap_pipeline p h.forward h.inverse h.stack faith (fun s hs => by rw [(no s hs).1, (no s hs).2])
    Eq _ c e e path ok rfl
  exact ⟨c', k, e1, kx, ky, kz, kt⟩

end ProjModel
