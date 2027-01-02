import ProjProofs.Core.Z2WrapChain

/-! # Whole pipelines with `+lon_wrap` anywhere

Any number of `longlat`, `geogoffset` and `geoc` steps, each with its own `+lon_wrap`, `+lon_0` and `+pm`, `+inv` or not, alone, between
degrees and a projection, or between two projections. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine Gen.engine.plan Gen.projections.conversions Gen.projections.axisswap

/-- The steps from radians to radians: `longlat` and `geogoffset` (offset in longitude of at most 6.85 rad), `+inv` or not, and `geoc`, in a
plain frame, without `+omit_fwd` or `+omit_inv`. -/
def Z2WrapAngular (s : PipeStep ℝ) : Prop :=
  (s.omit_fwd = false ∧ s.omit_inv = false) ∧
    ((∃ l : LongLat ℝ, s.inner = l.toStep ∧ Z2WrapPlain l.frame) ∨
      (∃ a : Gen.projections.affine.Affine ℝ, s.inner = a.toStep ∧ Z2WrapShift a ∧ |a.off.x| ≤ 6.85) ∨
      (∃ g : Gen.projections.spheroid.Geoc ℝ, s.inner = g.toStep ∧ s.inverted = false ∧ Z2WrapPlain g.frame ∧ 0 < g.frame.earth.one_es ∧
        g.frame.earth.one_es ≤ 1))

/-- Along the path of `c`, no latitude beyond a pole. -/
def Z2WrapPoles : List (PipeStep ℝ) → Coord ℝ → Prop
  | [], _ => True
  | s :: t, c => |c.y| ≤ π / 2 ∧ ∀ d, stepPoint false c s = .ok d → |d.y| ≤ π / 2 ∧ Z2WrapPoles t d

private theorem no_affine {s : Step ℝ} (h : ∀ inv, s.affine inv = none) : Faithful s := by
  intro inv a e
  rw [h inv] at e
  cases e

theorem z2_wrap_angular_faithful (s : PipeStep ℝ) (h : Z2WrapAngular s) : Faithful s.inner := by
  rcases h.2 with ⟨l, e, -⟩ | ⟨a, e, -⟩ | ⟨g, e, -⟩ <;> rw [e] <;> exact no_affine fun _ => rfl

/-- Each such step is undone up to whole turns, from any longitude of the place that a step accepts. -/
theorem z2_wrap_angular_undoes (s : PipeStep ℝ) (h : Z2WrapAngular s) (c : Coord ℝ) (hy : |c.y| ≤ π / 2)
    (hd : ∀ d, stepPoint false c s = .ok d → |d.y| ≤ π / 2) :
    Z2WrapUndoes (fun p => stepPoint false p s) (fun p => stepPoint true p s) Z2WrapRad Z2WrapRad c := by
  have any {fwd bwd : Coord ℝ → Except TransformError (Coord ℝ)} (h : Z2WrapUndoes fwd bwd Z2WrapRadTurn Z2WrapRadAny c) :
      Z2WrapUndoes fwd bwd Z2WrapRad Z2WrapRad c := z2_wrap_undoes_mono h (z2_wrap_turn_accepted c) (fun _ _ h => ⟨h.1, trivial⟩)
  rcases h.2 with ⟨l, e, hp⟩ | ⟨a, e, hp, hx⟩ | ⟨g, e, hi, hp, e0, e1⟩
  · cases hi : s.inverted
    · have f1 : (fun p => stepPoint false p s) = l.forward := by funext p; simp only [stepPoint, hi, e]; rfl
      have f2 : (fun p => stepPoint true p s) = l.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
      rw [f1, f2]; exact any (z2_wrap_undoes_longlat l hp c hy)
    · have f1 : (fun p => stepPoint false p s) = l.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
      have f2 : (fun p => stepPoint true p s) = l.forward := by funext p; simp only [stepPoint, hi, e]; rfl
      rw [f1, f2]; exact z2_wrap_undoes_longlat_inv l hp c hy
  · cases hi : s.inverted
    · have f1 : (fun p => stepPoint false p s) = a.forward' := by funext p; simp only [stepPoint, hi, e]; rfl
      have f2 : (fun p => stepPoint true p s) = a.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
      rw [f1, f2]; exact any (z2_wrap_undoes_geogoffset a hp c hy)
    · have f1 : (fun p => stepPoint false p s) = a.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
      have f2 : (fun p => stepPoint true p s) = a.forward' := by funext p; simp only [stepPoint, hi, e]; rfl
      have out := fun d => hd d
      rw [show (∀ d, stepPoint false c s = .ok d → |d.y| ≤ π / 2) = ∀ d, a.inverse c = .ok d → |d.y| ≤ π / 2 by
        rw [show stepPoint false c s = a.inverse c from congrFun f1 c]] at hd
      rw [f1, f2]
      refine z2_wrap_undoes_geogoffset_inv a hp hx c ?_
      cases hq : a.inverse c with
      | error err =>
        unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw at hq
        simp only [hp.angular, if_true, hp.reverse, bind, Except.bind, pure, Except.pure] at hq
        cases hq
      | ok q =>
        have := hd q hq
        unfold Gen.projections.affine.Affine.inverse Gen.projections.affine.Affine.inverse_angular Gen.projections.affine.Affine.inverse_raw at hq
        simp only [hp.angular, if_true, hp.reverse, bind, Except.bind, pure, Except.pure] at hq
        cases hq
        simpa [Gen.projections.affine.finish_angular, hp.plain.geoc, hp.plain.no_over, Gen.projections.affine.apply_reverse,
          Gen.projections.affine.Coeffs.identity, one_lit, zero_lit] using this
  · have f1 : (fun p => stepPoint false p s) = g.forward := by funext p; simp only [stepPoint, hi, e]; rfl
    have f2 : (fun p => stepPoint true p s) = g.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
    rw [f1, f2]; exact any (z2_wrap_undoes_geoc g hp e0 e1 c hy)

/-- Without `+inv`, such a step gives the longitude back in `(-π, π)`. -/
theorem z2_wrap_angular_turn (s : PipeStep ℝ) (h : Z2WrapAngular s) (hi : s.inverted = false) (c : Coord ℝ) (hy : |c.y| ≤ π / 2) :
    Z2WrapUndoes (fun p => stepPoint false p s) (fun p => stepPoint true p s) Z2WrapRadTurn Z2WrapRad c := by
  have any {fwd bwd : Coord ℝ → Except TransformError (Coord ℝ)} (h : Z2WrapUndoes fwd bwd Z2WrapRadTurn Z2WrapRadAny c) :
      Z2WrapUndoes fwd bwd Z2WrapRadTurn Z2WrapRad c := z2_wrap_undoes_mono h (fun _ h => h) (fun _ _ h => ⟨h.1, trivial⟩)
  rcases h.2 with ⟨l, e, hp⟩ | ⟨a, e, hp, hx⟩ | ⟨g, e, hi, hp, e0, e1⟩
  · have f1 : (fun p => stepPoint false p s) = l.forward := by funext p; simp only [stepPoint, hi, e]; rfl
    have f2 : (fun p => stepPoint true p s) = l.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
    rw [f1, f2]; exact any (z2_wrap_undoes_longlat l hp c hy)
  · have f1 : (fun p => stepPoint false p s) = a.forward' := by funext p; simp only [stepPoint, hi, e]; rfl
    have f2 : (fun p => stepPoint true p s) = a.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
    rw [f1, f2]; exact any (z2_wrap_undoes_geogoffset a hp c hy)
  · have f1 : (fun p => stepPoint false p s) = g.forward := by funext p; simp only [stepPoint, hi, e]; rfl
    have f2 : (fun p => stepPoint true p s) = g.inverse := by funext p; simp only [stepPoint, hi, e]; rfl
    rw [f1, f2]; exact any (z2_wrap_undoes_geoc g hp e0 e1 c hy)

/-- Any number of them may stand in front of steps that are undone from radians. -/
theorem z2_wrap_path_angular (E : Z2WrapJoint) (l t : List (PipeStep ℝ)) (c : Coord ℝ) (hl : ∀ s ∈ l, Z2WrapAngular s) (hp : Z2WrapPoles l c)
    (ht : ∀ d, l.foldlM (stepPoint false) c = .ok d → Z2WrapPath E Z2WrapRad t d) : Z2WrapPath E Z2WrapRad (l ++ t) c := by
  induction l generalizing c with
  | nil => exact ht c rfl
  | cons s l ih =>
    refine ⟨Z2WrapRad, z2_wrap_angular_undoes s (hl s (by simp)) c hp.1 (fun d hd => (hp.2 d hd).1), fun d hd => ?_⟩
    refine ih d (fun s' hs' => hl s' (by simp [hs'])) (hp.2 d hd).2 (fun e he => ht e ?_)
    rw [List.foldlM_cons, hd]; exact he

/-- A pipeline as `build_pipeline` plans it, without stack. -/
structure Z2WrapPlanned (p : Pipeline ℝ) : Prop where
  forward : p.forward_plan = plan p.steps false
  inverse : p.inverse_plan = plan p.steps true
  stack : p.uses_stack = false

/-- `+step` of `s`, neither `+inv` nor omitted either way. -/
def z2_wrap_step (n : String) (s : Step ℝ) : PipeStep ℝ := ⟨n, false, false, false, s⟩

/-- `+step +inv` of `s`, not omitted either way. -/
def z2_wrap_step_inv (n : String) (s : Step ℝ) : PipeStep ℝ := ⟨n, true, false, false, s⟩

private theorem run_path (p : Pipeline ℝ) (h : Z2WrapPlanned p) (haff : ∀ s ∈ p.steps, Faithful s.inner)
    (no : ∀ s ∈ p.steps, s.omit_fwd = false ∧ s.omit_inv = false) (E R : Z2WrapJoint) (c e e' : Coord ℝ)
    (path : Z2WrapPath E R p.steps.toList c) (ok : p.forward c = .ok e) (he : E e e') : ∃ c', p.inverse e' = .ok c' ∧ R c c' := by
  have o : (ordered p.steps false).toList = p.steps.toList := by
    unfold ordered
    simp only [Bool.false_eq_true, if_false, Array.toList_filter]
    exact List.filter_eq_self.mpr fun s hs => by simp [(no s (by simpa using hs)).1]
  exact z2_wrap_pipeline p h.forward h.inverse h.stack haff (fun s hs => by rw [(no s hs).1, (no s hs).2]) E R c e e' (by rw [o]; exact path)
    ok he

/-- Any number of steps from radians to radians: from any longitude of the place that the forward gave, the inverse gives the point back, its
longitude whole turns away. -/
theorem z2_wrap_radians_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (hl : ∀ s ∈ p.steps, Z2WrapAngular s) (c e e' : Coord ℝ)
    (hp : Z2WrapPoles p.steps.toList c) (ok : p.forward c = .ok e) (he : Z2WrapRad e e') : ∃ c', p.inverse e' = .ok c' ∧ Z2WrapRad c c' := by
  refine run_path p h (fun s hs => z2_wrap_angular_faithful s (hl s hs)) (fun s hs => (hl s hs).1) Z2WrapRad Z2WrapRad c e e' ?_ ok he
  have := z2_wrap_path_angular Z2WrapRad p.steps.toList [] c (fun s hs => hl s (by simpa using hs)) hp (fun d _ c' h => h)
  simpa using this

/-- The kernel of a projection undoes itself at the point that enters the step, and that point is between the poles. -/
def Z2WrapKernelAt (f : Frame ℝ) (K : Kernel ℝ) (q : Coord ℝ) : Prop :=
  |q.y| ≤ π / 2 ∧ ∀ lam phi X Y, prepare_forward f q.x q.y = .ok (lam, phi) → K.forward lam phi = .ok (X, Y) → K.inverse X Y = .ok (lam, phi)

/-- What the frame of a projection is worth: plain, with a radius and units that have an inverse. -/
structure Z2WrapMetres (f : Frame ℝ) : Prop where
  plain : Z2WrapPlain f
  radius : f.earth.a' * f.earth.ra' = 1
  units : f.fr_meter * f.to_meter = 1

/-- `unitconvert` to radians from another unit, without time units, in the vertical frame by default; any `+lon_wrap`. -/
structure Z2WrapToRadians (u : UnitConvert ℝ) : Prop where
  xy : u.xy_factor ≠ 0
  z : u.z_factor ≠ 0
  t_in : u.t_in = none
  t_out : u.t_out = none
  right : u.right = .Radians
  left : u.left ≠ .Radians
  vertical : u.vfr_meter = 1
  origin : u.z0 = 0

private theorem projection_path (f : Frame ℝ) (K : Kernel ℝ) (h : Z2WrapMetres f) (n : String) (q : Coord ℝ) (hk : Z2WrapKernelAt f K q) :
    Z2WrapPath Eq Z2WrapRadTurn [z2_wrap_step n (Classic.new f K).toStep] q :=
  ⟨Eq, z2_wrap_undoes_projection f K h.plain h.radius h.units q hk.1 hk.2, fun _ _ _ h => h⟩

private theorem path_mono (E R S : Z2WrapJoint) (l : List (PipeStep ℝ)) (c : Coord ℝ) (h : Z2WrapPath E R l c) (hm : ∀ c', R c c' → S c c') :
    Z2WrapPath E S l c := by
  cases l with
  | nil => exact fun c' e => hm c' (h c' e)
  | cons s t =>
    obtain ⟨R', a, b⟩ := h
    exact ⟨R', z2_wrap_undoes_mono a hm (fun _ _ h => h), b⟩

/-- Degrees (or any unit) to radians with any `+lon_wrap`, any number of steps from radians to radians with theirs, then a projection: where its
kernel undoes itself, the inverse gives the point back, its longitude whole turns away, and by none when it was in the turn of `(-π, π)` and the first step after the units has no `+inv`. -/
theorem z2_wrap_to_projection_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (u : UnitConvert ℝ) (hu : Z2WrapToRadians u)
    (l : List (PipeStep ℝ)) (hl : ∀ s ∈ l, Z2WrapAngular s) (f : Frame ℝ) (K : Kernel ℝ) (hf : Z2WrapMetres f) (n1 n2 : String)
    (hS : p.steps.toList = z2_wrap_step n1 u.toStep :: (l ++ [z2_wrap_step n2 (Classic.new f K).toStep])) (c e : Coord ℝ)
    (hp : ∀ d, u.forward c = .ok d → Z2WrapPoles l d)
    (hk : ∀ d q, u.forward c = .ok d → l.foldlM (stepPoint false) d = .ok q → Z2WrapKernelAt f K q) (ok : p.forward c = .ok e) :
    ∃ k : ℤ, p.inverse e = .ok { c with x := c.x + 2 * π / u.xy_factor * k } ∧
      (|c.x * u.xy_factor| < π - 1.0e-12 → (∀ s ∈ l.head?, s.inverted = false) → k = 0) := by
  have mem : ∀ s ∈ p.steps, s = z2_wrap_step n1 u.toStep ∨ s ∈ l ∨ s = z2_wrap_step n2 (Classic.new f K).toStep := by
    intro s hs
    have : s ∈ p.steps.toList := by simpa using hs
    rw [hS] at this
    simpa using this
  have path (P : ℝ → Prop) (ht : ∀ d, u.forward c = .ok d → Z2WrapPath Eq (Z2WrapTurns (2 * π) P)
      (l ++ [z2_wrap_step n2 (Classic.new f K).toStep]) d) :
      Z2WrapPath Eq (Z2WrapTurns (2 * π / u.xy_factor) fun x => P (x * u.xy_factor)) p.steps.toList c := by
    rw [hS]
    exact ⟨_, z2_wrap_undoes_to_radians u hu.xy hu.z hu.t_in hu.t_out hu.right hu.vertical hu.origin hu.left P c, ht⟩
  have faith : ∀ s ∈ p.steps, Faithful s.inner := by
    intro s hs
    rcases mem s hs with rfl | h | rfl
    · exact UnitConvert.affine_faithful u
    · exact z2_wrap_angular_faithful s (hl s h)
    · exact no_affine fun _ => rfl
  have no : ∀ s ∈ p.steps, s.omit_fwd = false ∧ s.omit_inv = false := by
    intro s hs
    rcases mem s hs with rfl | h | rfl
    · exact ⟨rfl, rfl⟩
    · exact (hl s h).1
    · exact ⟨rfl, rfl⟩
  have last (d q : Coord ℝ) (hd : u.forward c = .ok d) (hq : l.foldlM (stepPoint false) d = .ok q) :
      Z2WrapPath Eq Z2WrapRadTurn [z2_wrap_step n2 (Classic.new f K).toStep] q := projection_path f K hf n2 q (hk d q hd hq)
  have rad (d : Coord ℝ) (hd : u.forward c = .ok d) : Z2WrapPath Eq Z2WrapRad (l ++ [z2_wrap_step n2 (Classic.new f K).toStep]) d :=
    z2_wrap_path_angular Eq l _ d hl (hp d hd) (fun q hq => path_mono _ _ _ _ _ (last d q hd hq) (z2_wrap_turn_accepted q))
  by_cases hi : ∀ s ∈ l.head?, s.inverted = false
  · have turn (d : Coord ℝ) (hd : u.forward c = .ok d) : Z2WrapPath Eq Z2WrapRadTurn (l ++ [z2_wrap_step n2 (Classic.new f K).toStep]) d := by
      have pol := hp d hd
      have tail := rad d hd
      cases l with
      | nil => exact last d d hd rfl
      | cons s t =>
        refine ⟨Z2WrapRad, z2_wrap_angular_turn s (hl s (by simp)) (hi s (by simp)) d pol.1, fun b hb => ?_⟩
        refine z2_wrap_path_angular Eq t _ b (fun s' hs' => hl s' (by simp [hs'])) (pol.2 b hb).2 (fun q hq => ?_)
        exact path_mono _ _ _ _ _ (last d q hd (by rw [List.foldlM_cons, hb]; exact hq)) (z2_wrap_turn_accepted q)
    obtain ⟨c', e1, ⟨k, rfl⟩, r⟩ := run_path p h faith no Eq _ c e e (path _ turn) ok rfl
    refine ⟨k, e1, fun hx _ => z2_wrap_zero_turns 0 (c.x * u.xy_factor) k (by simpa using hx) ?_⟩
    have hxy := hu.xy
    simp only at r
    rw [show (c.x + 2 * π / u.xy_factor * k) * u.xy_factor = c.x * u.xy_factor + 2 * π * k by field_simp] at r
    simpa using r
  · obtain ⟨c', e1, ⟨k, rfl⟩, -⟩ := run_path p h faith no Eq _ c e e (path _ rad) ok rfl
    exact ⟨k, e1, fun _ h => absurd h hi⟩

/-- The same behind an `axisswap`, the usual `+order=2,1` of a geographic CRS: in the order that the swap gives, the point comes back with its
longitude whole turns away. -/
theorem z2_wrap_swapped_to_projection_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (a : AxisSwap ℝ) (ha : a.Valid) (u : UnitConvert ℝ)
    (hu : Z2WrapToRadians u) (l : List (PipeStep ℝ)) (hl : ∀ s ∈ l, Z2WrapAngular s) (f : Frame ℝ) (K : Kernel ℝ) (hf : Z2WrapMetres f)
    (n0 n1 n2 : String) (hS : p.steps.toList = z2_wrap_step n0 a.toStep :: z2_wrap_step n1 u.toStep ::
      (l ++ [z2_wrap_step n2 (Classic.new f K).toStep])) (c e : Coord ℝ)
    (hp : ∀ d, u.forward (a.permute c false) = .ok d → Z2WrapPoles l d)
    (hk : ∀ d q, u.forward (a.permute c false) = .ok d → l.foldlM (stepPoint false) d = .ok q → Z2WrapKernelAt f K q)
    (ok : p.forward c = .ok e) :
    ∃ c', ∃ k : ℤ, p.inverse e = .ok c' ∧
      a.permute c' false = { a.permute c false with x := (a.permute c false).x + 2 * π / u.xy_factor * k } := by
  have mem : ∀ s ∈ p.steps, s = z2_wrap_step n0 a.toStep ∨ s = z2_wrap_step n1 u.toStep ∨ s ∈ l ∨
      s = z2_wrap_step n2 (Classic.new f K).toStep := by
    intro s hs
    have : s ∈ p.steps.toList := by simpa using hs
    rw [hS] at this
    simpa using this
  obtain ⟨c', e1, ⟨k, hk'⟩, -⟩ := run_path p h (by
      intro s hs
      rcases mem s hs with rfl | rfl | h | rfl
      · exact AxisSwap.affine_faithful a ha
      · exact UnitConvert.affine_faithful u
      · exact z2_wrap_angular_faithful s (hl s h)
      · exact no_affine fun _ => rfl) (by
      intro s hs
      rcases mem s hs with rfl | rfl | h | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (hl s h).1
      · exact ⟨rfl, rfl⟩) Eq (fun p q => Z2WrapTurns (2 * π / u.xy_factor) (fun _ => True) (a.permute p false) (a.permute q false)) c e e (by
      rw [hS]
      refine ⟨_, z2_wrap_undoes_axisswap a ha _ c, fun b hb => ?_⟩
      have hb : Except.ok (a.permute c false) = Except.ok b := hb
      cases hb
      refine ⟨Z2WrapRad, z2_wrap_undoes_mono (z2_wrap_undoes_to_radians u hu.xy hu.z hu.t_in hu.t_out hu.right hu.vertical hu.origin hu.left _ _)
        (fun _ h => ⟨h.1, trivial⟩) (fun _ _ h => h), fun d hd => ?_⟩
      exact z2_wrap_path_angular Eq l _ d hl (hp d hd) (fun q hq => path_mono _ _ _ _ _ (projection_path f K hf n2 q (hk d q hd hq))
        (z2_wrap_turn_accepted q))) ok rfl
  exact ⟨c', k, e1, hk'⟩

/-- From one projection to another through any number of steps with any `+lon_wrap`: the plane point comes back ITSELF, for the turns of the
longitude are lost in the first projection. -/
theorem z2_wrap_between_projections_pipeline (p : Pipeline ℝ) (h : Z2WrapPlanned p) (f g : Frame ℝ) (K L : Kernel ℝ) (hf : Z2WrapMetres f)
    (hg : Z2WrapMetres g) (l : List (PipeStep ℝ)) (hl : ∀ s ∈ l, Z2WrapAngular s) (n1 n2 : String)
    (hS : p.steps.toList = z2_wrap_step_inv n1 (Classic.new f K).toStep :: (l ++ [z2_wrap_step n2 (Classic.new g L).toStep])) (c e : Coord ℝ)
    (hK : ∀ lam phi, K.inverse ((f.to_meter * c.x - f.x0) * f.earth.ra') ((f.to_meter * c.y - f.y0) * f.earth.ra') = .ok (lam, phi) →
      |lam| < π - 1.0e-12 ∧ |phi| ≤ π / 2 ∧
        K.forward lam phi = .ok ((f.to_meter * c.x - f.x0) * f.earth.ra', (f.to_meter * c.y - f.y0) * f.earth.ra'))
    (hp : ∀ d, (Classic.new f K).inverse c = .ok d → Z2WrapPoles l d)
    (hL : ∀ d q, (Classic.new f K).inverse c = .ok d → l.foldlM (stepPoint false) d = .ok q → Z2WrapKernelAt g L q)
    (ok : p.forward c = .ok e) : p.inverse e = .ok c := by
  have mem : ∀ s ∈ p.steps, s = z2_wrap_step_inv n1 (Classic.new f K).toStep ∨ s ∈ l ∨ s = z2_wrap_step n2 (Classic.new g L).toStep := by
    intro s hs
    have : s ∈ p.steps.toList := by simpa using hs
    rw [hS] at this
    simpa using this
  obtain ⟨c', e1, rfl⟩ := run_path p h (by
      intro s hs
      rcases mem s hs with rfl | h | rfl
      · exact no_affine fun _ => rfl
      · exact z2_wrap_angular_faithful s (hl s h)
      · exact no_affine fun _ => rfl) (by
      intro s hs
      rcases mem s hs with rfl | h | rfl
      · exact ⟨rfl, rfl⟩
      · exact (hl s h).1
      · exact ⟨rfl, rfl⟩) Eq Eq c e e (by
      rw [hS]
      refine ⟨Z2WrapRad, z2_wrap_undoes_projection_inv f K hf.plain hf.radius hf.units c hK, fun d hd => ?_⟩
      exact z2_wrap_path_angular Eq l _ d hl (hp d hd) (fun q hq => path_mono _ _ _ _ _ (projection_path g L hg n2 q (hL d q hd hq))
        (z2_wrap_turn_accepted q))) ok rfl
  exact e1

end ProjModel
