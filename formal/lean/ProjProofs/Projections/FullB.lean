import ProjProofs.Core.Infinite
import ProjProofs.Projections.Aea
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjModel.Gen.projections.aea.s02

/-! # `+proj=aea` on a sphere: what `build` stores -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullB

open Real LemmasB LotC ProjModel.Gen.projections.aea

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame built from parameters without `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_full (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f (lamOf f c.x) c.y =
      (if f.over = true then lamOf f c.x + f.from_greenwich + f.lam0
        else Gen.angle.adjlon (lamOf f c.x + f.from_greenwich + f.lam0), c.y) := by
    unfold Gen.engine.finish_angular
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  change Gen.engine.Classic.forward ⟨f, K, none⟩ c = .ok d at ok
  show Gen.engine.Classic.inverse ⟨f, K, none⟩ d = _
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : K.forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    have hI := hk x y hF (cancel x f.x0).symm (cancel y f.y0).symm
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', cancel, hI, hg, num_add, bind, Except.bind, pure, Except.pure]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    obtain ⟨X, Y, z, t⟩ := c
    simp only at b1 hz ⊢
    cases ho : f.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true,
      ite_false] at b1 ⊢ <;> simp only [b1, hz]

/-- What a sphere and an ellipsoid of a built frame satisfy. -/
private theorem frame_facts (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) :
    0 < f.k0 ∧ |f.phi0| ≤ π / 2 ∧ 0 ≤ f.earth.e ∧ f.earth.e < 1 ∧ f.earth.es = f.earth.e * f.earth.e := by
  obtain ⟨v, hk, hp, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  exact ⟨hk, hp, v.e0, v.e1, by rw [v.es, sq]⟩

/-- The cone constant: the mean of the sines of two distinct standard parallels, the sine of a single one. -/
noncomputable def coneN (p1 p2 : ℝ) : ℝ := if 1.0e-10 ≤ |p1 - p2| then 0.5 * (sin p1 + sin p2) else sin p1

theorem coneN_le (p1 p2 : ℝ) : |coneN p1 p2| ≤ 1 := by
  unfold coneN
  split
  · rw [show (0.5 : ℝ) = 1 / 2 by norm_num, abs_le]
    constructor <;> linarith [neg_one_le_sin p1, neg_one_le_sin p2, sin_le_one p1, sin_le_one p2]
  · exact abs_sin_le_one _

theorem aea_build_sphere (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : aea.build params f false = .ok st) (hes : f.earth.es = 0) :
    ∃ (a1 a2 : Option ℝ) (o : Aea ℝ), Gen.engine.Params.radians params "lat_1" = .ok a1 ∧
      Gen.engine.Params.radians params "lat_2" = .ok a2 ∧ st = Gen.engine.classic_step f (Aea.toKernel o) ∧
      o.ellips = false ∧ o.cone_n = coneN (a1.getD 0.0) (a2.getD 0.0) ∧ o.cone_n ≠ 0 ∧ o.n2 = o.cone_n + o.cone_n ∧
      o.dd = 1 / o.cone_n ∧ o.c = cos (a1.getD 0.0) * cos (a1.getD 0.0) + o.n2 * sin (a1.getD 0.0) := by
  unfold aea.build at hb
  simp only [Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hb
  cases h1 : Gen.engine.Params.radians (α := ℝ) params "lat_1" with
  | error e => simp only [h1] at hb; cases hb
  | ok a1 =>
  cases h2 : Gen.engine.Params.radians (α := ℝ) params "lat_2" with
  | error e => simp only [h1, h2] at hb; cases hb
  | ok a2 =>
  simp only [h1, h2, Gen.ellipsoid.Ellipsoid.es', hes, show (0.0 : ℝ) = 0 by norm_num, gt_iff_lt, lt_irrefl,
    decide_false, Bool.false_eq_true, ite_false] at hb
  refine ⟨a1, a2, ?_⟩
  unfold coneN
  simp only [show (0.0 : ℝ) = 0 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num,
    show (1.0e-10 : ℝ) = 1e-10 by norm_num]
  generalize a1.getD (0 : ℝ) = p1 at hb ⊢
  generalize a2.getD (0 : ℝ) = p2 at hb ⊢
  num_at hb
  simp only [aea.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, show (0.0 : ℝ) = 0 by norm_num,
    show (1.0 : ℝ) = 1 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num, decide_eq_true_eq, ge_iff_le] at hb
  split at hb
  · cases hb
  split at hb
  · cases hb
  split at hb
  · cases hb
  by_cases hs : (1e-10 : ℝ) ≤ |p1 - p2|
  · simp only [hs, ite_true] at hb ⊢
    split at hb
    · cases hb
    rename_i hn
    split at hb
    · cases hb
    cases hb
    exact ⟨_, trivial, trivial, rfl, rfl, rfl, hn, rfl, rfl, rfl⟩
  · simp only [hs, ite_false] at hb ⊢
    split at hb
    · cases hb
    rename_i hn
    split at hb
    · cases hb
    cases hb
    exact ⟨_, trivial, trivial, rfl, rfl, rfl, hn, rfl, rfl, rfl⟩

/-- `+proj=aea` on a sphere, from the parameters to the coordinates and back, away from the apex of the cone. -/
theorem aea_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : aea.build params f false = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (a1 a2 : Option ℝ)
    (h1 : Gen.engine.Params.radians params "lat_1" = .ok a1) (h2 : Gen.engine.Params.radians params "lat_2" = .ok a2)
    (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2) (hl : |lamOf f c.x| < π)
    (apex : cos (a1.getD 0.0) * cos (a1.getD 0.0) + 2 * coneN (a1.getD 0.0) (a2.getD 0.0) * sin (a1.getD 0.0) -
      2 * coneN (a1.getD 0.0) (a2.getD 0.0) * sin c.y ≠ 0)
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨b1, b2, o, e1, e2, rfl, he, hn, n0, hn2, hd, hc⟩ := aea_build_sphere params f st hb hes
  rw [h1] at e1; rw [h2] at e2
  cases e1; cases e2
  refine classic_full params f hf hg _ c d c.y hx hy ok fun x y hF _ _ => ?_
  have small : |lamOf f c.x * o.cone_n| < π := by
    rw [abs_mul, hn]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (coneN_le _ _)) hl
  obtain ⟨l, u⟩ := abs_lt.mp small
  refine Aea.sphere_round_trip o ⟨n0, hd, fun _ => hn2⟩ he _ _ x y l u.le hy ?_ hF
  rw [hc, hn2, hn, ← two_mul]
  exact apex

end ProjModel.Gen.projections.FullB
