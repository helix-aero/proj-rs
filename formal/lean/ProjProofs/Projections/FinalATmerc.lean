import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.Tmerc
import ProjModel.Gen.engine.s02
import ProjModel.Gen.tmerc.s01

/-! # Exact `tmerc` and `utm` off the central meridian: the mirror symmetry, from the parameters -/

namespace ProjModel.Gen.projections.FinalA

open Real LemmasB LotC
open ProjModel.Gen.tmerc

/-- The complex Clenshaw sum with real coefficients commutes with conjugation. -/
theorem clenshaw_conj (a : Array ℝ) (ξ η : ℝ) :
    clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (-Real.sinh (2 * η)) (Real.cosh (2 * η)) =
      ((clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).1,
        -(clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).2) := by
  have p := clenshaw_complex_eq a ξ η
  have m := clenshaw_complex_eq a ξ (-η)
  rw [show (2 : ℝ) * -η = -(2 * η) by ring, Real.sinh_neg, Real.cosh_neg] at m
  have c := congrArg (starRingEnd ℂ) p
  have e : (starRingEnd ℂ) (∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) *
        Complex.sin (2 * (k + 1) * (ξ + η * Complex.I))) =
      ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (ξ + ((-η : ℝ) : ℂ) * Complex.I)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.sin_conj]
    congr 2
    simp [map_ofNat]
  rw [e, ← m, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I] at c
  have c1 := congrArg Complex.re c
  have c2 := congrArg Complex.im c
  simp at c1 c2
  exact Prod.ext c1.symm (by simp only; linarith)

/-- The exact forward is odd in easting and even in northing with respect to the longitude, refusals included, wherever
the point is not one of the two singular points of the equator. -/
theorem fwd_unit_mirror (self : Tmerc ℝ) (lam phi : ℝ)
    (h0 : 0 < √(sin (Gen.projmath.auxlat_convert phi self.cbg) ^ 2 +
      (cos (Gen.projmath.auxlat_convert phi self.cbg) * cos lam) ^ 2)) :
    Tmerc.fwd_unit self (-lam) phi = (Tmerc.fwd_unit self lam phi).map (fun p => (-p.1, p.2)) := by
  set β := Gen.projmath.auxlat_convert phi self.cbg with hβ
  set cn' := Complex.arg ⟨cos β * cos lam, sin β⟩ with hn
  set t := sin lam * cos β * (1 / √(sin β ^ 2 + (cos β * cos lam) ^ 2)) with ht
  set d := clenshaw_complex self.gtu (sin (2 * cn')) (cos (2 * cn')) (Real.sinh (2 * arsinh t))
    (Real.cosh (2 * arsinh t)) with hd
  have n : cn' = Complex.arg ⟨cos β * cos (-lam), sin β⟩ := by rw [cos_neg]
  have t' : -t = sin (-lam) * cos β * (1 / √(sin β ^ 2 + (cos β * cos (-lam)) ^ 2)) := by
    rw [ht, cos_neg, sin_neg]; ring
  have h0' : 0 < √(sin β ^ 2 + (cos β * cos (-lam)) ^ 2) := by rwa [cos_neg]
  have d' : (d.1, -d.2) = clenshaw_complex self.gtu (sin (2 * cn')) (cos (2 * cn')) (Real.sinh (2 * arsinh (-t)))
      (Real.cosh (2 * arsinh (-t))) := by
    rw [arsinh_neg, mul_neg, Real.sinh_neg, Real.cosh_neg, clenshaw_conj, ← hd]
  rw [Tmerc.forward_eq self lam phi β cn' t hβ hn ht h0 d hd,
    Tmerc.forward_eq self (-lam) phi β cn' (-t) hβ n t' h0' _ d']
  have a : Gen.fmath.asinh (-t) + -d.2 = -(Gen.fmath.asinh t + d.2) := by
    have o : Gen.fmath.asinh (-t) = -Gen.fmath.asinh t := by
      unfold Gen.fmath.asinh
      num_goal
      simp only [abs_neg, neg_mul_neg, arsinh_neg]
      split_ifs <;> ring
    rw [o]; ring
  simp only [a, abs_neg]
  split
  · simp only [Except.map, mul_neg]
  · rfl

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The exact transverse Mercator step of a frame: two points mirrored about the central meridian have eastings mirrored
about the false easting and the same northing. -/
theorem classic_tmerc_mirror (f : Gen.engine.Frame ℝ) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (x' : ℝ) (hx : |c.x| ≤ π) (hx' : |x'| ≤ π) (hy : |c.y| ≤ π / 2)
    (hm : lamOf f x' = -lamOf f c.x) (hc : cos (lamOf f c.x) ≠ 0)
    (ok : (Gen.engine.classic_tmerc f).forward c = .ok d) :
    (Gen.engine.classic_tmerc f).forward { c with x := x' } = .ok { d with x := 2 * (f.fr_meter * f.x0) - d.x } := by
  set T := Tmerc.from_radians f.earth (0.0 : ℝ) f.phi0 f.k0 (0.0 : ℝ) (0.0 : ℝ) with hT
  have h0 : 0 < √(sin (Gen.projmath.auxlat_convert c.y T.cbg) ^ 2 +
      (cos (Gen.projmath.auxlat_convert c.y T.cbg) * cos (lamOf f c.x)) ^ 2) := by
    set β := Gen.projmath.auxlat_convert c.y T.cbg
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) fun h => ?_)
    have a : sin β ^ 2 = 0 := by nlinarith [sq_nonneg (sin β), sq_nonneg (cos β * cos (lamOf f c.x))]
    have b : (cos β * cos (lamOf f c.x)) ^ 2 = 0 := by linarith
    have cb : cos β ^ 2 = 1 := by have := sin_sq_add_cos_sq β; linarith
    rw [mul_pow, cb, one_mul] at b
    exact hc (pow_eq_zero_iff two_ne_zero |>.mp b)
  have mir := fwd_unit_mirror T (lamOf f c.x) c.y h0
  rw [← hm] at mir
  have fw : ∀ z, (Gen.engine.classic_tmerc f).forward z =
      Gen.engine.Classic.forward ⟨f, Tmerc.toKernel T, none⟩ z := fun _ => rfl
  have P : ∀ lon : ℝ, |lon| ≤ π → Gen.engine.prepare_forward f lon c.y = .ok (lamOf f lon, c.y) :=
    fun lon h => Gen.engine.prepare_forward_ok f lon c.y hr hg h hy
  rw [fw] at ok ⊢
  unfold Gen.engine.Classic.forward at ok ⊢
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, P c.x hx, P x' hx', bind, Except.bind, pure,
    Except.pure] at ok ⊢
  have K : ∀ l, (Tmerc.toKernel T).forward l c.y = Tmerc.Kernel_forward T l c.y := fun _ => rfl
  simp only [K, Tmerc.Kernel_forward] at ok ⊢
  rw [mir]
  cases hF : Tmerc.fwd_unit T (lamOf f c.x) c.y with
  | error e => rw [hF] at ok; cases ok
  | ok q =>
    rw [hF] at ok
    simp only [Except.map, Except.mapError] at ok ⊢
    cases ok
    simp only [num_mul, num_add, Except.ok.injEq, Gen.engine.Coord.mk.injEq, and_true]
    ring

/-- `+proj=utm` with the exact algorithm: for some central meridian `lam0`, two points mirrored about it (away from 90
degrees from it) have eastings that add to 1 000 000 m and the same northing and height. -/
theorem utm_mirror_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_utm params f = .ok st)
    (ha : Gen.engine.tmerc_algo (α := ℝ) params = .ok .Exact) (hg : f.geoc = false) :
    ∃ lam0 : ℝ, ∀ (c d : Gen.engine.Coord ℝ) (x' : ℝ), |c.x| ≤ π → |x'| ≤ π → |c.y| ≤ π / 2 →
      lamOf { f with lam0 := lam0 } x' = -lamOf { f with lam0 := lam0 } c.x →
      cos (lamOf { f with lam0 := lam0 } c.x) ≠ 0 → st.forward c = .ok d →
      st.forward { c with x := x' } = .ok { d with x := f.fr_meter * 1000000 - d.x } := by
  obtain ⟨-, -, -, -, -, -, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have z : (0.0 : ℝ) = 0 := by norm_num
  have built : ∃ lam0 y0 : ℝ, st = Gen.engine.classic_tmerc
      { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } := by
    unfold Gen.engine.build_utm at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
    repeat' split at hb
    all_goals first
      | (cases hb; done)
      | (cases hb; exact ⟨_, _, by rw [z]⟩)
  obtain ⟨lam0, y0, rfl⟩ := built
  refine ⟨lam0, fun c d x' hx hx' hy hm hc ok => ?_⟩
  have r := classic_tmerc_mirror { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 }
    hr hg c d x' hx hx' hy hm hc ok
  rw [r]
  have e : (2 : ℝ) * (f.fr_meter * 500000.0) = f.fr_meter * 1000000 := by norm_num; ring
  simp only [e]

end ProjModel.Gen.projections.FinalA
