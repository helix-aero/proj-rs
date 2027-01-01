import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.Tmerc
import ProjProofs.Core.TmercMeridian
import ProjModel.Gen.engine.s02
import ProjModel.Gen.tmerc.s01

/-! # Exact `utm` off the central meridian: north and south of the equator -/

namespace ProjModel.Gen.projections.FinalA

open Real LemmasB LotC
open ProjModel.Gen.tmerc ProjModel.Gen.projmath

/-- The complex Clenshaw sum at `-ξ + ηi`: the real part changes sign. -/
theorem clenshaw_neg_re (a : Array ℝ) (ξ η : ℝ) :
    clenshaw_complex a (-sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η)) =
      (-(clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).1,
        (clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).2) := by
  have p := clenshaw_complex_eq a ξ η
  have m := clenshaw_complex_eq a (-ξ) η
  rw [show (2 : ℝ) * -ξ = -(2 * ξ) by ring, sin_neg, cos_neg] at m
  have c := congrArg (starRingEnd ℂ) p
  have e : (starRingEnd ℂ) (∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) *
        Complex.sin (2 * (k + 1) * (ξ + η * Complex.I))) =
      -∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (((-ξ : ℝ) : ℂ) + η * Complex.I)) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.sin_conj, ← mul_neg, ← Complex.sin_neg]
    congr 2
    simp [map_ofNat]
    ring
  rw [e, ← m, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I] at c
  have c1 := congrArg Complex.re c
  have c2 := congrArg Complex.im c
  simp at c1 c2
  exact Prod.ext (by simp only; linarith) (by simp only; linarith)

/-- The exact forward, `phi -> -phi`: same easting, northing mirrored about `zb`, refusals included, within 90 degrees
of the central meridian, for a conformal series gentle enough (every `|n| <= 1/100`). -/
theorem fwd_unit_south (self : Tmerc ℝ) (g : Gentle self.cbg) (lam phi : ℝ) (hp : |phi| < π / 2)
    (hl : 0 < cos lam) :
    Tmerc.fwd_unit self lam (-phi) = (Tmerc.fwd_unit self lam phi).map (fun p => (p.1, 2 * self.zb - p.2)) := by
  set β := Gen.projmath.auxlat_convert phi self.cbg with hβ
  have bβ : |β| < π / 2 := g.inside hp
  have cβ : 0 < cos β := cos_pos' bβ
  have hre : 0 < cos β * cos lam := mul_pos cβ hl
  have h0 : 0 < √(sin β ^ 2 + (cos β * cos lam) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set cn' := Complex.arg ⟨cos β * cos lam, sin β⟩ with hn
  set t := sin lam * cos β * (1 / √(sin β ^ 2 + (cos β * cos lam) ^ 2)) with ht
  set d := clenshaw_complex self.gtu (sin (2 * cn')) (cos (2 * cn')) (Real.sinh (2 * arsinh t))
    (Real.cosh (2 * arsinh t)) with hd
  have hβ' : -β = Gen.projmath.auxlat_convert (-phi) self.cbg := by rw [auxlat_odd _ _ g.fuel, hβ]
  have n' : -cn' = Complex.arg ⟨cos (-β) * cos lam, sin (-β)⟩ := by
    have e : (⟨cos (-β) * cos lam, sin (-β)⟩ : ℂ) = (starRingEnd ℂ) ⟨cos β * cos lam, sin β⟩ := by
      apply Complex.ext <;> simp
    have ne : Complex.arg ⟨cos β * cos lam, sin β⟩ ≠ π := by
      intro h
      have := (Complex.arg_eq_pi_iff.mp h).1
      exact absurd this (not_lt.mpr hre.le)
    rw [e, Complex.arg_conj, if_neg ne, ← hn]
  have t' : t = sin lam * cos (-β) * (1 / √(sin (-β) ^ 2 + (cos (-β) * cos lam) ^ 2)) := by
    rw [ht, cos_neg, sin_neg, neg_sq]
  have h0' : 0 < √(sin (-β) ^ 2 + (cos (-β) * cos lam) ^ 2) := by rwa [cos_neg, sin_neg, neg_sq]
  have d' : (-d.1, d.2) = clenshaw_complex self.gtu (sin (2 * -cn')) (cos (2 * -cn')) (Real.sinh (2 * arsinh t))
      (Real.cosh (2 * arsinh t)) := by
    rw [mul_neg, sin_neg, cos_neg, clenshaw_neg_re, ← hd]
  rw [Tmerc.forward_eq self lam phi β cn' t hβ hn ht h0 d hd,
    Tmerc.forward_eq self lam (-phi) (-β) (-cn') t hβ' n' t' h0' _ d']
  simp only
  split
  · simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, true_and]; ring
  · rfl

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
private noncomputable def lamS (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- `+proj=utm` with the exact algorithm, `|n| <= 1/100`: for some `lam0` and `y0`, opposite latitudes have the same
easting and northings mirrored about `y0`. -/
theorem utm_south_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_utm params f = .ok st)
    (ha : Gen.engine.tmerc_algo (α := ℝ) params = .ok .Exact) (hg : f.geoc = false) (hn : |f.earth.n'| ≤ 1 / 100) :
    ∃ lam0 y0 : ℝ, ∀ c d : Gen.engine.Coord ℝ, |c.x| ≤ π → |c.y| < π / 2 →
      0 < cos (if f.over then c.x - f.from_greenwich - lam0 else Gen.angle.adjlon (c.x - f.from_greenwich - lam0)) →
      st.forward c = .ok d →
      st.forward { c with y := -c.y } = .ok { d with y := 2 * (f.fr_meter * y0) - d.y } := by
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
  refine ⟨lam0, y0, fun c d hx hy hl ok => ?_⟩
  set F : Gen.engine.Frame ℝ := { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } with hF'
  set T := Tmerc.from_radians F.earth (0.0 : ℝ) F.phi0 F.k0 (0.0 : ℝ) (0.0 : ℝ) with hT
  have g1 : Gentle T.cbg := gentle_phi_to_chi hn
  have g3 : Gentle T.gtu := gentle_chi_to_mu hn
  have zb : T.zb = 0 := by
    have e : T.zb = -(F.k0 * Gen.projmath.rectifying_radius F.earth.n') *
        Gen.projmath.auxlat_convert (Gen.projmath.auxlat_convert F.phi0 T.cbg) T.gtu := rfl
    have p0 : F.phi0 = 0 := rfl
    rw [e, p0, auxlat_equator _ g1.fuel, auxlat_equator _ g3.fuel, mul_zero]
  have mir := fwd_unit_south T g1 (lamS F c.x) c.y hy hl
  have fw : ∀ w, (Gen.engine.classic_tmerc F).forward w =
      Gen.engine.Classic.forward ⟨F, Tmerc.toKernel T, none⟩ w := fun _ => rfl
  have P : ∀ lat : ℝ, |lat| ≤ π / 2 → Gen.engine.prepare_forward F c.x lat = .ok (lamS F c.x, lat) :=
    fun lat h => Gen.engine.prepare_forward_ok F c.x lat hr hg hx h
  have hy' : |-c.y| ≤ π / 2 := by rw [abs_neg]; exact hy.le
  rw [fw] at ok ⊢
  unfold Gen.engine.Classic.forward at ok ⊢
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, P c.y hy.le, P (-c.y) hy', bind, Except.bind, pure,
    Except.pure] at ok ⊢
  have K : ∀ l p, (Tmerc.toKernel T).forward l p = Tmerc.Kernel_forward T l p := fun _ _ => rfl
  simp only [K, Tmerc.Kernel_forward] at ok ⊢
  rw [mir]
  cases hF : Tmerc.fwd_unit T (lamS F c.x) c.y with
  | error e => rw [hF] at ok; cases ok
  | ok q =>
    rw [hF] at ok
    simp only [Except.map, Except.mapError] at ok ⊢
    cases ok
    simp only [num_mul, num_add, Except.ok.injEq, Gen.engine.Coord.mk.injEq, and_true, true_and, zb, hF']
    ring

end ProjModel.Gen.projections.FinalA
