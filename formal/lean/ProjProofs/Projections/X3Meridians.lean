import ProjProofs.LemmasB
import ProjModel.Gen.projections.aeqd.s01
import ProjModel.Gen.projections.bonne.s01
import ProjModel.Gen.projections.cass.s01
import ProjModel.Gen.projections.eqc.s01
import ProjModel.Gen.projections.eqc.s02
import ProjModel.Gen.projections.eqdc.s01
import ProjModel.Gen.projections.eqdc.s02
import ProjModel.Gen.projections.more.s01
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projections.sphere2.s02

/-! # Meridians drawn as straight lines at their true length -/

namespace ProjModel.X3Meridians

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-- What the program takes for the arc of meridian from the equator to `phi`: the series on the ellipsoid, the latitude on
the sphere, where no series is stored. -/
def stored (m : Option (Gen.projmath.Meridian ℝ)) (phi : ℝ) : ℝ := match m with | some s => s.forward phi | none => phi

/-- `arc` is the arc of meridian of the ellipsoid, up to `k |phi|` half-axes. `meridian_arc` of `Core/MeridianArc.lean`
proves it with `k = 1900 n⁷` for the series and the third flattening `n` up to `1/100`; on the sphere it holds with
`arc phi = phi` and `k = 0`. -/
def Follows (m : Option (Gen.projmath.Meridian ℝ)) (arc : ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ phi, |stored m phi - arc phi| ≤ k * |phi|

def gap (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The meridian `lam` is drawn as a straight line, in one sense, from the start `P` and in the direction `u`, and the
distance on the map between two of its places is the arc of meridian between them, up to `k (|phi| + |phi'|)`. -/
def TrueMeridian (arc : ℝ → ℝ) (k : ℝ) (draw : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ)) (lam : ℝ)
    (lats : Set ℝ) : Prop :=
  ∃ (P u : ℝ × ℝ) (s : ℝ → ℝ), u.1 ^ 2 + u.2 ^ 2 = 1 ∧
    (∀ phi ∈ lats, draw lam phi = .ok (P.1 + s phi * u.1, P.2 + s phi * u.2)) ∧
    ∀ phi ∈ lats, ∀ phi' ∈ lats, |s phi - s phi' - (arc phi - arc phi')| ≤ k * (|phi| + |phi'|) ∧
      |gap (P.1 + s phi * u.1, P.2 + s phi * u.2) (P.1 + s phi' * u.1, P.2 + s phi' * u.2) - (|arc phi - arc phi'|)| ≤
        k * (|phi| + |phi'|)

theorem x3_l_line {m : Option (Gen.projmath.Meridian ℝ)} {arc : ℝ → ℝ} {k : ℝ} (hm : Follows m arc k)
    {draw : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ)} {lam : ℝ} {lats : Set ℝ} (P u : ℝ × ℝ)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hd : ∀ phi ∈ lats, draw lam phi = .ok (P.1 + stored m phi * u.1, P.2 + stored m phi * u.2)) :
    TrueMeridian arc k draw lam lats := by
  refine ⟨P, u, stored m, hu, hd, fun phi _ phi' _ => ?_⟩
  have a := hm phi
  have b := hm phi'
  have e : |stored m phi - stored m phi' - (arc phi - arc phi')| ≤ k * (|phi| + |phi'|) := by
    rw [show stored m phi - stored m phi' - (arc phi - arc phi') =
      (stored m phi - arc phi) - (stored m phi' - arc phi') by ring]
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨e, ?_⟩
  have g : gap (P.1 + stored m phi * u.1, P.2 + stored m phi * u.2) (P.1 + stored m phi' * u.1, P.2 + stored m phi' * u.2) =
      |stored m phi - stored m phi'| := by
    unfold gap
    rw [← sqrt_sq_eq_abs]
    congr 1
    linear_combination (stored m phi - stored m phi') ^ 2 * hu
  rw [g]
  exact (abs_abs_sub_abs_le _ _).trans e

/-- `eqdc`, ellipsoid and sphere: every meridian. -/
theorem x3_eqdc_meridians (o : eqdc.Eqdc ℝ) (arc : ℝ → ℝ) (k : ℝ) (hm : Follows o.meridian arc k) (lam : ℝ) :
    TrueMeridian arc k o.forward lam Set.univ := by
  refine x3_l_line hm (o.c * sin (lam * o.n), o.rho0 - o.c * cos (lam * o.n)) (-sin (lam * o.n), cos (lam * o.n))
    (by simp only; linear_combination sin_sq_add_cos_sq (lam * o.n)) (fun phi _ => ?_)
  unfold eqdc.Eqdc.forward stored
  cases hc : o.meridian <;> simp only <;> num_goal <;> simp only [Except.ok.injEq, Prod.mk.injEq] <;>
    constructor <;> ring

/-- `eqc`, ellipsoid and sphere: every meridian. -/
theorem x3_eqc_meridians (o : eqc.Eqc ℝ) (arc : ℝ → ℝ) (k : ℝ) (hm : Follows o.meridian arc k) (lam : ℝ) :
    TrueMeridian arc k o.forward lam Set.univ := by
  refine x3_l_line hm (o.rc * lam, -(match o.meridian with | some _ => o.origin | none => o.phi0)) (0, 1)
    (by norm_num) (fun phi _ => ?_)
  unfold eqc.Eqc.forward stored
  cases hc : o.meridian <;> simp only [Except.ok.injEq, Prod.mk.injEq] <;> constructor <;> ring

/-- `poly`, ellipsoid and sphere: the central meridian. Left out: `1e-10` radian around the equator. -/
theorem x3_poly_meridian (o : more.Poly ℝ) (arc : ℝ → ℝ) (k : ℝ) (hm : Follows o.meridian arc k) :
    TrueMeridian arc k o.forward 0 {phi | 1.0e-10 < |phi|} := by
  refine x3_l_line hm (0, -(match o.meridian with | some _ => o.ml0 | none => o.phi0)) (0, 1)
    (by norm_num) (fun phi hp => ?_)
  have hp' : ¬ |phi| ≤ 1.0e-10 := not_le.mpr hp
  unfold more.Poly.forward stored
  cases hc : o.meridian <;> simp only <;> num_goal <;>
    simp only [hp', ite_false, zero_mul, sin_zero, cos_zero, Except.ok.injEq, Prod.mk.injEq] <;>
    constructor <;> ring

/-- `sinu` on the ellipsoid: the central meridian. -/
theorem x3_sinu_meridian (o : sphere2.GnSinu ℝ) (es : ℝ) (m : Gen.projmath.Meridian ℝ) (ho : o.kind = .Ellipsoid es m)
    (arc : ℝ → ℝ) (k : ℝ) (hm : Follows (some m) arc k) : TrueMeridian arc k o.forward 0 Set.univ := by
  refine x3_l_line hm (0, 0) (0, 1) (by norm_num) (fun phi _ => ?_)
  unfold sphere2.GnSinu.forward stored
  simp only [ho]
  num_goal
  simp only [Except.ok.injEq, Prod.mk.injEq]
  constructor <;> ring

/-- `bonne`, ellipsoid and sphere: the central meridian, but for places at `1e-10` or less from the centre of the arcs. -/
theorem x3_bonne_meridian (o : bonne.Bonne ℝ) (arc : ℝ → ℝ) (k : ℝ) (hm : Follows o.meridian arc k) :
    TrueMeridian arc k o.forward 0 {phi | 1.0e-10 <
      |o.am1 + (match o.meridian with | some _ => o.m1 | none => o.phi1) - stored o.meridian phi|} := by
  refine x3_l_line hm (0, -(match o.meridian with | some _ => o.m1 | none => o.phi1)) (0, 1)
    (by norm_num) (fun phi hp => ?_)
  have hp' := not_le.mpr (Set.mem_ofPred_eq ▸ hp)
  unfold bonne.Bonne.forward
  unfold stored at hp' ⊢
  cases hc : o.meridian <;> simp only [hc] at hp' ⊢ <;> num_goal <;>
    simp only [bonne.EPS10, hp', ite_false, mul_zero, zero_mul, zero_div, sin_zero, cos_zero, Except.ok.injEq,
      Prod.mk.injEq, Option.isSome_some, Option.isSome_none, ite_self] <;>
    constructor <;> ring

/-- `cass` on the ellipsoid, without `+hyperbolic`: the central meridian. -/
theorem x3_cass_meridian (o : cass.Cass ℝ) (m : Gen.projmath.Meridian ℝ) (hme : o.meridian = some m)
    (hh : o.hyperbolic = false) (arc : ℝ → ℝ) (k : ℝ) (hm : Follows (some m) arc k) :
    TrueMeridian arc k o.forward 0 Set.univ := by
  refine x3_l_line hm (0, -o.m0) (0, 1) (by norm_num) (fun phi _ => ?_)
  unfold cass.Cass.forward cass.Cass.forward_ellipsoid stored
  simp only [hme, hh, Option.isNone_some, Option.getD_some, Bool.false_eq_true, ite_false, Id.run]
  num_goal
  simp only [zero_mul, mul_zero, Except.ok.injEq, Prod.mk.injEq]
  constructor <;> ring

/-- `aeqd` around a pole of the ellipsoid: a place is drawn in the direction of its meridian, at its true distance from
the pole up to `k (|phi| + π / 2)`. -/
theorem x3_aeqd_from_the_pole (o : aeqd.Aeqd ℝ) (m : Gen.projmath.Meridian ℝ) (hme : o.meridian = some m)
    (hg : o.guam = false) (hge : o.geodesic = none) (arc : ℝ → ℝ) (k : ℝ) (hm : Follows (some m) arc k)
    (pole : ℝ) (hp : (o.mode = .North ∧ pole = π / 2) ∨ (o.mode = .South ∧ pole = -(π / 2)))
    (hmp : o.mp = m.forward pole) (lam phi : ℝ) : ∃ d : ℝ, 0 ≤ d ∧
      o.forward lam phi = .ok (d * sin lam, d * if o.mode = .North then -cos lam else cos lam) ∧
      |d - (|arc pole - arc phi|)| ≤ k * (|phi| + π / 2) := by
  have hpole : |pole| = π / 2 := by
    rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [h, abs_neg] <;> exact abs_of_pos (by positivity)
  refine ⟨|o.mp - m.forward phi|, abs_nonneg _, ?_, ?_⟩
  · unfold aeqd.Aeqd.forward
    simp only [hge, hg, hme, Bool.false_eq_true, ite_false, Option.isNone_some, Option.getD_some]
    num_goal
    split <;> rfl
  · have a := hm phi
    have b := hm pole
    rw [hpole] at b
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [hmp, show m.forward pole - m.forward phi - (arc pole - arc phi) =
      (stored (some m) pole - arc pole) - (stored (some m) phi - arc phi) by unfold stored; ring]
    exact (abs_sub _ _).trans (by linarith)

end

end ProjModel.X3Meridians
