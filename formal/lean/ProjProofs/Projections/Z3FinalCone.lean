import ProjProofs.Core.Infinite
import ProjProofs.Projections.Aea
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjModel.Gen.projections.aea.s02
import ProjProofs.Projections.FullB
import ProjProofs.Core.Lcc
import ProjProofs.Core.Merc
import ProjModel.Gen.engine.s02
import ProjModel.Gen.lcc.s01
import ProjModel.Gen.merc.s01
import ProjProofs.Projections.FullC
import ProjProofs.Projections.Z3Kernel

/-! # `aea` and `lcc`, there and back

Each from its parameters: any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`, no `+geoc`. `Z3Comes` says what comes back, for every
longitude up to 10 rad, the edge of its turn included. -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

section

open Real LemmasB LotC ProjModel.Gen.projections.aea
open ProjModel.Gen.projections.FullB

/-- `+proj=aea` on a sphere, from the parameters to the coordinates and back, away from the apex of the cone. -/
theorem z3_aea_sphere (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : aea.build params f false = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) (a1 a2 : Option ℝ)
    (h1 : Gen.engine.Params.radians params "lat_1" = .ok a1) (h2 : Gen.engine.Params.radians params "lat_2" = .ok a2)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hl : |z3_lam f c.x| < π)
    (apex : cos (a1.getD 0.0) * cos (a1.getD 0.0) + 2 * coneN (a1.getD 0.0) (a2.getD 0.0) * sin (a1.getD 0.0) -
      2 * coneN (a1.getD 0.0) (a2.getD 0.0) * sin c.y ≠ 0)
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨b1, b2, o, e1, e2, rfl, he, hn, n0, hn2, hd, hc⟩ := aea_build_sphere params f st hb hes
  rw [h1] at e1; rw [h2] at e2
  cases e1; cases e2
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  have small : |z3_lam f c.x * o.cone_n| < π := by
    rw [abs_mul, hn]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (coneN_le _ _)) hl
  obtain ⟨l, u⟩ := abs_lt.mp small
  refine Aea.sphere_round_trip o ⟨n0, hd, fun _ => hn2⟩ he _ _ x y l u.le hy ?_ hF
  rw [hc, hn2, hn, ← two_mul]
  exact apex

end

section

open Real LemmasB LotC
open ProjModel.Gen.lcc ProjModel.Gen.merc
open ProjModel.Gen.projections.FullC

/-- `+proj=lcc` on a sphere, from the parameters to the coordinates and back, `L` being the cone built. -/
theorem z3_lcc_sphere (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_lcc params f = .ok st)
    (hes : f.earth.e = 0) (hg : f.geoc = false) :
    ∃ L : Lcc ℝ, st = Gen.engine.classic_step f (Lcc.toKernel L) ∧ L.n ≠ 0 ∧ ∀ c d : Gen.engine.Coord ℝ, |c.y| < π / 2 → -π < z3_lam f c.x * L.n →
      z3_lam f c.x * L.n ≤ π → |tan c.y| < 2 ^ 27 → ¬ |(|c.y| - π / 2)| < 1.0e-10 → st.forward c = .ok d →
      Z3Comes st f c d c.y := by
  obtain ⟨hk, -, e0, -, -⟩ := z3_frame_facts params f hf
  have v := (Gen.engine.Frame.from_params_sound params f hf).1
  obtain ⟨L, p0, p1, p2, hL, rfl⟩ := lcc_build params f st hb
  obtain ⟨built, -, he, -⟩ := Lcc.from_radians_spec f.earth e0 v.es _ _ _ _ _ hk L hL
  refine ⟨L, rfl, built.n, fun c d hy h1 h2 ht off ok => ?_⟩
  refine z3_full params f hf hg _ c d c.y hy.le ok fun x y hF _ _ => ?_
  have hF' : Lcc.fwd_unit L (z3_lam f c.x) c.y = .ok (x, y) := by
    change Except.mapError _ (Lcc.fwd_unit L (z3_lam f c.x) c.y) = _ at hF
    cases h : Lcc.fwd_unit L (z3_lam f c.x) c.y with
    | error err => rw [h] at hF; cases hF
    | ok p => rw [h] at hF; cases hF; rfl
  have r := Lcc.sphere_round_trip L built (by rw [he]; exact hes) _ _ x y h1 h2 hy ht off hF'
  change Except.mapError _ (Lcc.inv_unit L x y) = _
  rw [r]; rfl

/-- `+proj=lcc` on an ellipsoid: longitude and height exactly, latitude within the bound of the Newton iteration,
whenever that iteration ends. -/
theorem z3_lcc_ellipsoid (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : Gen.engine.build_lcc params f = .ok st)
    (hes : f.earth.e ≤ 0.9) (hg : f.geoc = false) :
    ∃ L : Lcc ℝ, st = Gen.engine.classic_step f (Lcc.toKernel L) ∧ L.n ≠ 0 ∧ ∀ (c d : Gen.engine.Coord ℝ) (ts phi' : ℝ), |c.y| < π / 2 →
      -π < z3_lam f c.x * L.n → z3_lam f c.x * L.n ≤ π → ¬ |(|c.y| - π / 2)| < 1.0e-10 →
      ts = Gen.projmath.tsfn c.y (sin c.y) f.earth.e → |(1 / ts - ts) / 2| ≤ 1e7 →
      Gen.projmath.phi2 ts f.earth.e = .ok phi' → st.forward c = .ok d →
      Z3Comes st f c d (phi') ∧ |phi' - c.y| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |(1 / ts - ts) / 2| *
        (1 + exp (f.earth.e * artanh f.earth.e + 3e-21) / (1 - f.earth.e ^ 2)) + 5e-21 / (1 - f.earth.e ^ 2) := by
  obtain ⟨hk, -, e0, -, -⟩ := z3_frame_facts params f hf
  have v := (Gen.engine.Frame.from_params_sound params f hf).1
  obtain ⟨L, p0, p1, p2, hL, rfl⟩ := lcc_build params f st hb
  obtain ⟨built, -, he, -⟩ := Lcc.from_radians_spec f.earth e0 v.es _ _ _ _ _ hk L hL
  refine ⟨L, rfl, built.n, fun c d ts phi' hy h1 h2 off hts hs conv ok => ?_⟩
  have split_ok : ∀ x y, (Lcc.toKernel L).forward (z3_lam f c.x) c.y = .ok (x, y) →
      Lcc.fwd_unit L (z3_lam f c.x) c.y = .ok (x, y) := by
    intro x y hF
    change Except.mapError _ (Lcc.fwd_unit L (z3_lam f c.x) c.y) = _ at hF
    cases h : Lcc.fwd_unit L (z3_lam f c.x) c.y with
    | error err => rw [h] at hF; cases hF
    | ok p => rw [h] at hF; cases hF; rfl
  have core : ∀ x y, (Lcc.toKernel L).forward (z3_lam f c.x) c.y = .ok (x, y) →
      (Lcc.toKernel L).inverse x y = .ok (z3_lam f c.x, phi') ∧ |phi' - c.y| ≤ 2 ^ (-27 : ℤ) / 5 *
        max 1 |(1 / ts - ts) / 2| * (1 + exp (f.earth.e * artanh f.earth.e + 3e-21) / (1 - f.earth.e ^ 2)) +
          5e-21 / (1 - f.earth.e ^ 2) := by
    intro x y hF
    have r := Lcc.ellipsoid_round_trip L built (by rw [he]; exact e0) (by rw [he]; exact hes) _ _ x y phi' h1 h2 hy off
      (split_ok x y hF) ts (by rw [he]; exact hts) hs (by rw [he]; exact conv)
    rw [he] at r
    refine ⟨?_, r.2⟩
    change Except.mapError _ (Lcc.inv_unit L x y) = _
    rw [r.1]; rfl
  obtain ⟨x, y, hF⟩ : ∃ x y, (Lcc.toKernel L).forward (z3_lam f c.x) c.y = .ok (x, y) := by
    have hrun := (Gen.engine.Frame.from_params_sound params f hf).2.2.2.2.2.2.2.2
    have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (z3_lam f c.x, c.y) :=
      z3_entered hrun hg hy.le ok
    have ok2 := ok
    change Gen.engine.Classic.forward ⟨f, Lcc.toKernel L, none⟩ c = .ok d at ok2
    unfold Gen.engine.Classic.forward at ok2
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
    cases hF : (Lcc.toKernel L).forward (z3_lam f c.x) c.y with
    | error err => rw [hF] at ok2; cases ok2
    | ok p => exact ⟨p.1, p.2, rfl⟩
  refine ⟨z3_full params f hf hg _ c d phi' hy.le ok fun x' y' hF' _ _ => (core x' y' hF').1, (core x y hF).2⟩

end

end ProjModel.Gen.projections
