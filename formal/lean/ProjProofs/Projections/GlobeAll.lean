import ProjProofs.Projections.Globe
import ProjProofs.LemmasC
import ProjModel.Gen.projections.cass.s02
import ProjModel.Gen.projections.col_urban.s02
import ProjModel.Gen.projections.eqc.s02
import ProjModel.Gen.projections.eqdc.s02
import ProjModel.Gen.projections.imw_p.s02
import ProjModel.Gen.projections.labrd.s02
import ProjModel.Gen.projections.lcca.s02
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.rouss.s02
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.sphere3.s02

/-! # No latitude beyond a pole out of an inverse

One theorem per projection whose formula goes on past the edge of its map: whatever the point, finite or not on the map, an answer of the
inverse has a latitude between the poles. PROJ 9.9.1 answers 95 degrees, or 1718, for such a point. -/

namespace ProjModel.Gen.projections

open Real

macro "ends_on_globe" : tactic => `(tactic| (
  try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Id.run] at *
  repeat' split at *
  all_goals first
    | contradiction
    | (rename_i ok; exact globe.on_globe_latitude ok)
    | (exact globe.on_globe_latitude ‹_›)))

theorem simple.Crast.inverse_latitude (self : simple.Crast) (x y lam phi : ℝ) (ok : simple.Crast.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Crast.inverse at ok
  ends_on_globe

theorem simple.Eck1.inverse_latitude (self : simple.Eck1) (x y lam phi : ℝ) (ok : simple.Eck1.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Eck1.inverse at ok
  ends_on_globe

theorem simple.Eck5.inverse_latitude (self : simple.Eck5) (x y lam phi : ℝ) (ok : simple.Eck5.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Eck5.inverse at ok
  ends_on_globe

theorem simple.EckFamily.inverse_latitude (self : simple.EckFamily ℝ) (x y lam phi : ℝ) (ok : simple.EckFamily.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.EckFamily.inverse at ok
  ends_on_globe

theorem simple.Fahey.inverse_latitude (self : simple.Fahey) (x y lam phi : ℝ) (ok : simple.Fahey.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Fahey.inverse at ok
  ends_on_globe

theorem simple.FoucS.inverse_latitude (self : simple.FoucS ℝ) (x y lam phi : ℝ) (ok : simple.FoucS.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.FoucS.inverse at ok
  ends_on_globe

theorem simple.Gall.inverse_latitude (self : simple.Gall) (x y lam phi : ℝ) (ok : simple.Gall.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Gall.inverse at ok
  ends_on_globe

theorem simple.Mill.inverse_latitude (self : simple.Mill) (x y lam phi : ℝ) (ok : simple.Mill.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Mill.inverse at ok
  ends_on_globe

theorem simple.Wag2.inverse_latitude (self : simple.Wag2) (x y lam phi : ℝ) (ok : simple.Wag2.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Wag2.inverse at ok
  ends_on_globe

theorem simple.Wag3.inverse_latitude (self : simple.Wag3 ℝ) (x y lam phi : ℝ) (ok : simple.Wag3.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Wag3.inverse at ok
  ends_on_globe

theorem simple.Wink1.inverse_latitude (self : simple.Wink1 ℝ) (x y lam phi : ℝ) (ok : simple.Wink1.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold simple.Wink1.inverse at ok
  ends_on_globe

theorem sphere2.GnSinu.inverse_latitude (self : sphere2.GnSinu ℝ) (x y lam phi : ℝ) (ok : sphere2.GnSinu.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere2.GnSinu.inverse at ok
  ends_on_globe

theorem sphere2.Loxim.inverse_latitude (self : sphere2.Loxim ℝ) (x y lam phi : ℝ) (ok : sphere2.Loxim.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere2.Loxim.inverse at ok
  ends_on_globe

theorem sphere2.NellH.inverse_latitude (self : sphere2.NellH) (x y lam phi : ℝ) (ok : sphere2.NellH.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere2.NellH.inverse at ok
  ends_on_globe

theorem sphere2.Putp3.inverse_latitude (self : sphere2.Putp3 ℝ) (x y lam phi : ℝ) (ok : sphere2.Putp3.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere2.Putp3.inverse at ok
  ends_on_globe

theorem sphere2.Putp5.inverse_latitude (self : sphere2.Putp5 ℝ) (x y lam phi : ℝ) (ok : sphere2.Putp5.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere2.Putp5.inverse at ok
  ends_on_globe

theorem sphere2.Times.inverse_latitude (self : sphere2.Times) (x y lam phi : ℝ) (ok : sphere2.Times.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere2.Times.inverse at ok
  ends_on_globe

theorem sphere2.Sts.inverse_latitude (self : sphere2.Sts ℝ) (x y lam phi : ℝ) (ok : sphere2.Sts.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere2.Sts.inverse at ok
  ends_on_globe

theorem sphere3.Sconic.inverse_latitude (self : sphere3.Sconic ℝ) (x y lam phi : ℝ) (ok : sphere3.Sconic.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold sphere3.Sconic.inverse at ok
  ends_on_globe

theorem more.NatEarth.inverse_latitude (self : more.NatEarth) (x y lam phi : ℝ) (ok : more.NatEarth.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold more.NatEarth.inverse at ok
  ends_on_globe

theorem col_urban.Urban.inverse_latitude (self : col_urban.Urban ℝ) (x y lam phi : ℝ) (ok : col_urban.Urban.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold col_urban.Urban.inverse at ok
  ends_on_globe

theorem eqc.Eqc.inverse_latitude (self : eqc.Eqc ℝ) (x y lam phi : ℝ) (ok : eqc.Eqc.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold eqc.Eqc.inverse at ok
  ends_on_globe

theorem imw_p.Imw.inverse_latitude (self : imw_p.Imw ℝ) (x y lam phi : ℝ) (ok : imw_p.Imw.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold imw_p.Imw.inverse at ok
  ends_on_globe

theorem labrd.Labrd.inverse_latitude (self : labrd.Labrd ℝ) (x y lam phi : ℝ) (ok : labrd.Labrd.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold labrd.Labrd.inverse at ok
  ends_on_globe

theorem lcca.Lcca.inverse_latitude (self : lcca.Lcca ℝ) (x y lam phi : ℝ) (ok : lcca.Lcca.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold lcca.Lcca.inverse at ok
  ends_on_globe

theorem rouss.Rouss.inverse_latitude (self : rouss.Rouss ℝ) (x y lam phi : ℝ) (ok : rouss.Rouss.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold rouss.Rouss.inverse at ok
  ends_on_globe

theorem eqdc.Eqdc.inverse_latitude (self : eqdc.Eqdc ℝ) (x y lam phi : ℝ) (ok : eqdc.Eqdc.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  have hp := pi_pos
  unfold eqdc.Eqdc.inverse at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | exact globe.on_globe_latitude ok
    | (cases ok; simp only [fracPi2_real]; rw [abs_le]; constructor <;> linarith)

theorem cass.Cass.inverse_latitude (self : cass.Cass ℝ) (x y lam phi : ℝ) (ok : cass.Cass.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  unfold cass.Cass.inverse at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact globe.on_globe_latitude ok
    | (cases ok; exact abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩)

theorem sphere3.Aitoff.inverse_latitude (self : sphere3.Aitoff ℝ) (x y lam phi : ℝ) (ok : sphere3.Aitoff.inverse self x y = .ok (lam, phi)) :
    |phi| ≤ π / 2 := by
  have hp := pi_pos
  unfold sphere3.Aitoff.inverse at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact globe.on_globe_latitude ok
    | (cases ok; exact abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩)
    | (cases ok; norm_num; linarith)
    | (rename_i flat
       have h : √((0.5 * x) ^ 2 + y ^ 2) = 0 := by
         simp only [num_eq, num_hypot] at flat
         rw [flat]; norm_num
       have y0 : y = 0 := by
         have g := (sqrt_eq_zero (by positivity)).mp h
         nlinarith [sq_nonneg (0.5 * x), sq_nonneg y]
       cases ok; rw [y0, abs_zero]; linarith)

end ProjModel.Gen.projections
