import ProjProofs.Projections.T3Exact
import ProjProofs.Core.T3Phi2
import ProjModel.Gen.angle

namespace ProjModel

open Gen.outside

noncomputable section

theorem t3_adjlon_one (x : ℝ) : Gen.simd.kernels.adjlon ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ = ⟨#[Gen.angle.adjlon x]⟩ := by
  unfold Gen.simd.kernels.adjlon Gen.angle.adjlon
  simp only [Id.run, pure]
  t3_ones [num_abs, decide_eq_true_eq]

theorem t3_one_exists (p : Packet ℝ) (h : p.lanes.size = 1) : ∃ v, p = ⟨#[v]⟩ := by
  obtain ⟨l⟩ := p
  obtain ⟨v, rfl⟩ := Array.size_eq_one_iff.mp h
  exact ⟨v, rfl⟩

/-- The easting of the forward `merc` over `ℝ`, for one lane that it accepts, on the sphere and on every ellipsoid, is
`a·k0·λ + x0` with the `λ` of the scalar code; both coordinates are `NaN` together, when one of the two is above the
largest `f64`. -/
theorem t3_merc_easting (l : Gen.merc.Mercator ℝ) (x y : ℝ) (hy : |y| ≤ Real.pi / 2 + 1.0e-12)
    (hx : |x| ≤ 1.7976931348623157e308) :
    let X := (Gen.merc.Mercator.fwd_unit l (Gen.angle.adjlon (Gen.angle.adjlon x - l.lam0)) y).1
    ∃ Y : ℝ, Gen.merc.batch.vector.forward_rad l ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ =
      if |X| ≤ 1.7976931348623157e308 ∧ |Y| ≤ 1.7976931348623157e308 then
        some (⟨#[l.a * X + l.x0]⟩, ⟨#[l.a * Y + l.y0]⟩)
      else some (⟨#[Num.nan]⟩, ⟨#[Num.nan]⟩) := by
  intro X
  have hX : X = l.k0 * Gen.angle.adjlon (Gen.angle.adjlon x - l.lam0) := rfl
  have hd : PacketMask.all (α := ℝ) (PacketMask.and (α := ℝ) (Gen.simd.kernels.latitude_in_domain ⟨((1 : Nat) : Int)⟩ ⟨#[y]⟩)
      (Packet.is_finite (⟨#[x]⟩ : Packet ℝ))) = true := by
    rw [t3_latitude_one]
    t3_ones [num_abs]
    simp only [t3_latitude_max y hy, hy, hx, decide_true, Bool.and_self]
  unfold Gen.merc.batch.vector.forward_rad
  simp only [Id.run, bind, pure]
  rw [ite_eq_right (not_not.mpr hd)]
  t3_ones [t3_adjlon_one]
  rw [← hX]
  generalize hp : (⟨#[if (if y > -Rs.fracPi2 then y else -Rs.fracPi2) < Rs.fracPi2 then
    (if y > -Rs.fracPi2 then y else -Rs.fracPi2) else Rs.fracPi2]⟩ : Packet ℝ) = phi
  have h1 : phi.lanes.size = 1 := by rw [← hp]; rfl
  cases hm : l.model with
  | Sphere =>
    obtain ⟨v, hv⟩ := t3_one_exists phi.tan.asinh (by t3_ksizes [h1])
    dsimp only
    rw [hv]
    refine ⟨l.k0 * v, ?_⟩
    t3_ones [num_fma, num_abs, ← Bool.decide_and, decide_eq_true_eq]
    split <;> rfl
  | Ellipsoid e =>
    obtain ⟨v, hv⟩ := t3_one_exists
      (Gen.simd.kernels.tsfn ⟨((1 : Nat) : Int)⟩ phi.sin_cos.1 phi.sin_cos.2 e).log.neg (by t3_ksizes [h1])
    dsimp only
    rw [hv]
    refine ⟨l.k0 * v, ?_⟩
    t3_ones [num_fma, num_abs, ← Bool.decide_and, decide_eq_true_eq]
    split <;> rfl

end
end ProjModel
