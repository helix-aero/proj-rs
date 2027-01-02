import ProjProofs.Projections.Stere
import ProjProofs.Projections.Krovak
import ProjModel.Gen.projections.sterea.s01

/-! # `sterea`: the oblique stereographic alternative (double projection through the sphere of Gauss) -/

namespace ProjModel.Gen.projections.sterea

open Real LemmasB
open krovak (chi tan_half)

/-- What `gauss_ini` and `build` store. `χ₀` is the latitude of the origin on the sphere of Gauss. -/
structure Sterea.Built (o : Sterea ℝ) (χ₀ : ℝ) : Prop where
  c : 0 < o.gauss.c
  k : 0 < o.gauss.k
  inv_c : o.gauss.inv_c = 1 / o.gauss.c
  ratexp : o.gauss.ratexp = 1 / 2 * o.gauss.c * o.gauss.e
  e0 : 0 ≤ o.gauss.e
  e1 : o.gauss.e < 1
  r2 : 0 < o.r2
  k0 : 0 < o.k0
  chi0 : |χ₀| < π / 2
  sinc0 : o.sinc0 = sin χ₀
  cosc0 : o.cosc0 = cos χ₀

/-- The sphere of Gauss gives the longitude back exactly, and the conformal latitude exactly: what is left is its
inverse series. -/
theorem Gauss.back (self : Gauss ℝ) (hc : 0 < self.c) (hk : 0 < self.k) (hi : self.inv_c = 1 / self.c)
    (hr : self.ratexp = 1 / 2 * self.c * self.e) (he0 : 0 ≤ self.e) (he1 : self.e < 1) (lam phi : ℝ)
    (hp : |phi| < π / 2) :
    |(Gauss.forward self lam phi).2| < π / 2 ∧ (Gauss.forward self lam phi).1 = self.c * lam ∧
    Gauss.inverse self (Gauss.forward self lam phi).1 (Gauss.forward self lam phi).2 =
      .ok (lam, Gen.projmath.auxlat_convert (2 * arctan (chi self.e phi) - π / 2) self.cgb) := by
  obtain ⟨tp, -⟩ := tan_half hp
  have hes := abs_lt.mp (Gen.projmath.e_sin_lt he0 he1 phi)
  have hq : 0 < (1 - self.e * sin phi) / (1 + self.e * sin phi) := div_pos (by linarith) (by linarith)
  have hf : (Gauss.forward self lam phi).2 = 2 * arctan (self.k * tan (phi / 2 + π / 4) ^ self.c *
      ((1 - self.e * sin phi) / (1 + self.e * sin phi)) ^ self.ratexp) - π / 2 := by
    unfold Gauss.forward srat
    num_goal
    rw [show 1 / 2 * phi + π / 4 = phi / 2 + π / 4 by ring]
  set W := self.k * tan (phi / 2 + π / 4) ^ self.c *
      ((1 - self.e * sin phi) / (1 + self.e * sin phi)) ^ self.ratexp with hW
  have hWp : 0 < W := by rw [hW]; positivity
  have a := arctan_pos.mpr hWp
  have b := arctan_lt_pi_div_two W
  have hbd : |(Gauss.forward self lam phi).2| < π / 2 := by rw [hf, abs_lt]; constructor <;> linarith
  refine ⟨hbd, rfl, ?_⟩
  rw [hf]
  unfold Gauss.inverse
  num_goal
  have h1 : tan (1 / 2 * (2 * arctan W - π / 2) + π / 4) = W := by
    rw [show 1 / 2 * (2 * arctan W - π / 2) + π / 4 = arctan W by ring, tan_arctan]
  have h2 : (W / self.k) ^ self.inv_c = chi self.e phi := by
    rw [hW, mul_assoc, mul_div_cancel_left₀ _ hk.ne', hi, mul_rpow (by positivity) (by positivity), ← rpow_mul tp.le,
      ← rpow_mul hq.le, mul_one_div_cancel hc.ne', rpow_one, hr]
    unfold chi
    congr 2
    field_simp
  rw [h1, h2, show (Gauss.forward self lam phi).1 = self.c * lam from rfl, mul_div_cancel_left₀ _ hc.ne']

/-- Off the origin and off the point opposite to it: the longitude comes back exactly, and the latitude is the inverse
series of the exact conformal latitude. -/
theorem Sterea.round_trip (self : Sterea ℝ) (χ₀ : ℝ) (hb : self.Built χ₀) (lam phi x y : ℝ)
    (h1 : -π < self.gauss.c * lam) (h2 : self.gauss.c * lam ≤ π) (hp : |phi| < π / 2) (far : 0 < √(x ^ 2 + y ^ 2))
    (ok : Sterea.forward self lam phi = .ok (x, y)) :
    Sterea.inverse self x y =
      .ok (lam, Gen.projmath.auxlat_convert (2 * arctan (chi self.gauss.e phi) - π / 2) self.gauss.cgb) := by
  obtain ⟨hX, hL, hG⟩ := Gauss.back self.gauss hb.c hb.k hb.inv_c hb.ratexp hb.e0 hb.e1 lam phi hp
  have hc0 := cos_pos' hb.chi0
  have hr := hb.r2
  have hk := hb.k0
  unfold Sterea.forward at ok
  simp only [hb.sinc0, hb.cosc0] at ok
  num_at ok
  rw [← hG]
  clear hG
  generalize (Gauss.forward self.gauss lam phi).2 = X at *
  generalize (Gauss.forward self.gauss lam phi).1 = L at *
  rw [← hL] at h1 h2
  split at ok
  · cases ok
  rename_i hd
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hC : 0 < 1 + sin χ₀ * sin X + cos χ₀ * cos X * cos L := by
    refine lt_of_le_of_ne ?_ (Ne.symm hd)
    nlinarith [sphere_sum χ₀ X L, sq_nonneg (cos X * sin L), sq_nonneg (cos χ₀ * sin X - sin χ₀ * cos X * cos L),
      sq_nonneg (sin χ₀ * sin X + cos χ₀ * cos X * cos L + 1)]
  have hx' : x / self.k0 = self.r2 / (1 + sin χ₀ * sin X + cos χ₀ * cos X * cos L) * (cos X * sin L) := by
    rw [← hx]; field_simp
  have hy' : y / self.k0 = self.r2 / (1 + sin χ₀ * sin X + cos χ₀ * cos X * cos L) *
      (cos χ₀ * sin X - sin χ₀ * cos X * cos L) := by
    rw [← hy]; field_simp
  have far' : 0 < √((x / self.k0) ^ 2 + (y / self.k0) ^ 2) := by
    rw [show (x / self.k0) ^ 2 + (y / self.k0) ^ 2 = (x ^ 2 + y ^ 2) / self.k0 ^ 2 by ring, sqrt_div (by positivity)]
    positivity
  obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, -⟩ := azimuth (div_pos hr hC) hc0 hX h1 h2 hx' hy' far'
  rw [add_assoc, ← hCd] at hrh hC
  obtain ⟨hsin, hcosz⟩ := stere.dist_facts hC hSC
  have e1 : √((x / self.k0) ^ 2 + (y / self.k0) ^ 2) / self.r2 = S / (1 + C) := by rw [hrh]; field_simp
  have hK : 0 < √((x / self.k0) ^ 2 + (y / self.k0) ^ 2) * cos X := mul_pos far' (cos_pos' hX)
  have him : x / self.k0 * S = √((x / self.k0) ^ 2 + (y / self.k0) ^ 2) * cos X * sin L := by
    rw [hrh, hx', add_assoc, ← hCd]; ring
  have hre : √((x / self.k0) ^ 2 + (y / self.k0) ^ 2) * cos χ₀ * C - y / self.k0 * sin χ₀ * S =
      √((x / self.k0) ^ 2 + (y / self.k0) ^ 2) * cos X * cos L := by
    rw [hrh, hy', add_assoc, ← hCd]
    have : cos χ₀ * C - sin χ₀ * (cos χ₀ * sin X - sin χ₀ * cos X * cos L) = cos X * cos L := by
      rw [hCd]; linear_combination cos X * cos L * sin_sq_add_cos_sq χ₀
    linear_combination self.r2 / (1 + C) * S * this
  have hlam := arg_of hK hre him h1 h2
  unfold Sterea.inverse
  simp only [hb.sinc0, hb.cosc0]
  num_goal
  simp only [ite_eq_left far'.ne', stere.arg_arctan hr, e1, hsin, hcosz, hphi, arcsin_sin' hX.le, hlam]

/-- The origin comes back too. -/
theorem Sterea.origin (self : Sterea ℝ) (χ₀ : ℝ) (hb : self.Built χ₀) :
    Sterea.inverse self 0 0 = Gauss.inverse self.gauss 0 χ₀ := by
  have hm := abs_lt.mp hb.chi0
  unfold Sterea.inverse
  num_goal
  have : Complex.arg ⟨self.cosc0, self.sinc0⟩ = χ₀ := by
    rw [hb.sinc0, hb.cosc0]
    exact arg_of one_pos (by ring) (by ring) (by linarith [pi_pos]) (by linarith [pi_pos])
  simp [this]

end ProjModel.Gen.projections.sterea
