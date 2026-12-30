import ProjProofs.LemmasC
import ProjModel.Gen.merc.s01
import ProjModel.Gen.lcc.s01
import ProjModel.Gen.tmerc.s01
import ProjModel.Gen.tmerc_approx.s01

/-! # The kernels of `merc`, `lcc` and `tmerc`: what they refuse -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Kernels

open LotC Gen.engine

section any
variable {α : Type} [Num α]

/-- Only `OutsideDomain` can come out. -/
def Q4Only {β : Type} (x : Except Gen.error.ProjectionError β) : Prop := ∀ e, x = .error e → e = .OutsideDomain

theorem q4_only_ok {β : Type} (a : β) : Q4Only (.ok a) := fun _ h => by cases h

theorem q4_only_err {β : Type} : Q4Only (.error .OutsideDomain : Except _ β) := fun _ h => by cases h; rfl

theorem q4_only_bind {β γ : Type} {x : Except Gen.error.ProjectionError β} {f : β → Except _ γ} (h : Q4Only x) (k : ∀ a, Q4Only (f a)) : Q4Only (x >>= f) := by
  intro e he
  cases x with
  | error q => cases he; exact h _ rfl
  | ok a => exact k a e he

theorem q4_only_ite {β : Type} {c : Prop} [Decidable c] {a b : Except Gen.error.ProjectionError β} (h : Q4Only a) (k : Q4Only b) : Q4Only (if c then a else b) := by
  split
  · exact h
  · exact k

theorem q4_only_unit {β : Type} {x : Except Unit β} : Q4Only (Except.mapError (fun (() : Unit) => Gen.error.ProjectionError.OutsideDomain) x) := by
  cases x with
  | error _ => exact q4_only_err
  | ok _ => exact q4_only_ok _

theorem q4_only_okOr {β : Type} {x : Option β} : Q4Only (Rs.okOr x Gen.error.ProjectionError.OutsideDomain) := by
  cases x with
  | none => exact q4_only_err
  | some _ => exact q4_only_ok _

theorem q4_kernel_error {β : Type} {x : Except Gen.error.ProjectionError β} (h : Q4Only x) (e : TransformError)
    (he : Except.mapError (TransformError.from_ProjectionError (α := α)) x = .error e) : e = .OutsideDomain := by
  cases x with
  | ok _ => cases he
  | error q => cases he; rw [h q rfl]; rfl

/-- A point these four projections cannot take, forward or inverse, is always outside their domain: no other error comes out of them. Mercator takes every
point, and so does the inverse of the approximate transverse Mercator. -/
theorem q4_kernel_errors (m : Gen.merc.Mercator α) (l : Gen.lcc.Lcc α) (t : Gen.tmerc.Tmerc α) (a : Gen.tmerc_approx.ApproxTmerc α) (u v : α) (e : TransformError) :
    ((∃ p, m.Kernel_forward u v = .ok p) ∧ ∃ p, a.Kernel_inverse u v = .ok p) ∧
      ((m.Kernel_inverse u v = .error e ∨ l.Kernel_forward u v = .error e ∨ l.Kernel_inverse u v = .error e ∨ t.Kernel_forward u v = .error e ∨
        t.Kernel_inverse u v = .error e ∨ a.Kernel_forward u v = .error e) → e = .OutsideDomain) := by
  refine ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
  rintro (h | h | h | h | h | h) <;> refine q4_kernel_error ?_ e h
  · unfold Gen.merc.Mercator.inv_unit
    dsimp only
    split
    · exact q4_only_ok _
    · exact q4_only_bind q4_only_unit fun _ => q4_only_ok _
  · unfold Gen.lcc.Lcc.fwd_unit
    exact q4_only_ite (q4_only_ite q4_only_err (q4_only_ok _)) (q4_only_ok _)
  · unfold Gen.lcc.Lcc.inv_unit
    exact q4_only_ite (q4_only_ok _) (q4_only_ite (q4_only_bind q4_only_okOr fun _ => q4_only_ok _) (q4_only_bind q4_only_okOr fun _ => q4_only_ok _))
  · unfold Gen.tmerc.Tmerc.fwd_unit
    exact q4_only_ite (q4_only_ok _) q4_only_err
  · unfold Gen.tmerc.Tmerc.inv_unit
    exact q4_only_ite q4_only_err (q4_only_ok _)
  · unfold Gen.tmerc_approx.ApproxTmerc.fwd_unit
    exact q4_only_ite q4_only_err (q4_only_ok _)

/-- What is refused, exactly: by the approximate transverse Mercator, the longitudes over a quarter of a turn from the central meridian; by the inverse of the exact one, the
eastings over the limit; by the conical conformal, the pole its cone opens away from, to 1e-10. -/
theorem q4_kernel_domain (l : Gen.lcc.Lcc α) (t : Gen.tmerc.Tmerc α) (a : Gen.tmerc_approx.ApproxTmerc α) (u v : α) :
    (a.Kernel_forward u v = .error .OutsideDomain ↔ u < -Rs.fracPi2 ∨ u > Rs.fracPi2) ∧
      (t.Kernel_inverse u v = .error .OutsideDomain ↔ Num.abs (u / t.qn) > Gen.tmerc.CE_LIMIT (α := α)) ∧
      (l.Kernel_forward u v = .error .OutsideDomain ↔ Num.abs (Num.abs v - Rs.fracPi2) < Gen.lcc.EPS10 (α := α) ∧ v * l.n ≤ 0.0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Gen.tmerc_approx.ApproxTmerc.Kernel_forward Gen.tmerc_approx.ApproxTmerc.fwd_unit
    by_cases h : u < -Rs.fracPi2 ∨ u > Rs.fracPi2
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun k => (nomatch k), fun k => absurd k h⟩
  · unfold Gen.tmerc.Tmerc.Kernel_inverse Gen.tmerc.Tmerc.inv_unit
    dsimp only
    by_cases h : Num.abs (u / t.qn) > Gen.tmerc.CE_LIMIT (α := α)
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]; exact ⟨fun k => (nomatch k), fun k => absurd k h⟩
  · unfold Gen.lcc.Lcc.Kernel_forward Gen.lcc.Lcc.fwd_unit
    dsimp only
    by_cases h : Num.abs (Num.abs v - Rs.fracPi2) < Gen.lcc.EPS10 (α := α)
    · rw [ite_eq_left h]
      by_cases k : v * l.n ≤ 0.0
      · rw [ite_eq_left k]; exact ⟨fun _ => ⟨h, k⟩, fun _ => rfl⟩
      · rw [ite_eq_right k]; exact ⟨fun q => (nomatch q), fun q => absurd q.2 k⟩
    · rw [ite_eq_right h]; exact ⟨fun q => (nomatch q), fun q => absurd q.1 h⟩

end any

/-- The kernel of the spherical Mercator, forward then inverse, gives back every longitude and every latitude off the poles; turned by both
signs, the point is turned the same way. -/
theorem q4_merc_kernel (m : Gen.merc.Mercator ℝ) (hm : m.model = .Sphere) (hk : m.k0 ≠ 0) (lam phi : ℝ) (hp : |phi| < Real.pi / 2) :
    (m.Kernel_forward lam phi >>= fun p => m.Kernel_inverse p.1 p.2) = .ok (lam, phi) ∧
      ∀ x y, m.Kernel_forward lam phi = .ok (x, y) → m.Kernel_forward (-lam) (-phi) = .ok (-x, -y) := by
  obtain ⟨p1, p2⟩ := abs_lt.1 hp
  constructor
  · show m.Kernel_inverse _ _ = _
    unfold Gen.merc.Mercator.Kernel_inverse Gen.merc.Mercator.inv_unit Gen.merc.Mercator.fwd_unit
    simp only [hm, num_mul, num_div, num_asinh, num_tan, num_sinh, num_atan, mul_div_cancel_left₀ _ hk, Real.sinh_arsinh, Real.arctan_tan p1 p2]
    rfl
  · intro x y h
    unfold Gen.merc.Mercator.Kernel_forward Gen.merc.Mercator.fwd_unit at h ⊢
    simp only [hm, num_mul, num_asinh, num_tan, Except.ok.injEq, Prod.mk.injEq, Real.tan_neg, Real.arsinh_neg] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by ring, by ring⟩

end ProjModel.Q4Kernels
