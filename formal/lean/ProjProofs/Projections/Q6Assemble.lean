import ProjProofs.LemmasC
import ProjModel.Gen.projections.polyhedral.s01

/-! # The solid once assembled: its orientation, and where its origin goes -/

namespace ProjModel.Gen.projections.polyhedral
open ProjModel.LotC

/-- The origin named by `+lat_0` and `+lon_0` goes exactly to (0, 0), whatever the solid, its net and its orientation;
the one of the two that is not given counts as zero. The two matrices of an assembled solid are always a pair that
`orient_matrix` makes. -/
theorem q6_assemble (p : engine.Params) (fr : engine.Frame ℝ) (spec : Spec ℝ) (q : Poly ℝ)
    (h : assemble p fr spec = .ok q) :
    (p.flag (α := ℝ) "lat_0" = true ∨ p.flag (α := ℝ) "lon_0" = true →
      Poly.forward q (if p.flag (α := ℝ) "lon_0" = true then fr.lam0 else 0)
        (if p.flag (α := ℝ) "lat_0" = true then fr.phi0 else 0) = .ok (0, 0)) ∧
    ∃ lat lon azi, (q.orient, q.orient_inv) = orient_matrix lat lon azi := by
  unfold assemble at h
  dsimp only at h
  obtain ⟨net, -, h⟩ := bind_eq_ok h
  have hh : ∀ (a b c : ℝ) (t : Array (Tri ℝ)) (rq n e es one_es qp : ℝ) (el : Bool)
      (pt : Array ℝ), (p.flag (α := ℝ) "lat_0" = true ∨ p.flag (α := ℝ) "lon_0" = true →
        Poly.project_net ⟨t, (orient_matrix a b c).1, (orient_matrix a b c).2, 0.0, 0.0, rq, el, n, e, es, one_es, qp⟩
          (if p.flag (α := ℝ) "lon_0" = true then fr.lam0 else (0.0 : ℝ))
          (if p.flag (α := ℝ) "lat_0" = true then fr.phi0 else (0.0 : ℝ)) = .ok pt) →
      q = ⟨t, (orient_matrix a b c).1, (orient_matrix a b c).2, Rs.idx pt 0, Rs.idx pt 1, rq, el, n, e, es, one_es, qp⟩ →
      (p.flag (α := ℝ) "lat_0" = true ∨ p.flag (α := ℝ) "lon_0" = true →
        Poly.forward q (if p.flag (α := ℝ) "lon_0" = true then fr.lam0 else 0)
          (if p.flag (α := ℝ) "lat_0" = true then fr.phi0 else 0) = .ok (0, 0)) ∧
      ∃ lat lon azi, (q.orient, q.orient_inv) = orient_matrix lat lon azi := by
    intro a b c t rq n e es one_es qp el pt h1 h2
    subst h2
    refine ⟨fun hf => ?_, a, b, c, rfl⟩
    have h3 := h1 hf
    rw [zero_lit] at h3
    unfold Poly.forward
    have h4 : Poly.project_net (⟨t, (orient_matrix a b c).1, (orient_matrix a b c).2, Rs.idx pt 0, Rs.idx pt 1, rq, el,
        n, e, es, one_es, qp⟩ : Poly ℝ) (if p.flag (α := ℝ) "lon_0" = true then fr.lam0 else 0)
          (if p.flag (α := ℝ) "lat_0" = true then fr.phi0 else 0) = .ok pt := h3
    rw [h4]
    show Except.ok ((Rs.idx pt 0 - Rs.idx pt 0) * rq, (Rs.idx pt 1 - Rs.idx pt 1) * rq) = _
    rw [sub_self, sub_self, zero_mul]
  obtain ⟨n1, -, h⟩ := bind_eq_ok h
  cases n1 <;>
  · dsimp only at h
    obtain ⟨n2, -, h⟩ := bind_eq_ok h
    cases n2 <;>
    · dsimp only at h
      obtain ⟨n3, -, h⟩ := bind_eq_ok h
      cases n3 <;>
      · dsimp only at h
        split at h
        · next hf =>
          obtain ⟨pt, hp, h⟩ := bind_eq_ok h
          cases h
          refine hh _ _ _ _ _ _ _ _ _ _ _ pt (fun _ => ?_) rfl
          revert hp
          generalize Poly.project_net (α := ℝ) _ _ _ = r
          intro hp
          cases r with
          | error e => cases hp
          | ok v => cases hp; rfl
        · next hf =>
          cases h
          exact hh _ _ _ _ _ _ _ _ _ _ _ _ (fun hn => absurd hn hf) rfl

end ProjModel.Gen.projections.polyhedral
