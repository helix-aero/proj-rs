import ProjProofs.Reals
import ProjModel.Gen.projections.adams.s02
import ProjModel.Gen.projections.airocean.s02
import ProjModel.Gen.projections.airy.s01
import ProjModel.Gen.projections.bipc.s02
import ProjModel.Gen.projections.calcofi.s02
import ProjModel.Gen.projections.chamb.s01
import ProjModel.Gen.projections.col_urban.s02
import ProjModel.Gen.projections.guyou.s02
import ProjModel.Gen.projections.hourglass.s02
import ProjModel.Gen.projections.interrupt.s02
import ProjModel.Gen.projections.misc.s02
import ProjModel.Gen.projections.peirce.s01
import ProjModel.Gen.projections.sphere_ops.s02
import ProjModel.Gen.projections.spheroid.s02
import ProjModel.Gen.projections.spilhaus.s01
import ProjModel.Gen.projections.tmerczoned.s02

/-! # What the projections refuse, in their parameters and in their points -/

namespace ProjModel.Gen.projections

section any
variable {α : Type} [Num α]

/-- These ten projections are built whatever the parameters and the ellipsoid are: `+proj=igh` and the others never
fail to be created here. -/
theorem q6_never_refused (n : String) (p : engine.Params) (fr : engine.Frame α) :
    (n ∈ ["adams_hemi", "adams_ws1", "adams_ws2"] → ∃ s, adams.build n p fr = .ok (some s)) ∧
    (n ∈ ["igh", "igh_o", "imoll", "imoll_o"] → ∃ s, interrupt.build n p fr = .ok (some s)) ∧
    (n = "guyou" → ∃ s, guyou.build n p fr = .ok (some s)) ∧
    (n = "calcofi" → ∃ s, calcofi.build n p fr = .ok (some s)) ∧
    (n = "geoc" → ∃ s, spheroid.build n p fr = .ok (some s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; fin_cases h <;> exact ⟨_, rfl⟩
  · intro h; fin_cases h <;> exact ⟨_, rfl⟩
  all_goals rintro rfl; exact ⟨_, rfl⟩

/-- `airocean` is refused for one reason only: an `+orient` that is neither `vertical` nor `horizontal`. -/
theorem q6_airocean_build (p : engine.Params) (fr : engine.Frame α) :
    (∃ s, airocean.build "airocean" p fr = .ok (some s)) ↔
      p.text (α := α) "orient" = none ∨ p.text (α := α) "orient" = some "vertical" ∨
        p.text (α := α) "orient" = some "horizontal" := by
  unfold airocean.build
  rw [ite_eq_right (by simp)]
  dsimp only
  generalize p.text (α := α) "orient" = o
  constructor
  · rintro ⟨s, h⟩
    split at h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · cases h
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- `bipc` is refused exactly when `+ns` is, and its skew is then what `+ns` says. -/
theorem q6_bipc_build (p : engine.Params) (fr : engine.Frame α) :
    bipc.build "bipc" p fr = (p.switch (α := α) "ns").map
      (fun ns => some (engine.classic_step fr (bipc.Bipc.toKernel ⟨ns⟩))) := by
  unfold bipc.build
  rw [ite_eq_left rfl]
  cases p.switch (α := α) "ns" <;> rfl

/-- The projections of the sphere that have no inverse refuse every point of the plane, and never answer a wrong one. -/
theorem q6_no_inverse (a : airy.Airy α) (c : chamb.Chamb α) (g : guyou.Guyou) (b : sphere_ops.Bertin1953 α) (x y : α) :
    airy.Airy.inverse a x y = .error .NoInverse ∧ chamb.Chamb.inverse c x y = .error .NoInverse ∧
    guyou.Guyou.inverse g x y = .error .NoInverse ∧ sphere_ops.Bertin1953.inverse b x y = .error .NoInverse ∧
    misc.no_inverse (α := α) = .error .NoInverse := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What the transverse Mercator inside `tmerczoned` and `spilhaus` refuses keeps its reason: a number that is not
finite and a latitude beyond the pole stay what they are, and all the rest is outside the domain. An answer is not
changed. -/
theorem q6_reasons (e : error.ProjectionError) (r : Except Unit α) (v : α) :
    (tmerczoned.step_err (α := α) e = .NonFinite ↔ e = .NonFinite) ∧
    (tmerczoned.step_err (α := α) e = .InvalidCoord ↔ e = .InvalidLatitude) ∧
    (e ≠ .NonFinite → e ≠ .InvalidLatitude → tmerczoned.step_err (α := α) e = .OutsideDomain) ∧
    (spilhaus.domain_err (α := α) r = .ok v ↔ r = .ok v) ∧
    ((∃ x, spilhaus.domain_err (α := α) r = .error x) → spilhaus.domain_err (α := α) r = .error .OutsideDomain) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases e <;> simp [tmerczoned.step_err]
  · cases e <;> simp [tmerczoned.step_err]
  · cases e <;> simp [tmerczoned.step_err]
  · cases r <;> simp [spilhaus.domain_err, Except.mapError]
  · rintro ⟨x, h⟩; cases r with
    | error u => rfl
    | ok w => simp [spilhaus.domain_err, Except.mapError] at h

/-- `peirce_q` accepts a point exactly when the hemisphere asked has it and the conformal map of the hemisphere gives
it, and the answer is that map, laid out. -/
theorem q6_peirce_forward (q : peirce.PeirceQ α) (lam phi : α) (r : α × α) :
    peirce.PeirceQ.forward q lam phi = .ok r ↔
      peirce.hemisphere_rejected q.shape phi = false ∧ (peirce.conformal lam phi).2.2 = false ∧
        r = ((peirce.PeirceQ.project q lam phi).1, (peirce.PeirceQ.project q lam phi).2.1) := by
  have hp : (peirce.PeirceQ.project q lam phi).2.2 = (peirce.conformal lam phi).2.2 := rfl
  unfold peirce.PeirceQ.forward
  rw [← hp]
  cases h1 : peirce.hemisphere_rejected q.shape phi with
  | true => simp only [ite_true]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | false =>
    rcases h2 : peirce.PeirceQ.project q lam phi with ⟨x, y, o⟩
    cases o with
    | true => simp
    | false =>
      constructor
      · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨-, -, rfl⟩; rfl

end any

/-- `+shape=nhemisphere` and `+shape=shemisphere` share the sphere: every latitude belongs to one of them, and to both
only at 1e-9 under the equator. The four other shapes take every latitude. -/
theorem q6_peirce_hemispheres (phi : ℝ) (s : peirce.Shape) :
    (peirce.hemisphere_rejected .North phi = true ↔ phi < -(1 / 10 ^ 9)) ∧
    (peirce.hemisphere_rejected .South phi = true ↔ -(1 / 10 ^ 9) < phi) ∧
    (s ≠ .North → s ≠ .South → peirce.hemisphere_rejected s phi = false) := by
  have h : (peirce.TOL : ℝ) = 1 / 10 ^ 9 := by show (1.0e-9 : ℝ) = _; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [peirce.hemisphere_rejected, h, decide_eq_true_iff]
  · simp only [peirce.hemisphere_rejected, h, decide_eq_true_iff]
  · cases s <;> simp [peirce.hemisphere_rejected]

/-- The smaller and the greater of C++, as Peirce uses them, are those of the real numbers. -/
theorem q6_peirce_min_max (a b : ℝ) : peirce.cpp_min a b = min a b ∧ peirce.cpp_max a b = max a b := by
  constructor
  · show (if b < a then b else a) = _
    split
    · next h => rw [min_eq_right h.le]
    · next h => rw [min_eq_left (not_lt.1 h)]
  · show (if a < b then b else a) = _
    split
    · next h => rw [max_eq_right h.le]
    · next h => rw [max_eq_left (not_lt.1 h)]

/-- `tmerczoned` is never built without a positive `+width`. -/
theorem q6_tmerczoned_width (p : engine.Params) (fr : engine.Frame ℝ) :
    (p.radians (α := ℝ) "width" = .ok none → tmerczoned.build "tmerczoned" p fr = .error (.MissingArgument "width")) ∧
    (∀ s, tmerczoned.build "tmerczoned" p fr = .ok (some s) →
      ∃ w : ℝ, p.radians "width" = .ok (some w) ∧ 0 < w) := by
  unfold tmerczoned.build
  rw [ite_eq_right (by simp)]
  unfold tmerczoned.build_zoned
  constructor
  · intro h; rw [h]; rfl
  · intro s h
    cases hw : p.radians (α := ℝ) "width" with
    | error e => rw [hw] at h; cases h
    | ok o =>
      cases o with
      | none => rw [hw] at h; cases h
      | some w =>
        refine ⟨w, rfl, ?_⟩
        by_contra hn
        rw [hw] at h
        have h2 : ¬ ((Num.isFinite w) = true ∧ w > (0.0 : ℝ)) := by
          rintro ⟨-, h3⟩; exact hn (by have : (0.0 : ℝ) = 0 := by norm_num
                                       rw [this] at h3; exact h3)
        dsimp only [bind, Except.bind] at h
        rw [ite_eq_left h2] at h
        cases h

/-- `hourglass`: a shape `+n` or a scale `+s` that is there and is not above zero is refused, by its name; without the
word it is 1. -/
theorem q6_hourglass_build (p : engine.Params) (fr : engine.Frame ℝ) (s : engine.Step ℝ)
    (h : hourglass.build "hourglass" p fr = .ok (some s)) :
    ∃ n t : ℝ, 0 < n ∧ 0 < t ∧ hourglass.positive_param p "n" = .ok n ∧ hourglass.positive_param p "s" = .ok t ∧
      ∃ q : hourglass.Hourglass ℝ, s = engine.classic_step fr (hourglass.Hourglass.toKernel q) ∧
        q.n = n ∧ q.np1 = n + 1 ∧ q.sqrts = √t ∧ 0 < q.sqrts ∧
        (q.ellips = false → q.qp = 2 ∧ q.l = √(Real.pi * (n + 1) / n) ∧ 0 < q.l) := by
  have pos : ∀ k (v : ℝ), hourglass.positive_param p k = .ok v → 0 < v := by
    intro k v hv
    have key : ∀ w : ℝ, (if w ≤ (0.0 : ℝ) then throw (engine.CreateError.IllegalValue k) else pure w :
        Except engine.CreateError ℝ) = .ok v → 0 < v := by
      intro w hw
      split at hw
      · cases hw
      · next hn => cases hw; have : (0.0 : ℝ) = 0 := by norm_num
                   rw [this] at hn; exact not_le.1 hn
    unfold hourglass.positive_param at hv
    dsimp only at hv
    split at hv
    · cases hq : p.number (α := ℝ) k with
      | error e => rw [hq] at hv; cases hv
      | ok o => rw [hq] at hv; exact key _ hv
    · exact key _ hv
  unfold hourglass.build at h
  rw [ite_eq_right (by simp)] at h
  cases hn : hourglass.positive_param (α := ℝ) p "n" with
  | error e => rw [hn] at h; cases h
  | ok n =>
    cases ht : hourglass.positive_param (α := ℝ) p "s" with
    | error e => rw [hn, ht] at h; cases h
    | ok t =>
      have n0 := pos _ _ hn
      have t0 := pos _ _ ht
      refine ⟨n, t, n0, t0, rfl, rfl, ?_⟩
      rw [hn, ht] at h
      have key : ∀ i : ℤ, (some (engine.classic_step fr (hourglass.Hourglass.toKernel
          (match (if ¬ Num.eq (ellipsoid.Ellipsoid.e' fr.earth) (0.0 : ℝ) then
              (Num.sqrt (((Rs.fracPi2 * (n + 1.0)) / n) * ((1.0 : ℝ) + ((ellipsoid.Ellipsoid.one_es fr.earth) /
                (ellipsoid.Ellipsoid.e' fr.earth)) * Num.atanh (ellipsoid.Ellipsoid.e' fr.earth))),
                projmath.authalic_q (1.0 : ℝ) (ellipsoid.Ellipsoid.e' fr.earth) (ellipsoid.Ellipsoid.one_es fr.earth), true)
              else (Num.sqrt ((Num.pi * (n + 1.0)) / n), (2.0 : ℝ), false) : ℝ × ℝ × Bool) with
          | (l, qp, ellips) => (⟨n, n + 1.0, Num.sqrt t, l, Num.powf l ((n - 1.0) / n), Num.powf l (1.0 - n), qp, i,
              ellips, ellipsoid.Ellipsoid.n' fr.earth, ellipsoid.Ellipsoid.e' fr.earth,
              ellipsoid.Ellipsoid.es' fr.earth, ellipsoid.Ellipsoid.one_es fr.earth⟩ :
                hourglass.Hourglass ℝ)))) = some s) →
          ∃ q : hourglass.Hourglass ℝ, s = engine.classic_step fr (hourglass.Hourglass.toKernel q) ∧
            q.n = n ∧ q.np1 = n + 1 ∧ q.sqrts = √t ∧ 0 < q.sqrts ∧
            (q.ellips = false → q.qp = 2 ∧ q.l = √(Real.pi * (n + 1) / n) ∧ 0 < q.l) := by
        intro i hi
        have one : (1.0 : ℝ) = 1 := by norm_num
        have two : (2.0 : ℝ) = 2 := by norm_num
        refine ⟨_, (Option.some.inj hi).symm, ?_⟩
        by_cases he : Num.eq (ellipsoid.Ellipsoid.e' fr.earth) (0.0 : ℝ)
        · rw [ite_eq_right (not_not_intro he)]
          refine ⟨rfl, by show n + (1.0 : ℝ) = _; rw [one], rfl, Real.sqrt_pos.2 t0, fun _ => ⟨two, ?_, ?_⟩⟩
          · show √(Real.pi * (n + (1.0 : ℝ)) / n) = _
            rw [one]
          · refine Real.sqrt_pos.2 ?_
            show 0 < Real.pi * (n + (1.0 : ℝ)) / n
            rw [one]; have := Real.pi_pos; positivity
        · rw [ite_eq_left he]
          exact ⟨rfl, by show n + (1.0 : ℝ) = _; rw [one], rfl, Real.sqrt_pos.2 t0, fun h => by cases h⟩
      dsimp only [bind, Except.bind] at h
      split at h
      · cases hq : p.integer (α := ℝ) "outinvalid" with
        | error e => rw [hq] at h; cases h
        | ok o =>
          rw [hq] at h
          refine key (o.getD 0) ?_
          exact Except.ok.inj h
      · refine key 1 ?_
        exact Except.ok.inj h

/-- `col_urban` is refused exactly when `+h_0` cannot be read. The height is stored in radii of the ellipsoid, and
at sea level, which is what no `+h_0` means, the scales of the plane are 1. -/
theorem q6_col_urban_build (p : engine.Params) (fr : engine.Frame ℝ) :
    (∀ e, col_urban.build "col_urban" p fr = .error e ↔ p.number (α := ℝ) "h_0" = .error e) ∧
    (∀ s h, col_urban.build "col_urban" p fr = .ok (some s) → p.number (α := ℝ) "h_0" = .ok h →
      ∃ u : col_urban.Urban ℝ, s = engine.classic_step fr (col_urban.Urban.toKernel u) ∧ u.phi0 = fr.phi0 ∧
        u.h0 = h.getD 0 / fr.earth.a' ∧
        (h = none → u.h0 = 0 ∧ u.a_coeff = 1 ∧ u.c_coeff = 1 ∧ u.d_coeff = u.rho0)) := by
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold col_urban.build
  rw [ite_eq_right (by simp)]
  cases hn : p.number (α := ℝ) "h_0" with
  | error e => exact ⟨fun e' => ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩, fun s h hs hh => by cases hh⟩
  | ok o =>
    refine ⟨fun e' => ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun s h hs hh => ?_⟩
    cases hh
    refine ⟨_, (Option.some.inj (Except.ok.inj hs)).symm, rfl, ?_, ?_⟩
    · show o.getD (0.0 : ℝ) / _ = _
      rw [zero]
    · rintro rfl
      have h0 : (Option.getD none (0.0 : ℝ)) / fr.earth.a' = 0 := by
        show (0.0 : ℝ) / _ = 0
        rw [zero, zero_div]
      refine ⟨h0, ?_, ?_, ?_⟩
      · show (1.0 : ℝ) + (Option.getD none (0.0 : ℝ)) / fr.earth.a' / _ = 1
        rw [h0, zero_div, one, add_zero]
      · show (1.0 : ℝ) + (Option.getD none (0.0 : ℝ)) / fr.earth.a' = 1
        rw [h0, one, add_zero]
      · show _ * ((1.0 : ℝ) + (Option.getD none (0.0 : ℝ)) / fr.earth.a' / _) = _
        rw [h0, zero_div, one, add_zero, mul_one]

end ProjModel.Gen.projections
