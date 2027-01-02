import ProjProofs.LemmasC
import ProjProofs.LemmasA
import ProjModel.Gen.engine.datum_ops.helmert_batch.s00
import ProjModel.Gen.engine.cart_batch.s01
import ProjModel.Gen.projections.nzmg.s02
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.laea.s00
import ProjModel.Gen.crs.s15

/-! # What is left: the rows of the Helmert batch, `nzmg`, `wink2`, and the frame that `+towgs84` puts around -/

namespace ProjModel.Gen

/-- In a batch, a Helmert transformation whose matrix is a rotation and whose scale is not zero is undone exactly, row
by row, by the inverse batch. -/
theorem q6_helmert_rows (f : engine.datum_ops.helmert_batch.Fixed ℝ) (hk : f.factor ≠ 0)
    (a b c d e g h i j : ℝ) (hm : f.matrix = #[#[a, b, c], #[d, e, g], #[h, i, j]])
    (h1 : a ^ 2 + d ^ 2 + h ^ 2 = 1) (h2 : b ^ 2 + e ^ 2 + i ^ 2 = 1) (h3 : c ^ 2 + g ^ 2 + j ^ 2 = 1)
    (h4 : a * b + d * e + h * i = 0) (h5 : a * c + d * g + h * j = 0) (h6 : b * c + e * g + i * j = 0) (x y z : ℝ) :
    let p := engine.datum_ops.helmert_batch.Forward.point ⟨f⟩ x y z
    engine.datum_ops.helmert_batch.Inverse.point ⟨f⟩ p.1 p.2.1 p.2.2 = (x, y, z) := by
  obtain ⟨m, k, t, r⟩ := f
  dsimp only at hm hk
  subst hm
  show (_, _, _) = _
  have L : ∀ u v w p q s : ℝ,
      (a * u + b * v + c * w = p ∧ d * u + e * v + g * w = q ∧ h * u + i * v + j * w = s) →
      a * p + d * q + h * s = u ∧ b * p + e * q + i * s = v ∧ c * p + g * q + j * s = w := by
    rintro u v w p q s ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination u * h1 + v * h4 + w * h5
    · linear_combination u * h4 + v * h2 + w * h6
    · linear_combination u * h5 + v * h6 + w * h3
  have K : ∀ s q : ℝ, (k * s + q - q) / k = s := by intro s q; field_simp; ring
  obtain ⟨l1, l2, l3⟩ := L (x - Rs.idx r 0) (y - Rs.idx r 1) (z - Rs.idx r 2) _ _ _ ⟨rfl, rfl, rfl⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show a * ((k * _ + Rs.idx t 0 - Rs.idx t 0) / k) + d * ((k * _ + Rs.idx t 1 - Rs.idx t 1) / k) +
      h * ((k * _ + Rs.idx t 2 - Rs.idx t 2) / k) + Rs.idx r 0 = x
    rw [K, K, K]
    exact (congrArg (· + Rs.idx r 0) l1).trans (sub_add_cancel _ _)
  · show b * ((k * _ + Rs.idx t 0 - Rs.idx t 0) / k) + e * ((k * _ + Rs.idx t 1 - Rs.idx t 1) / k) +
      i * ((k * _ + Rs.idx t 2 - Rs.idx t 2) / k) + Rs.idx r 1 = y
    rw [K, K, K]
    exact (congrArg (· + Rs.idx r 1) l2).trans (sub_add_cancel _ _)
  · show c * ((k * _ + Rs.idx t 0 - Rs.idx t 0) / k) + g * ((k * _ + Rs.idx t 1 - Rs.idx t 1) / k) +
      j * ((k * _ + Rs.idx t 2 - Rs.idx t 2) / k) + Rs.idx r 2 = z
    rw [K, K, K]
    exact (congrArg (· + Rs.idx r 2) l3).trans (sub_add_cancel _ _)

/-- `nzmg` has its own origin and its own false origin: `+lon_0`, `+lat_0`, `+x_0`, `+y_0` and `+k_0` change nothing to a
map place, both ways, and the central meridian given to a caller is the one of New Zealand, 173° E. -/
theorem q6_nzmg_origin {α : Type} [Num α] (p : engine.Params) (fr : engine.Frame α) (l b x y k : α)
    (c : engine.Coord α) (s t : engine.Step α) (hs : projections.nzmg.build "nzmg" p fr = .ok (some s))
    (ht : projections.nzmg.build "nzmg" p { fr with lam0 := l, phi0 := b, x0 := x, y0 := y, k0 := k } = .ok (some t)) :
    t.forward c = s.forward c ∧ t.inverse c = s.inverse c ∧
      ∃ u, s.unit_projection = some u ∧ u.forward.lam0 = Rs.toRadians 173.0 := by
  cases hs; cases ht
  exact ⟨rfl, rfl, _, rfl, rfl⟩

/-- When Newton does not end near a pole, `wink2` takes the angle of the pole from a series: at the pole itself the
angle is exactly a right one, so the pole is drawn at its height. -/
theorem q6_wink2_pole : projections.sphere2.wink2_polar_angle (Real.pi / 2) = Real.pi / 2 := by
  unfold projections.sphere2.wink2_polar_angle
  have h0 : (Num.sin ((0.5 : ℝ) * ((Rs.fracPi2 : ℝ) - Real.pi / 2)) : ℝ) = 0 := by
    rw [fracPi2_real, sub_self, mul_zero]; exact Real.sin_zero
  have c0 : (Num.cbrt (0 : ℝ) : ℝ) = 0 := by
    show SignType.sign (0 : ℝ) * |(0 : ℝ)| ^ (1 / 3 : ℝ) = 0
    simp
  dsimp only
  rw [h0]
  simp only [mul_zero, c0, LotC.range4, ← Array.forIn_toList, List.forIn_cons, num_eq, LotC.zero_lit, ite_true,
    Id.run, bind, pure, fracPi2_real, sub_zero]

private theorem q6_ite {E B : Type} {c : Prop} [Decidable c] {x y : Except E B} {w : B}
    (h : (if c then x else y) = .ok w) : x = .ok w ∨ y = .ok w := by
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- The step that `+towgs84`, `+nadgrids`, `+geoidgrids` and `+axis` put around a projection shows from outside what
the projection shows: what it reads and gives, its ellipsoid, its unit, its need of the pipeline stack and its kernel,
for any depth of the calls that build the grids. -/
theorem q6_legacy_wrap_shows {α : Type} [Num α] (rec' : Unit → crs.ignf_definition.Cycle α) (n : String)
    (s w : engine.Step α) (p : engine.Params) (fr : engine.Frame α)
    (h : engine.legacy.wrap.once rec' n s p fr = .ok w) :
    w.input_kind = s.input_kind ∧ w.output_kind = s.output_kind ∧ w.distance_ellipsoid = s.distance_ellipsoid ∧
    w.output_to_metre = s.output_to_metre ∧ w.needs_pipeline_stack = s.needs_pipeline_stack ∧
    w.unit_projection = s.unit_projection := by
  have fin : ∀ (a b d e) (pr) (en), w = engine.legacy.Legacy.toStep
      ⟨s, a, b, d, e, pr, en, s.input_kind, s.output_kind, s.distance_ellipsoid.1, s.distance_ellipsoid.2⟩ →
      w.input_kind = s.input_kind ∧ w.output_kind = s.output_kind ∧ w.distance_ellipsoid = s.distance_ellipsoid ∧
      w.output_to_metre = s.output_to_metre ∧ w.needs_pipeline_stack = s.needs_pipeline_stack ∧
      w.unit_projection = s.unit_projection := by
    rintro a b d e pr en rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold engine.legacy.wrap.once at h
  dsimp only at h
  have last : ∀ (a b d e) (pr) (en), (if n = "axisswap" then pure s else pure (engine.legacy.Legacy.toStep
      ⟨s, a, b, d, e, pr, en, s.input_kind, s.output_kind, s.distance_ellipsoid.1, s.distance_ellipsoid.2⟩) :
        Except engine.CreateError (engine.Step α)) = .ok w →
      w.input_kind = s.input_kind ∧ w.output_kind = s.output_kind ∧ w.distance_ellipsoid = s.distance_ellipsoid ∧
      w.output_to_metre = s.output_to_metre ∧ w.needs_pipeline_stack = s.needs_pipeline_stack ∧
      w.unit_projection = s.unit_projection := by
    intro a b d e pr en h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h; exact fin a b d e pr en rfl
  have axis : ∀ (a b d) (pr) (en), (match p.text (α := α) "axis" with
      | some text => if text = "enu" then
          (if n = "axisswap" then pure s else pure (engine.legacy.Legacy.toStep
            ⟨s, a, b, d, none, pr, en, s.input_kind, s.output_kind, s.distance_ellipsoid.1, s.distance_ellipsoid.2⟩))
          else (rec' ()).part0.engine_legacy_open' ("+proj=axisswap +axis=" ++ text) >>= fun e =>
            (if n = "axisswap" then pure s else pure (engine.legacy.Legacy.toStep
              ⟨s, a, b, d, some e, pr, en, s.input_kind, s.output_kind, s.distance_ellipsoid.1,
                s.distance_ellipsoid.2⟩))
      | _ => (if n = "axisswap" then pure s else pure (engine.legacy.Legacy.toStep
            ⟨s, a, b, d, none, pr, en, s.input_kind, s.output_kind, s.distance_ellipsoid.1, s.distance_ellipsoid.2⟩)) :
        Except engine.CreateError (engine.Step α)) = .ok w →
      w.input_kind = s.input_kind ∧ w.output_kind = s.output_kind ∧ w.distance_ellipsoid = s.distance_ellipsoid ∧
      w.output_to_metre = s.output_to_metre ∧ w.needs_pipeline_stack = s.needs_pipeline_stack ∧
      w.unit_projection = s.unit_projection := by
    intro a b d pr en h
    split at h
    · split at h
      · exact last _ _ _ _ _ _ h
      · obtain ⟨e, -, h⟩ := LotC.bind_eq_ok h
        exact last _ _ _ _ _ _ h
    · exact last _ _ _ _ _ _ h
  rcases q6_ite h with h | h
  · rcases q6_ite h with h | h
    · cases h
    · obtain ⟨g, -, h⟩ := LotC.bind_eq_ok h
      rcases q6_ite h with h | h
      · obtain ⟨d, -, h⟩ := LotC.bind_eq_ok h
        rcases q6_ite h with h | h
        · rcases q6_ite h with h | h
          · cases h
          · obtain ⟨v, -, h⟩ := LotC.bind_eq_ok h
            exact axis _ _ _ _ _ h
        · exact axis _ _ _ _ _ h
      · rcases q6_ite h with h | h
        · rcases q6_ite h with h | h
          · cases h
          · obtain ⟨v, -, h⟩ := LotC.bind_eq_ok h
            exact axis _ _ _ _ _ h
        · exact axis _ _ _ _ _ h
  · rcases q6_ite h with h | h
    · obtain ⟨d, -, h⟩ := LotC.bind_eq_ok h
      rcases q6_ite h with h | h
      · rcases q6_ite h with h | h
        · cases h
        · obtain ⟨v, -, h⟩ := LotC.bind_eq_ok h
          exact axis _ _ _ _ _ h
      · exact axis _ _ _ _ _ h
    · rcases q6_ite h with h | h
      · rcases q6_ite h with h | h
        · cases h
        · obtain ⟨v, -, h⟩ := LotC.bind_eq_ok h
          exact axis _ _ _ _ _ h
      · exact axis _ _ _ _ _ h

end ProjModel.Gen
