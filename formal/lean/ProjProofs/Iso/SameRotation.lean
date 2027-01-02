import ProjProofs.Iso.ChoiceAxes
import ProjProofs.Iso.ChoiceGeodetic
import ProjProofs.LemmasB

/-! # `geodetic_ops`: the longitude rotation between prime meridians, its value and sign -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.geodetic_ops.Same

open LotC Gen.iso19111.model Gen.iso19111.equiv Gen.iso19111.geodetic_ops

/-- Whatever units the two meridians are written in, the offset, read in SI, is source minus target longitude. -/
theorem prime_meridian_offset_si (s t : Crs ℝ) (o : Measure ℝ) (h : prime_meridian_offset s t = some o) :
    ∃ f g, geodetic_frame s = some f ∧ geodetic_frame t = some g ∧
      o.si_value = f.prime_meridian'.longitude'.si_value - g.prime_meridian'.longitude'.si_value := by
  unfold prime_meridian_offset at h
  cases a : geodetic_frame s with
  | none => simp [a] at h
  | some f =>
    cases b : geodetic_frame t with
    | none => simp [a, b] at h
    | some g =>
      refine ⟨f, g, rfl, rfl, ?_⟩
      simp only [a, b, Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h with u
      · cases h
        have e : f.prime_meridian'.longitude'.unit'.conversion_to_si = g.prime_meridian'.longitude'.unit'.conversion_to_si :=
          u.2
        change (f.prime_meridian'.longitude'.value - g.prime_meridian'.longitude'.value) *
            f.prime_meridian'.longitude'.unit.factor =
          f.prime_meridian'.longitude'.value * f.prime_meridian'.longitude'.unit.factor -
            g.prime_meridian'.longitude'.value * g.prime_meridian'.longitude'.unit.factor
        change f.prime_meridian'.longitude'.unit.factor = g.prime_meridian'.longitude'.unit.factor at e
        rw [e]; ring
      · cases h
        have d : (UnitOfMeasure.degree : UnitOfMeasure ℝ).factor ≠ 0 := by
          show (Real.pi : ℝ) / 180.0 ≠ 0
          have := Real.pi_pos
          exact div_ne_zero this.ne' (by norm_num)
        show (_ / (UnitOfMeasure.degree : UnitOfMeasure ℝ).factor - _ / (UnitOfMeasure.degree : UnitOfMeasure ℝ).factor) *
          (UnitOfMeasure.degree : UnitOfMeasure ℝ).factor = _
        rw [sub_mul, div_mul_cancel₀ _ d, div_mul_cancel₀ _ d]
        rfl

/-- The reverse direction gets the opposite rotation, so there and back is the identity. -/
theorem rotation_reverses (s t : Crs ℝ) (o p : Measure ℝ) (h : prime_meridian_offset s t = some o)
    (k : prime_meridian_offset t s = some p) : p.si_value = -o.si_value := by
  obtain ⟨f, g, a, b, e⟩ := prime_meridian_offset_si s t o h
  obtain ⟨f', g', a', b', e'⟩ := prime_meridian_offset_si t s p k
  rw [a] at b'; rw [b] at a'; cases a'; cases b'
  rw [e, e']; ring

private theorem snd_map (p : Array Gen.iso19111.parammap.ParamMap) (v : Array (ParameterValue ℝ)) (h : v.size = p.size)
    (f : Gen.iso19111.parammap.ParamMap × ParameterValue ℝ → Parameter ℝ) (hf : ∀ x, (f x).value = x.2) :
    ((p.zip v).map f).map (fun q => q.value) = v := by
  apply Array.ext
  · simp [h]
  · intro i h1 h2
    simp [hf]

/-- A transformation built from an EPSG method code holds the given values, in order. -/
theorem from_code_values (props : Gen.iso19111.buildop.OpProps) (s t : Crs ℝ) (code : ℤ) (v : Array (ParameterValue ℝ))
    (d : ObjectDomain ℝ) (op : Transformation ℝ) (h : Transformation.create_from_code props s t code v d = .ok op) :
    op.parameters.map (fun q => q.value) = v := by
  unfold Transformation.create_from_code at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨a, b⟩, k, h⟩ := bind_eq_ok h
  cases h
  show b.map (fun q => q.value) = v
  unfold Gen.iso19111.buildop.mapped_method at k
  dsimp only at k
  split_ifs at k with n <;> simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, reduceCtorEq] at k <;>
    (cases k; exact snd_map _ _ (Int.ofNat.inj (not_ne_iff.mp n)) _ (fun _ => rfl))

/-- The longitude rotation has exactly one parameter, the offset handed to it, and claims 0 m of accuracy and no
ballpark. -/
theorem longitude_rotation_spec (name : String) (s t : Crs ℝ) (o : Measure ℝ) (op : Transformation ℝ)
    (h : longitude_rotation name s t o = .ok op) :
    op.parameters.map (fun q => q.value) = #[ParameterValue.Measure o] ∧ op.accuracy = some 0 ∧ op.ballpark = false := by
  unfold longitude_rotation at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have v := from_code_values _ _ _ _ _ _ _ hr
  have b := (from_code_spec _ _ _ _ _ _ _ hr).2.2
  cases h
  have z : (0.0 : ℝ) = 0 := by norm_num
  exact ⟨v, congrArg some z, b⟩

/-- The geocentric translation is three zero lengths: on different datums the coordinates pass unchanged. -/
theorem geocentric_translation_zero (s t : Crs ℝ) (rule : BallparkRule) (op : Transformation ℝ)
    (h : geocentric_translation s t rule = .ok op) :
    op.parameters.map (fun q => q.value) = Array.replicate 3 (ParameterValue.length 0) := by
  unfold geocentric_translation at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have v := from_code_values _ _ _ _ _ _ _ ho
  have z : (0.0 : ℝ) = 0 := by norm_num
  rw [z] at v
  split_ifs at h <;> cases h <;> exact v

/-- The intermediate CRS of a rotation takes the ellipsoid of the first CRS and the prime meridian of the second, so the
offset step beside it changes no meridian and the rotation changes no ellipsoid. -/
theorem altered_prime_meridian_frame (c other : Crs ℝ) (shape x : GeographicCRS ℝ)
    (h : altered_prime_meridian c other shape = .ok x) :
    ∃ f g, geodetic_frame c = some f ∧ geodetic_frame other = some g ∧
      ∃ d, geodetic_frame (.Geographic x) = some d ∧ d.ellipsoid = f.ellipsoid ∧ d.prime_meridian = g.prime_meridian ∧
        x.coordinate_system = shape.coordinate_system := by
  unfold altered_prime_meridian at h
  cases a : geodetic_frame c with
  | none => simp [a, throw, throwThe, MonadExceptOf.throw] at h
  | some f =>
    cases b : geodetic_frame other with
    | none => simp [a, b, throw, throwThe, MonadExceptOf.throw] at h
    | some g =>
      refine ⟨f, g, rfl, rfl, ?_⟩
      simp only [a, b] at h
      unfold GeographicCRS.create at h
      simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
      cases h
      exact ⟨_, rfl, rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.geodetic_ops.Same
