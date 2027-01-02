import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s04

/-! # The ellipsoid that `+R`, `+a`, `+b`, `+rf`, `+f`, `+e`, `+es` build -/

namespace ProjProofs.BuildK3

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

private theorem z0 : (0.0 : ℝ) = 0 := by norm_num
private theorem o1 : (1.0 : ℝ) = 1 := by norm_num

/-- The frame's ellipsoid has semi-axes `a` and `b` in metres, and a given `+pm` is its prime meridian. -/
def Built (r : Except FactoryError (GeodeticReferenceFrame ℝ)) (a b : ℝ) (pm : Option (PrimeMeridian ℝ)) : Prop :=
  ∃ frame, r = .ok frame ∧ (Ellipsoid.semi_major_axis frame.ellipsoid).si_value = a ∧
    (Ellipsoid.computed_semi_minor_axis frame.ellipsoid).si_value = b ∧
    ∀ m, pm = some m → frame.prime_meridian = m

private theorem two_axis_built (a b : ℝ) (m : Option (PrimeMeridian ℝ)) :
    Built (.ok (frame_from_ellipsoid (identified_ellipsoid a (Shape.TwoAxis b)) m)) a b m := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_two_axis, Ellipsoid.create, Ellipsoid.semi_major_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, z0, o1]
  · simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_two_axis, Ellipsoid.create, Ellipsoid.computed_semi_minor_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, z0, o1]
  · intro pm h
    subst h
    simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, meridian_for]

private theorem flat_built (a rf : ℝ) (m : Option (PrimeMeridian ℝ)) :
    Built (.ok (frame_from_ellipsoid (identified_ellipsoid a (Shape.Flattened rf)) m)) a
      (if rf = 0 then a else a * (1 - 1 / rf)) m := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.semi_major_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, z0, o1]
  · by_cases h : rf = 0 <;>
    simp [h, frame_from_ellipsoid, GeodeticReferenceFrame.create, identified_ellipsoid, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.computed_semi_minor_axis,
      Ellipsoid.inverse_flattening', Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_eq, num_ofScientific, z0, o1]
  · intro pm h
    subst h
    simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, meridian_for]

private theorem sphere_built (a : ℝ) (m : Option (PrimeMeridian ℝ)) :
    Built (.ok (frame_from_ellipsoid (sphere "unknown" a) m)) a a m := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, sphere, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.semi_major_axis, Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_ofScientific, z0, o1]
  · simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, sphere, Id.run, pure,
      Ellipsoid.create_flattened_sphere, Ellipsoid.create, Ellipsoid.computed_semi_minor_axis,
      Ellipsoid.inverse_flattening', Measure.si_value,
      Measure.length, UnitOfMeasure.metre, UnitOfMeasure.new, num_eq, num_ofScientific, z0, o1]
  · intro pm h
    subst h
    simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, meridian_for]

/-- `+R` wins over `+datum`, `+ellps`, `+a` and every shape key: a sphere of that radius. -/
theorem radius_wins (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (R : ℝ)
    (hm : prime_meridian_from_proj t = .ok m) (hR : (token (α := ℝ) t "R").isEmpty = false)
    (hp : parse_proj_number (token (α := ℝ) t "R") "Invalid R value" = .ok R) :
    Built (datum_from_proj t) R R m := by
  have : datum_from_proj t = .ok (frame_from_ellipsoid (sphere "unknown" R) m) := by
    unfold datum_from_proj
    simp [hm, hR, hp, bind, Except.bind, pure, Except.pure]
  rw [this]; exact sphere_built R m

/-- No `+R`, `+datum` or `+ellps`: the shape comes from the numbers alone. -/
structure Bare (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) : Prop where
  pm : prime_meridian_from_proj t = .ok m
  R : token (α := ℝ) t "R" = ""
  datum : token (α := ℝ) t "datum" = ""
  ellps : token (α := ℝ) t "ellps" = ""

/-- `+a` is read as the positive number `a`. -/
structure HasA (t : Array (String × String)) (a : ℝ) : Prop where
  text : (token (α := ℝ) t "a").isEmpty = false
  value : parse_proj_number (token (α := ℝ) t "a") "Invalid a value" = .ok a
  pos : 0 < a

/-- `+a +b`: the two axes as written, whatever `+rf`, `+f`, `+e`, `+es` say. -/
theorem two_axes (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (a b : ℝ)
    (h : Bare t m) (ha : HasA t a) (hb : (token (α := ℝ) t "b").isEmpty = false)
    (hp : parse_proj_number (token (α := ℝ) t "b") "Invalid b value" = .ok b) :
    Built (datum_from_proj t) a b m := by
  have : datum_from_proj t = .ok (frame_from_ellipsoid (identified_ellipsoid a (Shape.TwoAxis b)) m) := by
    unfold datum_from_proj
    have p := ha.pos
    norm_num [h.pm, h.R, h.datum, h.ellps, ha.text, ha.value, p, hb, hp, bind, Except.bind, pure,
      Except.pure, String.isEmpty_iff]
  rw [this]; exact two_axis_built a b m

/-- `+a +rf` without `+b`: the semi-minor axis is `a (1 - 1/rf)`, and `rf = 0` is a sphere. `+f`, `+e`, `+es`
are not read. -/
theorem inverse_flattening_given (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (a rf : ℝ)
    (h : Bare t m) (ha : HasA t a) (hb : token (α := ℝ) t "b" = "")
    (hr : (token (α := ℝ) t "rf").isEmpty = false)
    (hp : parse_proj_number (token (α := ℝ) t "rf") "Invalid rf value" = .ok rf) :
    Built (datum_from_proj t) a (if rf = 0 then a else a * (1 - 1 / rf)) m := by
  have : datum_from_proj t = .ok (frame_from_ellipsoid (identified_ellipsoid a (Shape.Flattened rf)) m) := by
    unfold datum_from_proj
    have p := ha.pos
    norm_num [h.pm, h.R, h.datum, h.ellps, ha.text, ha.value, p, hb, hr, hp, bind, Except.bind, pure,
      Except.pure, String.isEmpty_iff, num_ofScientific, z0, o1]
  rw [this]; exact flat_built a rf m

/-- `+a +f` without `+b` or `+rf`: the semi-minor axis is `a (1 - f)`. -/
theorem flattening_given (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (a f : ℝ)
    (h : Bare t m) (ha : HasA t a) (hb : token (α := ℝ) t "b" = "") (hr : token (α := ℝ) t "rf" = "")
    (hf : (token (α := ℝ) t "f").isEmpty = false)
    (hp : parse_proj_number (token (α := ℝ) t "f") "Invalid f value" = .ok f) :
    Built (datum_from_proj t) a (a * (1 - f)) m := by
  have : datum_from_proj t = .ok (frame_from_ellipsoid
      (identified_ellipsoid a (Shape.Flattened (inverse_flattening_of f))) m) := by
    unfold datum_from_proj
    have p := ha.pos
    norm_num [h.pm, h.R, h.datum, h.ellps, ha.text, ha.value, p, hb, hr, hf, hp, bind, Except.bind,
      pure, Except.pure, String.isEmpty_iff, num_ofScientific, z0, o1]
  rw [this]
  have e : a * (1 - f) = (if inverse_flattening_of f = 0 then a else a * (1 - 1 / inverse_flattening_of f)) := by
    by_cases h0 : f = 0
    · simp [inverse_flattening_of, h0, num_eq, num_ofScientific, z0, o1]
    · simp [inverse_flattening_of, h0, num_eq, num_ofScientific, z0, o1]
  rw [e]; exact flat_built a _ m

private theorem through_flattening (a s : ℝ) :
    a * s = (if inverse_flattening_of (1 - s) = 0 then a else a * (1 - 1 / inverse_flattening_of (1 - s))) := by
  by_cases h0 : 1 - s = 0
  · have : s = 1 := by linarith
    simp [inverse_flattening_of, this, num_eq, num_ofScientific, z0, o1]
  · simp [inverse_flattening_of, h0, num_eq, num_ofScientific, z0, o1]

/-- `+a +es` alone: `b = a √(1 - es)`, so the built ellipsoid has squared eccentricity `es` when `es ≤ 1`. -/
theorem squared_eccentricity_given (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (a es : ℝ)
    (h : Bare t m) (ha : HasA t a) (hb : token (α := ℝ) t "b" = "") (hr : token (α := ℝ) t "rf" = "")
    (hf : token (α := ℝ) t "f" = "") (he : token (α := ℝ) t "e" = "")
    (hs : (token (α := ℝ) t "es").isEmpty = false)
    (hp : parse_proj_number (token (α := ℝ) t "es") "Invalid es value" = .ok es) (h1 : es ≤ 1) :
    Built (datum_from_proj t) a (a * √(1 - es)) m ∧ (a * √(1 - es)) ^ 2 = a ^ 2 * (1 - es) := by
  refine ⟨?_, by rw [mul_pow, Real.sq_sqrt (by linarith)]⟩
  have : datum_from_proj t = .ok (frame_from_ellipsoid
      (identified_ellipsoid a (Shape.Flattened (inverse_flattening_of (1 - √(1 - es))))) m) := by
    unfold datum_from_proj
    have p := ha.pos
    norm_num [h.pm, h.R, h.datum, h.ellps, ha.text, ha.value, p, hb, hr, hf, he, hs, hp, bind,
      Except.bind, pure, Except.pure, String.isEmpty_iff, num_ofScientific, z0, o1, num_sqrt]
  rw [this, through_flattening a]; exact flat_built a _ m

/-- `+a +e` without `+b`, `+rf`, `+f`: `b = a √(1 - e²)`. -/
theorem eccentricity_given (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (a e : ℝ)
    (h : Bare t m) (ha : HasA t a) (hb : token (α := ℝ) t "b" = "") (hr : token (α := ℝ) t "rf" = "")
    (hf : token (α := ℝ) t "f" = "") (he : (token (α := ℝ) t "e").isEmpty = false)
    (hp : parse_proj_number (token (α := ℝ) t "e") "Invalid e value" = .ok e) :
    Built (datum_from_proj t) a (a * √(1 - e ^ 2)) m := by
  have : datum_from_proj t = .ok (frame_from_ellipsoid
      (identified_ellipsoid a (Shape.Flattened (inverse_flattening_of (1 - √(1 - e ^ 2))))) m) := by
    unfold datum_from_proj
    have p := ha.pos
    norm_num [h.pm, h.R, h.datum, h.ellps, ha.text, ha.value, p, hb, hr, hf, he, hp, bind,
      Except.bind, pure, Except.pure, String.isEmpty_iff, num_ofScientific, z0, o1, num_cos, num_asin,
      Real.cos_arcsin]
  rw [this, through_flattening a]; exact flat_built a _ m

/-- `+a` with no shape key is a sphere of radius `a`. -/
theorem a_alone (t : Array (String × String)) (m : Option (PrimeMeridian ℝ)) (a : ℝ)
    (h : Bare t m) (ha : HasA t a) (hb : token (α := ℝ) t "b" = "") (hr : token (α := ℝ) t "rf" = "")
    (hf : token (α := ℝ) t "f" = "") (he : token (α := ℝ) t "e" = "") (hs : token (α := ℝ) t "es" = "") :
    Built (datum_from_proj t) a a m := by
  have : datum_from_proj t = .ok (frame_from_ellipsoid (sphere "unknown" a) m) := by
    unfold datum_from_proj
    have p := ha.pos
    norm_num [h.pm, h.R, h.datum, h.ellps, ha.text, ha.value, p, hb, hr, hf, he, hs, bind,
      Except.bind, pure, Except.pure, String.isEmpty_iff, num_ofScientific, z0, o1]
  rw [this]; exact sphere_built a m

/-- A shape key without `+a` is refused, not silently replaced by a default ellipsoid. -/
theorem shape_without_a_refused (t : Array (String × String)) (m : Option (PrimeMeridian ℝ))
    (h : Bare t m) (ha : token (α := ℝ) t "a" = "")
    (hk : token (α := ℝ) t "b" ≠ "" ∨ token (α := ℝ) t "rf" ≠ "" ∨ token (α := ℝ) t "f" ≠ "" ∨
      token (α := ℝ) t "e" ≠ "" ∨ token (α := ℝ) t "es" ≠ "") :
    ∃ key ∈ ["b", "rf", "f", "e", "es"], token (α := ℝ) t key ≠ "" ∧
      datum_from_proj (α := ℝ) t = .error (.Invalid (key ++ " found, but a missing")) := by
  have n1 : ¬ (0 : ℝ) < -1 := by norm_num
  unfold datum_from_proj
  by_cases hb : token (α := ℝ) t "b" = ""
  swap
  · refine ⟨"b", by simp, hb, ?_⟩
    norm_num [h.pm, h.R, h.datum, h.ellps, ha, hb, n1, bind, Except.bind, pure, Except.pure,
      String.isEmpty_iff, num_ofScientific, z0, o1, ← Array.forIn_toList, throw, throwThe, MonadExceptOf.throw]
  by_cases hr : token (α := ℝ) t "rf" = ""
  swap
  · refine ⟨"rf", by simp, hr, ?_⟩
    norm_num [h.pm, h.R, h.datum, h.ellps, ha, hb, hr, n1, bind, Except.bind, pure, Except.pure,
      String.isEmpty_iff, num_ofScientific, z0, o1, ← Array.forIn_toList, throw, throwThe, MonadExceptOf.throw]
  by_cases hf : token (α := ℝ) t "f" = ""
  swap
  · refine ⟨"f", by simp, hf, ?_⟩
    norm_num [h.pm, h.R, h.datum, h.ellps, ha, hb, hr, hf, n1, bind, Except.bind, pure, Except.pure,
      String.isEmpty_iff, num_ofScientific, z0, o1, ← Array.forIn_toList, throw, throwThe, MonadExceptOf.throw]
  by_cases he : token (α := ℝ) t "e" = ""
  swap
  · refine ⟨"e", by simp, he, ?_⟩
    norm_num [h.pm, h.R, h.datum, h.ellps, ha, hb, hr, hf, he, n1, bind, Except.bind, pure, Except.pure,
      String.isEmpty_iff, num_ofScientific, z0, o1, ← Array.forIn_toList, throw, throwThe, MonadExceptOf.throw]
  have hs : token (α := ℝ) t "es" ≠ "" := by
    rcases hk with k | k | k | k | k
    exacts [absurd hb k, absurd hr k, absurd hf k, absurd he k, k]
  refine ⟨"es", by simp, hs, ?_⟩
  norm_num [h.pm, h.R, h.datum, h.ellps, ha, hb, hr, hf, he, hs, n1, bind, Except.bind, pure, Except.pure,
    String.isEmpty_iff, num_ofScientific, z0, o1, ← Array.forIn_toList, throw, throwThe, MonadExceptOf.throw]

/-- With no ellipsoid key at all the datum is WGS 84 itself; a given `+pm` replaces its prime meridian. -/
theorem no_shape_is_wgs84 (t : Array (String × String)) (m : Option (PrimeMeridian ℝ))
    (h : Bare t m) (ha : token (α := ℝ) t "a" = "") (hb : token (α := ℝ) t "b" = "")
    (hr : token (α := ℝ) t "rf" = "") (hf : token (α := ℝ) t "f" = "") (he : token (α := ℝ) t "e" = "")
    (hs : token (α := ℝ) t "es" = "") :
    ∃ frame, datum_from_proj (α := ℝ) t = .ok frame ∧ frame.ellipsoid.semi_major.value = 6378137 ∧
      frame.ellipsoid.inverse_flattening = some 298.257223563 ∧
      frame.prime_meridian = m.getD (GeodeticReferenceFrame.epsg_6326 (α := ℝ)).prime_meridian := by
  have n1 : ¬ (0 : ℝ) < -1 := by norm_num
  have : datum_from_proj (α := ℝ) t = .ok (override_meridian GeodeticReferenceFrame.epsg_6326 m) := by
    unfold datum_from_proj
    norm_num [h.pm, h.R, h.datum, h.ellps, ha, hb, hr, hf, he, hs, n1, bind, Except.bind, pure, Except.pure,
      String.isEmpty_iff, num_ofScientific, z0, o1, ← Array.forIn_toList, throw, throwThe, MonadExceptOf.throw]
  refine ⟨_, this, ?_, ?_, ?_⟩ <;> cases m <;>
    norm_num [override_meridian, GeodeticReferenceFrame.create, GeodeticReferenceFrame.ellipsoid',
      GeodeticReferenceFrame.epsg_6326, GeodeticReferenceFrame.epsg, Ellipsoid.wgs84, Ellipsoid.flattened, Ellipsoid.create_flattened_sphere,
      Ellipsoid.create, Ellipsoid.name, Identified.named, Identified.with_id, Measure.length, num_eq,
      num_ofScientific, z0]

end ProjProofs.BuildK3
