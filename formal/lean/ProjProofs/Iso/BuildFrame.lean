import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.projstring.s03

/-! # The prime meridian and the body of a frame read from a PROJ string -/

namespace ProjProofs.BuildK3

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

/-- A numeric or DMS `+pm` is kept as that many degrees, sign included. -/
theorem pm_angle_kept (t : Array (String × String)) (degrees : ℝ)
    (ht : (token (α := ℝ) t "pm").isEmpty = false)
    (ha : angular_value (α := ℝ) (token (α := ℝ) t "pm") = some degrees) :
    ∃ m, prime_meridian_from_proj (α := ℝ) t = .ok (some m) ∧ m.longitude.value = degrees ∧
      m.longitude.unit = UnitOfMeasure.degree := by
  refine ⟨prime_meridian_named "unknown" degrees, ?_, rfl, rfl⟩
  unfold prime_meridian_from_proj
  simp [ht, ha, bind, Except.bind, pure, Except.pure]

/-- `+pm` that is no angle, not `paris` and not in PROJ's list is refused: never read as Greenwich. -/
theorem pm_unknown_refused (t : Array (String × String))
    (ht : (token (α := ℝ) t "pm").isEmpty = false)
    (ha : angular_value (α := ℝ) (token (α := ℝ) t "pm") = none)
    (hp : token (α := ℝ) t "pm" ≠ "paris")
    (hl : ∀ e ∈ PRIME_MERIDIANS (α := ℝ), e.1 ≠ token (α := ℝ) t "pm") :
    prime_meridian_from_proj (α := ℝ) t =
      .error (.Invalid ("unknown pm " ++ token (α := ℝ) t "pm")) := by
  have f : (PRIME_MERIDIANS (α := ℝ)).find? (fun x => decide (x.1 = token (α := ℝ) t "pm")) = none := by
    rw [Array.find?_eq_none]
    intro x hx
    simpa using hl x hx
  unfold prime_meridian_from_proj
  simp [ht, ha, hp, f, Rs.okOr, bind, Except.bind, pure, Except.pure]

/-- Without `+pm`, a frame built from an ellipsoid has Greenwich on Earth and a meridian at 0 named
`Reference meridian` on any other body; a given `+pm` is never replaced. -/
theorem frame_meridian (e : Ellipsoid ℝ) (m : Option (PrimeMeridian ℝ)) :
    (frame_from_ellipsoid e m).prime_meridian =
      m.getD (if e.body = "Earth" then PrimeMeridian.greenwich
        else prime_meridian_named "Reference meridian" 0) ∧
    (frame_from_ellipsoid e m).ellipsoid = e := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  refine ⟨?_, rfl⟩
  cases m <;> by_cases h : e.body = "Earth" <;>
    simp [frame_from_ellipsoid, GeodeticReferenceFrame.create, meridian_for, Ellipsoid.celestial_body, h,
      num_ofScientific, z]

/-- `+R` / `+a` sizes are taken for Earth when within 0.7 % of 6 375 000 m, and for another body otherwise
(no database). -/
theorem body_by_radius (a : ℝ) :
    guess_body a = if abs (a - 6375000) < 0.007 * 6375000 then "Earth" else "Non-Earth body" := by
  unfold guess_body guess_body_in
  have r : (Gen.iso19111.wkt_import.EARTH_RADIUS : ℝ) = 6375000 := by
    norm_num [Gen.iso19111.wkt_import.EARTH_RADIUS, num_ofScientific]
  have b : (Gen.iso19111.wkt_import.BODY_RELATIVE : ℝ) = 0.007 := by
    norm_num [Gen.iso19111.wkt_import.BODY_RELATIVE, num_ofScientific]
  by_cases h : abs (a - 6375000) < 0.007 * 6375000 <;> simp [r, b, h, Id.run, pure]

/-- `+datum=` other than WGS84, NAD83, NAD27 takes PROJ's table row: its ellipsoid, its EPSG datum code and
the given `+pm`. -/
theorem table_datum (name : String) (m : Option (PrimeMeridian ℝ))
    (h : name ≠ "WGS84" ∧ name ≠ "NAD83" ∧ name ≠ "NAD27") (desc : DatumDesc ℝ)
    (hf : (DATUM_DESCS (α := ℝ)).find? (fun d => decide (d.proj_name = name)) = some desc)
    (hr : desc.inverse_flattening ≠ 0) (hc : desc.datum_code ≠ "") :
    ∃ frame, named_datum (α := ℝ) name m = .ok frame ∧ frame.ellipsoid.semi_major.value = desc.a ∧
      frame.ellipsoid.inverse_flattening = some desc.inverse_flattening ∧
      frame.prime_meridian = m.getD PrimeMeridian.greenwich ∧
      frame.identified.identifiers = #[Identifier.new (α := ℝ) "EPSG" desc.datum_code] := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold named_datum
  split
  · exact absurd rfl h.1
  · exact absurd rfl h.2.1
  · exact absurd rfl h.2.2
  simp only [hf, Rs.okOr, bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp [GeodeticReferenceFrame.create, Ellipsoid.create_flattened_sphere, Ellipsoid.create,
    meridian_or_greenwich, Identified.with_id, Identified.named, Measure.length, hr, hc, Id.run, pure, num_ofScientific, z]

/-- An unknown `+datum=` or `+ellps=` is refused. -/
theorem unknown_names_refused (name : String) (m : Option (PrimeMeridian ℝ)) :
    (name ≠ "WGS84" → name ≠ "NAD83" → name ≠ "NAD27" →
      (∀ d ∈ DATUM_DESCS (α := ℝ), d.proj_name ≠ name) →
      named_datum (α := ℝ) name m = .error (.Invalid ("unknown datum " ++ name))) ∧
    (name ≠ "WGS84" → name ≠ "GRS80" → (∀ e ∈ Gen.ellipsoid.PJ_ELLPS (α := ℝ), e.1 ≠ name) →
      named_ellipsoid_datum (α := ℝ) name m = .error (.Invalid ("unknown ellipsoid " ++ name))) := by
  constructor
  · intro h1 h2 h3 hl
    have f : (DATUM_DESCS (α := ℝ)).find? (fun d => decide (d.proj_name = name)) = none := by
      rw [Array.find?_eq_none]
      intro x hx
      simpa using hl x hx
    unfold named_datum
    split
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    simp [f, Rs.okOr, bind, Except.bind, pure, Except.pure]
  · intro h1 h2 hl
    have f : (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).find? (fun x => decide (x.1 = name)) = none := by
      rw [Array.find?_eq_none]
      intro x hx
      simpa using hl x hx
    unfold named_ellipsoid_datum
    split
    · exact absurd rfl h1
    · exact absurd rfl h2
    simp [f, Rs.okOr, bind, Except.bind, pure, Except.pure]

end ProjProofs.BuildK3
