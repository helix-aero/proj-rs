import ProjProofs.Reals
import ProjModel.Gen.crs_text

/-! # Units, parameters and ellipsoids that WKT and PROJJSON give to a PROJ string -/

namespace ProjModel.M3CrsUnits

open ProjModel Gen.crs_text

/-- A zero factor is refused whatever the quantity. -/
theorem m3_scale_quantity_zero (v : ℝ) (q : Quantity) : ∃ e, scale_quantity (α := ℝ) v q 0 = .error e := by
  refine ⟨"parameter unit is not built", ?_⟩
  unfold scale_quantity
  rw [ite_eq_left (Or.inr (by norm_num [num_ofScientific]))]
  rfl

/-- An angle comes out in degrees, a length in metres and a scale as a plain number. -/
theorem m3_scale_quantity_ok (v f : ℝ) (q : Quantity) (hf : f ≠ 0) : scale_quantity (α := ℝ) v q f =
    .ok (match q with | .Angle => v * f / (Real.pi / 180) | .Length => v * f | .Scale => v * f) := by
  unfold scale_quantity DEG_TO_RAD
  rw [ite_eq_right (by norm_num [num_ofScientific, hf])]
  cases q <;> norm_num [num_ofScientific] <;> rfl

/-- The names of the units: a degree, a radian, a grad, a metre; they multiply an angle in that unit to radians. -/
theorem m3_named_factor (s : String) (f : ℝ) (h : named_factor (α := ℝ) s = .ok f) :
    (f = Real.pi / 180 ∧ norm (α := ℝ) s ∈ ["degree", "degrees", "deg"]) ∨
    (f = Real.pi / 200 ∧ norm (α := ℝ) s ∈ ["grad", "grads", "gon"]) ∨
    (f = 1 ∧ norm (α := ℝ) s ∈ ["radian", "radians", "rad", "metre", "meter", "m", "unity"]) := by
  unfold named_factor DEG_TO_RAD at h
  split at h
  all_goals try cases h
  all_goals norm_num [num_ofScientific, *]

/-- A named unit is never zero, hence never refused by the scaling. -/
theorem m3_named_factor_pos (s : String) (f : ℝ) (h : named_factor (α := ℝ) s = .ok f) : 0 < f := by
  have := Real.pi_pos
  rcases m3_named_factor s f h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> positivity

/-- A value given with a bare factor is scaled by it. -/
theorem m3_json_unit_number (v f : ℝ) (q : Quantity) :
    apply_json_unit (α := ℝ) v q (.Number f) = scale_quantity (α := ℝ) v q f := by
  unfold apply_json_unit; rfl

/-- An angle in degrees keeps its value exactly, whichever way the degree is named. -/
theorem m3_json_unit_degree (v : ℝ) (s : String) (hs : norm (α := ℝ) s ∈ ["degree", "degrees", "deg"]) :
    apply_json_unit (α := ℝ) v .Angle (.String s) = .ok v := by
  have hf : named_factor (α := ℝ) s = .ok (Real.pi / 180) := by
    unfold named_factor DEG_TO_RAD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h <;> rw [h] <;> norm_num [num_ofScientific]
  have hp := Real.pi_pos
  have h2 : Real.pi / 180 ≠ 0 := by positivity
  unfold apply_json_unit
  simp only [hf, bind, Except.bind]
  rw [m3_scale_quantity_ok _ _ _ h2]
  simp only [mul_div_assoc, div_self h2, mul_one]

/-- Neither `null`, nor a truth value, nor a list is a unit. -/
theorem m3_json_unit_refuses (v : ℝ) (q : Quantity) (b : Bool) (l : Array (Value ℝ)) :
    (∃ e, apply_json_unit (α := ℝ) v q .Null = .error e) ∧ (∃ e, apply_json_unit (α := ℝ) v q (.Bool b) = .error e) ∧
      ∃ e, apply_json_unit (α := ℝ) v q (.Array l) = .error e := by
  refine ⟨⟨"parameter unit is not built", ?_⟩, ⟨"parameter unit is not built", ?_⟩, ⟨"parameter unit is not built", ?_⟩⟩
  all_goals unfold apply_json_unit; rfl

/-- A WKT parameter without a unit keeps its number; one whose unit has no factor is refused. -/
theorem m3_apply_unit_none (v : ℝ) (q : Quantity) : apply_unit (α := ℝ) v q none = .ok v := by
  unfold apply_unit; rfl

theorem m3_apply_unit_some (v : ℝ) (q : Quantity) (n : Node ℝ) : apply_unit (α := ℝ) v q (some n) =
    match (numbers_of (α := ℝ) n)[0]? with
    | some f => scale_quantity (α := ℝ) v q f
    | none => .error "parameter unit has no factor" := by
  unfold apply_unit Rs.getO Rs.okOr
  cases h : (numbers_of (α := ℝ) n)[0]? <;> simp [h, bind, Except.bind]

/-- An ellipsoid has a positive semi-major axis and either an inverse flattening or a second axis. -/
theorem m3_shape_new (a : ℝ) (rf b : Option ℝ) (s : Shape ℝ) : Shape.new (α := ℝ) a rf b = some s ↔
    s = ⟨a, rf, b⟩ ∧ 0 < a ∧ (rf ≠ none ∨ b ≠ none) := by
  unfold Shape.new
  by_cases h : a ≤ 0
  · rw [ite_eq_left (by norm_num [num_ofScientific, h])]
    simp [not_lt.2 h, pure, Id.run]
  · rw [ite_eq_right (by norm_num [num_ofScientific]; linarith)]
    have h := not_le.1 h
    cases rf <;> cases b <;> simp [h, pure, Id.run, eq_comm]

/-- The name of a method is its text or the `name` of its object; without one the conversion is refused. -/
theorem m3_json_method_ok (o : Object ℝ) (s : String) : json_method (α := ℝ) o = .ok s ↔
    o.get "method" = some (.String s) ∨ ∃ m, o.get "method" = some (.Object m) ∧ m.get "name" = some (.String s) := by
  unfold json_method
  cases h : o.get (α := ℝ) "method" with
  | none => simp
  | some v =>
    cases v with
    | Object m =>
      cases h2 : m.get (α := ℝ) "name" with
      | none => simp [h2, Rs.okOr]
      | some w => cases w <;> simp [h2, Rs.okOr, Value.as_str]
    | _ => simp

/-- Longitude and latitude names, azimuths and grid angles are angles; eastings and northings are lengths; only the scale
factor is a plain number. -/
theorem m3_param_key_quantity (s k : String) (q : Quantity) (h : param_key (α := ℝ) s = .ok (k, q)) :
    (q = .Angle ∧ k ∈ ["lat_0", "lon_0", "lat_1", "lat_2", "lat_ts", "alpha", "gamma"]) ∨ (q = .Length ∧ k ∈ ["x_0", "y_0"]) ∨
      (q = .Scale ∧ k = "k_0") := by
  unfold param_key at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  all_goals try cases h
  all_goals simp

/-- The prime meridian of a WKT CRS must be Greenwich, to 1e-8 of its unit. -/
theorem m3_greenwich (n p : Node ℝ) (x : ℝ) (hp : find_one (α := ℝ) n #["PRIMEM", "PRIMEMERIDIAN"] = some p)
    (hx : (numbers_of (α := ℝ) p)[0]? = some x) : greenwich (α := ℝ) n = .ok () ↔ |x| ≤ 1e-8 := by
  unfold greenwich Rs.getO
  simp only [hp, hx, Int.toNat_zero]
  by_cases h : |x| ≤ 1e-8
  · rw [ite_eq_right (by norm_num [num_ofScientific] at h ⊢; exact h)]
    simp [h, pure, Except.pure]
  · rw [ite_eq_left (by norm_num [num_ofScientific] at h ⊢; exact h)]
    simp [h, bind, Except.bind]

/-- A CRS without a prime meridian is taken as one of Greenwich. -/
theorem m3_greenwich_absent (n : Node ℝ) (hp : find_one (α := ℝ) n #["PRIMEM", "PRIMEMERIDIAN"] = none) :
    greenwich (α := ℝ) n = .ok () := by
  unfold greenwich; simp only [hp]; rfl

end ProjModel.M3CrsUnits
