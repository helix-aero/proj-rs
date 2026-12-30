import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03
import ProjModel.Gen.iso19111.transform_export.s09
import ProjModel.Gen.iso19111.transform_export.s05

/-! # `iso19111::transform_export`: the steps written for the values, the units and the axes of an operation -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.transform_export
open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.pipeline

variable {α : Type} [Num α]

/-- A formatter with one more step at the end. -/
def m5_plus (f : PipelineFormatter) (n : String) (p : Array Param) : PipelineFormatter :=
  { f with steps := f.steps.push { name := n, inverted := false, params := p } }

private theorem step_eq (f : PipelineFormatter) (n : String) : PipelineFormatter.add_step (α := α) f n = m5_plus f n #[] := rfl

private theorem push_eq (f : PipelineFormatter) (n : String) (p : Array Param) (k v : String) :
    PipelineFormatter.push_param (α := α) (m5_plus f n p) k v = m5_plus f n (p.push { key := k, value := v }) := by
  unfold PipelineFormatter.push_param m5_plus
  simp only [Id.run, pure, bind]
  have a : (f.steps.push { name := n, inverted := false, params := p } : Array Step).isEmpty = false := by simp
  have b : (0 : Int) ≤ Int.ofNat (f.steps.push { name := n, inverted := false, params := p } : Array Step).size - 1 ∧
      Int.ofNat (f.steps.push { name := n, inverted := false, params := p } : Array Step).size - 1 <
        Int.ofNat (f.steps.push { name := n, inverted := false, params := p } : Array Step).size := by simp
  have c : Int.ofNat (f.steps.push { name := n, inverted := false, params := p } : Array Step).size - 1 = Int.ofNat f.steps.size := by simp
  simp only [a, b, c, Bool.false_eq_true, ite_false, and_self, ite_true]
  have t : (Int.ofNat f.steps.size).toNat = f.steps.size := rfl
  simp [Rs.setIdx, Rs.idx, t, Array.getD, Array.setIfInBounds, Array.set_push]

private theorem param_eq (f : PipelineFormatter) (n : String) (p : Array Param) (k v : String) :
    PipelineFormatter.add_param (α := α) (m5_plus f n p) k v = m5_plus f n (p.push { key := k, value := v }) := push_eq f n p k v

private theorem number_eq (f : PipelineFormatter) (n : String) (p : Array Param) (k : String) (v : α) :
    PipelineFormatter.add_number (m5_plus f n p) k v = m5_plus f n (p.push { key := k, value := proj_number v }) := push_eq f n p k _

/-- A year is set by one step `+proj=set +v_4=<year>`. -/
theorem m5_epoch_step (y : α) (f : PipelineFormatter) :
    add_epoch_step y f = m5_plus f "set" #[{ key := "v_4", value := proj_number y }] := by
  unfold add_epoch_step
  simp only [id_run, id_pure, id_bind, step_eq, number_eq]
  rfl

/-- `+order` of one axis: 1 east, -1 west, 2 north, -2 south, and none for any other direction. -/
theorem m5_axis_order (a : Axis α) (t : String) :
    axis_order a = some t ↔ (a.direction = "east" ∧ t = "1") ∨ (a.direction = "west" ∧ t = "-1") ∨
      (a.direction = "north" ∧ t = "2") ∨ (a.direction = "south" ∧ t = "-2") := by
  unfold axis_order Axis.direction'
  generalize a.direction = d
  split
  · simp [eq_comm]
  · simp [eq_comm]
  · simp [eq_comm]
  · simp [eq_comm]
  · simp_all

/-- East then north needs no axis step; any other pair of horizontal axes adds exactly one, with their order. -/
theorem m5_axis_swap (axes : Array (Axis α)) (f : PipelineFormatter) (h : 2 ≤ axes.size) (a b : String)
    (ha : axis_order (Rs.idx axes 0) = some a) (hb : axis_order (Rs.idx axes 1) = some b) :
    axis_swap axes f = if a = "1" ∧ b = "2" then f else
      m5_plus f "axisswap" #[{ key := "order", value := a ++ "," ++ b }] := by
  unfold axis_swap
  have s : ¬ (Int.ofNat axes.size < 2) := by simp; omega
  simp only [s, ite_false, ha, hb, id_run, id_pure, id_bind, step_eq, param_eq]
  by_cases x : a = "1" <;> by_cases y : b = "2" <;> simp [x, y]

/-- Fewer than two axes, or an axis that is not horizontal among the first two: no axis step. -/
theorem m5_axis_swap_none (axes : Array (Axis α)) (f : PipelineFormatter)
    (h : axes.size < 2 ∨ axis_order (Rs.idx axes 0) = none ∨ axis_order (Rs.idx axes 1) = none) : axis_swap axes f = f := by
  unfold axis_swap
  by_cases s : Int.ofNat axes.size < 2
  · simp only [s, ite_true, id_run, id_pure]
  · have s' : ¬ axes.size < 2 := fun e => s (by simpa using e)
    simp only [s, ite_false]
    rcases h with h | h | h
    · exact absurd h s'
    · rw [h]; rfl
    · rw [h]; cases axis_order (Rs.idx axes 0) <;> rfl

/-- A unit is equivalent to itself, and one of factor 0 only to those of factor 0. -/
theorem m5_units_equivalent (u v : UnitOfMeasure ℝ) :
    units_equivalent u u = true ∧ (u.conversion_to_si = 0 → (units_equivalent u v = true ↔ v.conversion_to_si = 0)) := by
  unfold units_equivalent
  constructor
  · refine decide_eq_true ?_
    show |u.conversion_to_si - u.conversion_to_si| ≤ (1.0e-10 : ℝ) * |u.conversion_to_si|
    rw [sub_self, abs_zero]; positivity
  · intro h
    rw [decide_eq_true_iff]
    show |u.conversion_to_si - v.conversion_to_si| ≤ (1.0e-10 : ℝ) * |u.conversion_to_si| ↔ _
    rw [h, abs_zero, mul_zero, zero_sub, abs_neg]
    exact ⟨fun k => abs_eq_zero.mp (le_antisymm k (abs_nonneg _)), fun k => by rw [k, abs_zero]⟩

/-- What a value of the code asked is read from: a parameter of the list with that EPSG code that holds a measure. -/
theorem m5_measure_in (ps : Array (Parameter α)) (c : Int) (m : Measure α) (h : measure_in ps c = some m) :
    ∃ p ∈ ps, p.epsg_code = c ∧ p.value = .Measure m := by
  unfold measure_in at h
  obtain ⟨l, p, r, e, h1, _⟩ := Array.findSome?_eq_some_iff.mp h
  refine ⟨p, by rw [e]; simp, ?_⟩
  split_ifs at h1 with k
  refine ⟨k, ?_⟩
  unfold Parameter.value' at h1
  split at h1
  · rename_i m' hv; cases h1; exact hv
  · cases h1

/-- The measure of a code wins over the names: a parameter named alike is looked for only when no parameter has the code. -/
theorem m5_measure_of_method (n : String) (ps : Array (Parameter α)) (c : Int) (m : Measure α) (h : measure_in ps c = some m) :
    measure_of_method n ps c = some m := by
  unfold measure_of_method
  rw [h]

/-- A missing value counts as 0 in every unit. -/
theorem m5_missing_value (t : Transformation ℝ) (c : Int) (u : ℝ) (h : measure_by_code t c = none) :
    si_value t c = 0 ∧ numeric t c u = 0 := by
  have z : si_value t c = 0 := by unfold si_value; rw [h]; exact zero_lit
  refine ⟨z, ?_⟩
  unfold numeric; rw [z, zero_div]

/-- The base of a bound CRS is never a bound CRS, and any other CRS is its own base. -/
theorem m5_bound_base (c d : Crs α) :
    (bound_base c = some d → ∀ b, d ≠ .Bound b) ∧ ((∀ b, c ≠ .Bound b) → bound_base c = some c) := by
  have k : ∀ n (c : Crs α), bound_base.deep n c = some d → ∀ b, d ≠ .Bound b := by
    intro n
    induction n with
    | zero => intro c h; cases h
    | succ n ih =>
      intro c h
      change bound_base.once (bound_base.deep n) c = some d at h
      unfold bound_base.once at h
      cases c with
      | Bound b => exact ih _ h
      | _ => cases h; intro b h; cases h
  constructor
  · intro h
    unfold bound_base bound_base.once at h
    cases c with
    | Bound b => exact k _ _ h
    | _ => cases h; intro b h; cases h
  · intro h
    unfold bound_base bound_base.once
    cases c with
    | Bound b => exact absurd rfl (h b)
    | _ => rfl

/-- The geodetic side of a CRS: itself for a geographic, geocentric or spherical one, the first component of a compound one,
none for a projected or vertical one. -/
theorem m5_geodetic_front (g : GeographicCRS α) (e : GeocentricCRS α) (s : SphericalGeodeticCRS α) (p : ProjectedCRS α)
    (v : VerticalCRS α) (k : CompoundCRS α) (hk : k.components = #[.Geographic g, .Vertical v]) :
    geodetic_front (.Geographic g) = some (.Geographic g) ∧ geodetic_front (.Geodetic (.Geocentric e)) = some (.Geocentric e) ∧
    geodetic_front (.Geodetic (.Spherical s)) = some (.Spherical s) ∧ geodetic_front (.Projected p) = none ∧
    geodetic_front (.Vertical v) = none ∧ geodetic_front (.Compound k) = some (.Geographic g) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  show (Rs.getO k.components 0).bind geodetic_direct = _
  rw [hk]; rfl

/-- The time-dependent methods are recognised by name whatever the case. -/
theorem m5_time_dependent : is_time_dependent (α := α) "TIME-DEPENDENT Position Vector tfm (geocentric)" = true ∧
    is_time_dependent (α := α) "Position Vector transformation (geog2D domain)" = false := by
  constructor <;> (unfold is_time_dependent ci_contains; decide)

/-- Molodensky-Badekas: the codes, the sign of the rotations and which ones keep the height with a push and a pop. -/
theorem m5_molodensky_badekas (c : Int) (k : MolodenskyBadekasKind) (h : molodensky_badekas_kind (α := α) c = some k) :
    c ∈ [1034, 1039, 9636, 1061, 1062, 1063] ∧ (k.position_vector = true ↔ c ∈ [1061, 1062, 1063]) ∧
    (k.push_pop_v3 = .Yes ↔ c ∈ [9636, 1063]) := by
  unfold molodensky_badekas_kind at h
  simp only [Id.run, pure, bind] at h
  split at h <;> first | (cases h; simp) | cases h

/-- The approximate operation of a parameter of a Helmert transformation: a unit for the codes 8605 to 8611 and 1040 to 1046, and for
no other, and the unit has the factor given with it. -/
theorem m5_approximate_unit (c : Int) :
    ((approximate_unit (α := α) c).isSome = true ↔ (8605 ≤ c ∧ c ≤ 8611) ∨ (1040 ≤ c ∧ c ≤ 1046)) ∧
    ∀ f u, approximate_unit (α := α) c = some (f, u) → c ≤ 8607 ∧ 8605 ≤ c ∨ u.conversion_to_si = f := by
  unfold approximate_unit
  simp only [Id.run, pure, bind]
  constructor
  · split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split) <;>
      simp only [Option.isSome_some, Option.isSome_none, true_iff, Bool.false_eq_true, false_iff] <;> first
      | omega
      | (rename_i a _ b
         have a' : ¬ c = 8611 := a
         have b' : ¬ c = 1046 := b
         omega)
  · intro f u h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> (try split at h) <;>
      first | (cases h; done) | (cases h; right; rfl) | (left; omega)

/-- A geocentric CRS in metres needs no unit step; one in another unit adds one for the three axes; without axis it is refused. -/
theorem m5_geocentric_units (axes : Array (Axis α)) (f : PipelineFormatter) (a : Axis α) (h : axes[0]? = some a) :
    geocentric_unit_steps axes f = .ok (if units_equivalent a.unit UnitOfMeasure.metre = true then f else
      m5_plus f "unitconvert" #[⟨"xy_in", "m"⟩, ⟨"z_in", "m"⟩, ⟨"xy_out", unit_text a.unit⟩, ⟨"z_out", unit_text a.unit⟩]) ∧
    geocentric_unit_steps (#[] : Array (Axis α)) f = .error (.Format "a geocentric CRS has no axis") := by
  refine ⟨?_, rfl⟩
  unfold geocentric_unit_steps
  have g : Rs.getO axes 0 = some a := h
  simp only [g, step_eq, param_eq, Axis.unit']
  by_cases u : units_equivalent a.unit UnitOfMeasure.metre = true
  · simp only [u, ite_true]; rfl
  · simp only [u, ite_false]; rfl

/-- A height in metres, by a factor of exactly 1, needs no unit step. -/
theorem m5_linear_unit (u : UnitOfMeasure ℝ) (f : PipelineFormatter) :
    linear_unit_convert u f = if u.conversion_to_si = 1 then f else
      m5_plus f "unitconvert" #[⟨"z_in", "m"⟩, ⟨"z_out", (projstring.proj_unit_name u).getD (proj_number u.conversion_to_si)⟩] := by
  unfold linear_unit_convert
  have e : Num.eq u.conversion_to_si (1.0 : ℝ) ↔ u.conversion_to_si = 1 := by
    show u.conversion_to_si = (1.0 : ℝ) ↔ _
    rw [one_lit]
  simp only [e, id_run, id_pure, id_bind, step_eq, param_eq]
  by_cases h : u.conversion_to_si = 1
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    cases projstring.proj_unit_name u with
    | none => simp only [number_eq]; rfl
    | some n => simp only [param_eq]; rfl

/-- The similarity is written as an affine step whose matrix is a rotation by the angle times the scale: the two rows have the
same length and are orthogonal, the offsets and the scale being taken in their own units. -/
theorem m5_similarity_steps (n : String) (ps : Array (Parameter ℝ)) (f : PipelineFormatter) :
    ∃ x y k a : ℝ, similarity_steps n ps f = m5_plus f "affine" #[⟨"xoff", proj_number x⟩, ⟨"s11", proj_number (k * Real.cos a)⟩,
      ⟨"s12", proj_number (k * Real.sin a)⟩, ⟨"yoff", proj_number y⟩, ⟨"s21", proj_number (-k * Real.sin a)⟩,
      ⟨"s22", proj_number (k * Real.cos a)⟩] ∧
      (∀ m, measure_of_method n ps 1061 = some m → k = m.value) ∧ (∀ m, measure_of_method n ps 8614 = some m → a = m.si_value) := by
  unfold similarity_steps
  simp only [id_run, id_pure, id_bind, step_eq, number_eq]
  refine ⟨_, _, _, _, rfl, ?_, ?_⟩ <;> intro m h <;> simp only [h] <;> rfl

/-- A parameter of a method in its own unit, zero when absent. -/
def m5_raw (n : String) (ps : Array (Parameter α)) (code : Int) : α :=
  ((measure_of_method (α := α) n ps code).map (Measure.value' (α := α))).getD 0.0

/-- The affine step takes the six numbers as they are given, in the order of PROJ. -/
theorem m5_affine (t : Transformation α) (f : PipelineFormatter) :
    affine t f = .ok (m5_plus f "affine" #[⟨"xoff", proj_number (m5_raw t.method.name t.parameters 8623)⟩,
      ⟨"s11", proj_number (m5_raw t.method.name t.parameters 8624)⟩, ⟨"s12", proj_number (m5_raw t.method.name t.parameters 8625)⟩,
      ⟨"yoff", proj_number (m5_raw t.method.name t.parameters 8639)⟩, ⟨"s21", proj_number (m5_raw t.method.name t.parameters 8640)⟩,
      ⟨"s22", proj_number (m5_raw t.method.name t.parameters 8641)⟩]) := by
  unfold affine affine_steps m5_raw
  simp only [id_run, id_pure, id_bind, step_eq, number_eq]
  rfl

/-- A conversion by the affine method is written as a transformation by it is. -/
theorem m5_affine_steps (t : Transformation α) (f : PipelineFormatter) :
    affine t f = .ok (affine_steps (α := α) t.method.name t.parameters f) := rfl

/-- A conversion is a geographic offset when the EPSG number of its method is 9619 or 9660, and in no other case. -/
theorem m5_geographic_offset (c : Conversion α) :
    is_geographic_offset c = true ↔ (c.method.epsg_number = 9619 ∨ c.method.epsg_number = 9660) := by
  unfold is_geographic_offset
  simp only [Bool.or_eq_true, decide_eq_true_eq, METHOD_GEOGRAPHIC2D_OFFSETS, METHOD_GEOGRAPHIC3D_OFFSETS]
  exact Iff.or decide_eq_true_iff decide_eq_true_iff

/-- The file of the first parameter that holds one is the grid; an operation without any is refused by name. -/
theorem m5_primary_grid (t : Transformation α) (s : String) (h : primary_grid t = .ok s) :
    ∃ p ∈ t.parameters, p.value = .Filename s := by
  unfold primary_grid at h
  have k : ∀ (o : Option String) (x : FactoryError), Rs.okOr o x = .ok s → o = some s := by
    intro o x h; cases o <;> cases h; rfl
  have e := k _ _ h
  · obtain ⟨l, p, r, e', h1, _⟩ := Array.findSome?_eq_some_iff.mp e
    refine ⟨p, ?_, ?_⟩
    · have : t.parameters = l.push p ++ r := e'
      rw [this]; simp
    · unfold Parameter.value' at h1
      split at h1
      · rename_i m' hv; cases h1; exact hv
      · cases h1

/-- An epoch given in years is taken as it is, one given in seconds is divided by the year. -/
theorem m5_epoch_years (t : Transformation ℝ) (c : Int) (m : Measure ℝ) (h : measure_by_code t c = some m) :
    epoch_years t c = some (if m.unit.conversion_to_si = YEAR then m.value else m.si_value / YEAR) := by
  unfold epoch_years
  rw [h]
  simp only [Option.map_some, Measure.unit', Measure.value']
  by_cases e : m.unit.conversion_to_si = YEAR
  · rw [ite_eq_left e]; exact congrArg some (ite_eq_left (show Num.eq _ _ from e))
  · rw [ite_eq_right e]; exact congrArg some (ite_eq_right (show ¬ Num.eq _ _ from e))

/-- The vertical CRS of a CRS: itself, the first vertical one of a compound CRS, none under another kind. -/
theorem m5_vertical_of (v : VerticalCRS α) (g : GeographicCRS α) (k : CompoundCRS α) (hk : k.components = #[.Geographic g, .Vertical v]) :
    vertical_of (.Vertical v) = some v ∧ vertical_of (.Geographic g) = none ∧ vertical_of (.Compound k) = some v := by
  refine ⟨rfl, rfl, ?_⟩
  unfold vertical_of
  show Array.findSome? _ k.components = _
  rw [hk]; rfl

/-- For every body and every pair of years: the step to the first year goes before what the body writes, the step to the second one
after it; an absent year adds nothing; what is given is what the body wrote; an error of the body is the error. -/
theorem m5_between_epochs (years : Option α × Option α) (f : PipelineFormatter)
    (body : PipelineFormatter → Except FactoryError PipelineFormatter) :
    let step (y : Option α) (g : PipelineFormatter) := match y with
      | some year => add_epoch_step year g
      | none => g
    between_epochs years f body = (body (step years.1 f)).map (step years.2) := by
  obtain ⟨a, b⟩ := years
  unfold between_epochs
  cases a <;> cases b <;> dsimp only [bind, Except.bind, pure, Except.pure] <;> (cases body _ <;> rfl)

/-- Two ellipsoids are compared by axis and inverse flattening to 1e-10; an ellipsoid is equivalent to itself. -/
theorem m5_ellipsoids (e : Ellipsoid ℝ) : ellipsoids_equivalent e e = true := by
  unfold ellipsoids_equivalent
  have n : ∀ x : ℝ, Num.abs (x - x) ≤ (1.0e-10 : ℝ) * Num.abs x := by
    intro x
    show |x - x| ≤ (1.0e-10 : ℝ) * |x|
    rw [sub_self, abs_zero]; positivity
  simp only [decide_eq_true (n _), Bool.and_self]

end ProjModel.Gen.iso19111.transform_export
