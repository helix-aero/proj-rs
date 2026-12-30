import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.crs_ops.s01
import ProjModel.Gen.iso19111.crs_ops.s02
import ProjModel.Gen.iso19111.crs_ops.s03
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s03
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s05
import ProjModel.Gen.iso19111.select.s08
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.iso19111.select.s17
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s06
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s11
import ProjModel.Gen.iso19111.model.s12
import ProjModel.Gen.iso19111.model.s13
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.model.s17
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.model.s20
import ProjModel.Gen.iso19111.model.s21
import ProjModel.Gen.iso19111.crs_ops.s05

/-! # Units of the parameters and of the axes; preparation of the candidates -/

namespace ProjModel.M8UnitsParams

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

theorem relabel_none (p : Parameter α) (c : crs_ops.ParameterLinearUnit α)
    (h : ∀ m, p.value = .Measure m → m.unit.kind ≠ .Linear) : crs_ops.relabel_linear p c = none := by
  unfold crs_ops.relabel_linear
  cases hv : p.value with
  | Measure m => simp only []; rw [ite_eq_left (Or.inl (h m hv))]; rfl
  | _ => rfl

/-- A parameter that is relabelled or converted keeps its name and its code; an angle, a factor or a file name never is. -/
theorem m8_relabel_linear (p : Parameter α) (c : crs_ops.ParameterLinearUnit α) :
    (∀ q, crs_ops.relabel_linear p c = some q → q.name = p.name ∧ q.code_space = p.code_space ∧ q.code = p.code
        ∧ ∃ m, p.value = .Measure m ∧ m.unit.kind = .Linear)
      ∧ ((∀ m, p.value = .Measure m → m.unit.kind ≠ .Linear) → crs_ops.relabel_linear p c = none) := by
  refine ⟨?_, relabel_none p c⟩
  intro q h
  by_cases g : ∀ m, p.value = .Measure m → m.unit.kind ≠ .Linear
  · rw [relabel_none p c g] at h; cases h
  · push_neg at g
    obtain ⟨m, hm, hl⟩ := g
    unfold crs_ops.relabel_linear at h
    cases c with
    | Relabel u =>
      simp only [hm] at h
      by_cases k : m.unit.kind ≠ .Linear ∨ crs_ops.same_measure_unit m.unit u = true
      · rw [ite_eq_left k] at h; cases h
      · rw [ite_eq_right k] at h; cases h; exact ⟨rfl, rfl, rfl, m, hm, hl⟩
    | Convert u =>
      simp only [hm] at h
      by_cases k : m.unit.kind ≠ .Linear ∨ crs_ops.same_measure_unit m.unit u = true
      · rw [ite_eq_left k] at h; cases h
      · rw [ite_eq_right k] at h; cases h; exact ⟨rfl, rfl, rfl, m, hm, hl⟩

theorem alter_loop (c : crs_ops.ParameterLinearUnit α) (l : List (Parameter α))
    (h : ∀ p ∈ l, crs_ops.relabel_linear p c = none) (b : Bool) (a : Array (Parameter α)) :
    (forIn (m := Id) l (a, b) fun p r =>
      match crs_ops.relabel_linear p c with
      | some u => pure (ForInStep.yield (r.1.push u, true))
      | _ => pure (ForInStep.yield (r.1.push p, r.2))) = (a ++ l.toArray, b) := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    rw [List.forIn_cons, h x (by simp)]
    have := ih (fun p hp => h p (by simp [hp])) (a.push x)
    refine Eq.trans this ?_
    simp

/-- A conversion without any length among its parameters is not touched by a change of linear unit; the CRS that holds it only
loses its identifiers. -/
theorem m8_alter_parameters (v : Conversion α) (p : ProjectedCRS α) (c : crs_ops.ParameterLinearUnit α)
    (h : ∀ q ∈ v.parameters, ∀ m, q.value = .Measure m → m.unit.kind ≠ .Linear) :
    v.alter_parameters_linear_unit c = v
      ∧ (p.alter_parameters_linear_unit c).conversion = p.conversion.alter_parameters_linear_unit c
      ∧ (p.alter_parameters_linear_unit c).base = p.base
      ∧ (p.alter_parameters_linear_unit c).coordinate_system = p.coordinate_system
      ∧ (p.alter_parameters_linear_unit c).identified.name = p.identified.name
      ∧ (p.alter_parameters_linear_unit c).identified.identifiers = #[] := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold Conversion.alter_parameters_linear_unit
  obtain ⟨i, m, ⟨l⟩, s, t, e, n, f, g, j⟩ := v
  have k := alter_loop c l (fun q hq => relabel_none q c (h q (by simpa using hq))) false #[]
  simp only [List.forIn_toArray]
  erw [k]
  rfl

/-- `alter_cs_linear_unit`: a geographic CRS with two axes stays as it is; a bound CRS keeps its hub and its transformation; a projected CRS and
a vertical CRS keep everything but the unit of their axes and their identifiers. -/
theorem m8_alter_linear (g : GeographicCRS α) (b : BoundCRS α) (p : ProjectedCRS α) (v : VerticalCRS α) (u : UnitOfMeasure α)
    (h : g.coordinate_system.axes.size = 2) :
    Crs.alter_cs_linear_unit (.Geographic g) u = .Geographic g 
      ∧ (∃ q, Crs.alter_cs_linear_unit (.Bound b) u = .Bound q ∧ q.target = b.target ∧ q.transformation = b.transformation)
      ∧ (∃ q, Crs.alter_cs_linear_unit (.Projected p) u = .Projected q ∧ q.base = p.base ∧ q.conversion = p.conversion
          ∧ q.coordinate_system = crs_ops.cartesian_with_unit p.coordinate_system u ∧ q.identified.identifiers = #[])
      ∧ ∃ w, Crs.alter_cs_linear_unit (.Vertical v) u = .Vertical w ∧ w.datum = v.datum ∧ w.identified.name = v.identified.name
          ∧ w.coordinate_system.axis = crs_ops.replace_linear_axis v.coordinate_system.axis u ∧ w.identified.identifiers = #[] := by
  unfold Crs.alter_cs_linear_unit
  generalize Crs.alter_cs_linear_unit.deep (α := α) Rs.loopFuel = r
  refine ⟨?_, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩
  unfold Crs.alter_cs_linear_unit.once
  simp only [h]
  rfl

/-- The base CRS of a bound CRS remembers the bound CRS it comes from, and keeps its datum and its axes. -/
theorem m8_canonical_bound (b : BoundCRS α) (g : GeographicCRS α) (h : b.source = .Geographic g) :
    ∃ r, b.base_crs_with_canonical_bound_crs = .Geographic r ∧ r.identified.canonical_bound = some b ∧ r.datum = g.datum
      ∧ r.coordinate_system = g.coordinate_system ∧ r.identified.name = g.identified.name
      ∧ r.identified.identifiers = g.identified.identifiers := by
  unfold BoundCRS.base_crs_with_canonical_bound_crs
  rw [h]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A vertical CRS and a geocentric CRS need no operation from their base, and that is not an error. -/
theorem m8_base_to_crs (v : VerticalCRS α) (g : GeocentricCRS α) (b : Crs α) (db : factory.DatabaseContext α) :
    select.base_to_crs (.Vertical v) db = .ok none ∧ select.base_to_crs (.Geodetic (.Geocentric g)) db = .ok none
      ∧ select.geodetic_to_crs b (.Geodetic (.Geocentric g)) db = .ok none := ⟨rfl, rfl, rfl⟩

/-- `geocentric_to_lon_lat` refuses a CRS that is not geodetic, with a message. -/
theorem m8_geocentric_to_lon_lat (c : Crs α) (db : factory.DatabaseContext α) (h : ∀ g, c ≠ .Geodetic g) :
    select.geocentric_to_lon_lat c db = .error (.Format "not a geocentric CRS") := by
  cases c <;> first | rfl | exact absurd rfl (h _)

/-- When every grid is there, or when there is none, the message names the operation only. -/
theorem m8_missing_grid_message (n : String) (l : Array String) (h : ∀ g ∈ l, Gen.gridpath.known_available (α := α) g = true) :
    select.missing_grid_message (α := α) n l = "Attempt to use coordinate operation " ++ n ++ " failed." := by
  unfold select.missing_grid_message
  have e : l.filter (fun (grid : String) => !((Gen.gridpath.known_available (α := α)) grid)) = #[] := by
    rw [Array.filter_eq_empty_iff]
    intro g hg; simp [h g hg]
  rw [e]; rfl

/-- `export_operation`: a conversion without its CRS pair is refused with its name, unless it only swaps axes. -/
theorem m8_export_operation (c : Conversion α) (db : factory.DatabaseContext α) (h : c.source = none)
    (k : c.method.epsg_text ≠ "9843" ∧ c.method.epsg_text ≠ "9844") :
    select.export_operation (.Conversion c) db = .error (.Format ("conversion " ++ c.name ++ " has no CRS pair")) := by
  have a : ¬ ((c.source_crs.isSome = true) ∧ (c.target_crs.isSome = true)) := by
    rintro ⟨x, -⟩
    have : c.source_crs = none := h
    rw [this] at x; cases x
  have b : ¬ ((match OperationMethod.epsg_text c.method' with | "9843" | "9844" => true | _ => false) = true) := by
    change ¬ ((match c.method.epsg_text with | "9843" | "9844" => true | _ => false) = true)
    split
    · exact absurd (by assumption) k.1
    · exact absurd (by assumption) k.2
    · exact Bool.false_ne_true
  unfold select.export_operation
  simp only [a, ite_false]
  exact ite_eq_right b

/-- An operation whose PROJ string cannot be written cannot be instantiated; the grids it needs are the same with the default
endpoint and with an empty one. -/
theorem m8_not_instantiable (o : CoordinateOperation α) (db : factory.DatabaseContext α) (a : factory.GridAvailabilityUse)
    (e : FactoryError) (h : o.export_to_proj_string_with_database db .Single = .error e) :
    o.is_proj_instantiable db a = false ∧ o.grids_needed db a = o.grids_needed_at db a "" := by
  refine ⟨?_, rfl⟩
  unfold CoordinateOperation.is_proj_instantiable
  rw [ite_eq_left (by rw [h]; rfl)]; rfl

end ProjModel.M8UnitsParams
