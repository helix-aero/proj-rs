import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.buildop.s03
import ProjModel.Gen.iso19111.buildop.s04
import ProjModel.Gen.iso19111.buildop.s09
import ProjModel.Gen.iso19111.buildop.s11
import ProjModel.Gen.iso19111.buildop.transformations.s01
import ProjModel.Gen.iso19111.buildop.transformations.s02
import ProjModel.Gen.iso19111.buildop.transformations.s03
import ProjModel.Gen.iso19111.buildop.s05

/-! # `iso19111::buildop`: names, values and options of an operation, and when two of them are the same -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.buildop
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- Two names match when they have the same canonical form, which makes it an equivalence of names. -/
theorem m5_names_match_equivalence : Equivalence fun a b => names_match (α := α) a b = true := by
  constructor
  · intro a; simp [names_match]
  · intro a b h; simp only [names_match, decide_eq_true_eq] at h ⊢; exact h.symm
  · intro a b c h h'; simp only [names_match, decide_eq_true_eq] at h h' ⊢; exact h.trans h'

/-- Spaces, underscores, hyphens, slashes and braces do not count: a name made of them only matches the empty name. -/
theorem m5_canonical_blank (l : List Char) (h : ∀ c ∈ l, c ∈ [' ', '_', '-', '/', '{', '}']) :
    canonical (α := α) (String.ofList l) = "" := by
  unfold canonical
  have e : (Rs.chars (String.ofList l)).filter (fun ch => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨
      (ch = '{') ∨ (ch = '}')))) = #[] := by
    rw [Array.filter_eq_empty_iff]
    intro c hc
    have := h c (by simpa [Rs.chars] using hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    simp only [decide_eq_true this]
    simp
  rw [e]
  rfl

/-- Two names of objects are compared the same way from either side, by the strict criterion as by the loose one, where
`unknown` and `unnamed` are the same name. -/
theorem m5_names_match_symm_loose (a b : String) (c : equiv.Equivalence) :
    identified_names_match (α := α) a b c = identified_names_match (α := α) b a c := by
  unfold identified_names_match names_match
  simp only [id_run, id_pure]
  by_cases s : c = .Strict
  · simp only [s, ite_true, Rs.eqIgnoreCase]
    exact Bool.beq_comm
  · simp only [s, ite_false]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact .inl (.inl h.symm)
      · exact .inr ⟨h2, h1⟩
      · exact .inl (.inr ⟨h2, h1⟩)
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact .inl (.inl h.symm)
      · exact .inr ⟨h2, h1⟩
      · exact .inl (.inr ⟨h2, h1⟩)

/-- The names of two parameters are compared the same way from either side, and a parameter has the name of itself. -/
theorem m5_parameter_names (p q : Parameter α) (c : equiv.Equivalence) :
    parameter_names_match p q c = parameter_names_match q p c ∧ parameter_names_match p p c = true := by
  unfold parameter_names_match
  constructor
  · simp only [id_run, id_pure, id_bind]
    rw [m5_names_match_symm_loose q.name p.name c]
    by_cases h : identified_names_match (α := α) p.name q.name c = true
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      by_cases e : c = .Equivalent
      · simp only [e, ne_eq, not_true, ite_false]
        generalize (Rs.parseInt _ _ p.code).toOption.getD 0 = a
        generalize (Rs.parseInt _ _ q.code).toOption.getD 0 = b
        rw [Bool.eq_iff_iff]
        show (decide _ && decide _) = true ↔ (decide _ && decide _) = true
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2 ▸ h1, h2.symm⟩
      · simp [e]
  · have : identified_names_match (α := α) p.name p.name c = true := by
      unfold identified_names_match names_match
      by_cases e : c = .Strict <;> simp [e, Rs.eqIgnoreCase, id_run, id_pure]
    simp only [id_run, id_pure, id_bind]
    split
    · rfl
    · rename_i n; exact absurd this n

/-- Strict equality of two measures: same number and same name of unit; it is an equivalence. -/
theorem m5_measures_strict : Equivalence fun a b : Measure ℝ => measures_equivalent a b .Strict = true := by
  have e : ∀ a b : Measure ℝ, measures_equivalent a b .Strict = true ↔ a.value = b.value ∧ a.unit.name = b.unit.name := by
    intro a b
    unfold measures_equivalent
    simp only [id_run, id_pure, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  constructor
  · intro a; exact (e a a).mpr ⟨rfl, rfl⟩
  · intro a b h; have := (e a b).mp h; exact (e b a).mpr ⟨this.1.symm, this.2.symm⟩
  · intro a b c h h'
    have h1 := (e a b).mp h
    have h2 := (e b c).mp h'
    exact (e a c).mpr ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Two measures of the same quantity in different units are equivalent: only the value in SI units counts. -/
theorem m5_measures_same_si (a b : Measure ℝ) (c : equiv.Equivalence) (hc : c ≠ .Strict) (h : a.si_value = b.si_value) :
    measures_equivalent a b c = true := by
  unfold measures_equivalent
  simp only [id_run, id_pure, id_bind, hc, ite_false, h]
  have i : Num.isInfinite b.si_value = false := rfl
  have z : Num.abs (b.si_value - b.si_value) ≤ (2.0e-10 : ℝ) * Num.max (Num.abs b.si_value) (Num.abs b.si_value) := by
    show |b.si_value - b.si_value| ≤ (2.0e-10 : ℝ) * max |b.si_value| |b.si_value|
    rw [sub_self, abs_zero]
    positivity
  simp only [i, z, ite_true]
  simp

/-- A scale factor is neutral at 1, any other measure at 0, and a parameter that is a file or a code never is. -/
theorem m5_neutral (p : Parameter ℝ) :
    neutral_parameter p = true ↔ ∃ m, p.value = .Measure m ∧ m.si_value = if m.unit.kind = .Scale then 1 else 0 := by
  unfold neutral_parameter
  simp only [id_run, id_pure, id_bind, UnitOfMeasure.kind', Measure.unit']
  cases h : p.value with
  | Measure m =>
    by_cases k : m.unit.kind = .Scale
    · simp only [k, ite_true, decide_eq_true_eq]
      constructor
      · intro e; exact ⟨m, rfl, by rw [ite_eq_left k]; exact (show m.si_value = 1.0 from e).trans one_lit⟩
      · rintro ⟨m', e, e'⟩; cases e; rw [ite_eq_left k] at e'; exact (e'.trans one_lit.symm : m.si_value = 1.0)
    · simp only [k, ite_false, decide_eq_true_eq]
      constructor
      · intro e; exact ⟨m, rfl, by rw [ite_eq_right k]; exact (show m.si_value = 0.0 from e).trans zero_lit⟩
      · rintro ⟨m', e, e'⟩; cases e; rw [ite_eq_right k] at e'; exact (e'.trans zero_lit.symm : m.si_value = 0.0)
  | _ => simp

/-- The metre is a metre and the degree a degree for the two tests, which no unit passes both of. -/
theorem m5_units (u : UnitOfMeasure ℝ) :
    is_metre (UnitOfMeasure.metre (α := ℝ)) = true ∧ is_degree (UnitOfMeasure.degree (α := ℝ)) = true ∧
    ¬ (is_metre u = true ∧ is_degree u = true) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [is_metre, UnitOfMeasure.metre, UnitOfMeasure.kind', UnitOfMeasure.conversion_to_si, Num.abs]
    norm_num
  · simp [is_degree, UnitOfMeasure.degree, UnitOfMeasure.kind', UnitOfMeasure.conversion_to_si, Num.abs]
    norm_num
  · rintro ⟨h1, h2⟩
    simp only [is_metre, is_degree, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)

/-- The options of an operation are set one by one: each setter changes its own and leaves the others. -/
theorem m5_op_props (p : OpProps) (n s c r : String) :
    p.name' (α := α) n = { p with name := some n } ∧
    p.identifier (α := α) s c = { p with code_space := some s, code := some c } ∧
    p.remarks' (α := α) r = { p with remarks := r } ∧
    OpProps.new (α := α) = { name := none, code_space := none, code := none, remarks := "" } := ⟨rfl, rfl, rfl, rfl⟩

/-- An operation takes the name it is given, or the default one, keeps the remarks, and has one identifier when both the
authority and the code are given and are not empty. -/
theorem m5_identified_from (p : OpProps) (d : String) :
    (identified_from (α := α) p d).name = p.name.getD d ∧ (identified_from (α := α) p d).remarks = p.remarks ∧
    ((p.code_space = none ∨ p.code = none) → (identified_from (α := α) p d).identifiers = #[]) ∧
    (∀ s c, p.code_space = some s → p.code = some c → s.isEmpty = false → c.isEmpty = false →
      (identified_from (α := α) p d).identifiers = #[Identifier.new (α := α) s c]) := by
  rcases p with ⟨n, s, c, r⟩
  unfold identified_from Identified.with_id
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases s <;> cases c <;> simp [Id.run, pure, bind, Identified.named]
    split <;> rfl
  · cases s <;> cases c <;> rfl
  · rintro (h | h) <;> dsimp only at h <;> subst h
    · rfl
    · cases s <;> rfl
  · intro s' c' h1 h2 e1 e2
    dsimp only at h1 h2
    subst h1 h2
    simp [Id.run, pure, bind, Identified.named, e1, e2]

/-- An auxiliary parameter `key=value` or `flag` is added at the end, with its `+`. -/
theorem m5_push_aux (parts : Array String) (aux : String) : ∃ s, push_aux (α := α) parts aux = parts.push ("+" ++ s) := by
  unfold push_aux
  simp only [Id.run, pure, bind]
  cases Rs.splitOnce aux (Rs.pChar '=') with
  | none => exact ⟨aux, rfl⟩
  | some p => exact ⟨p.1 ++ "=" ++ p.2, by simp [String.append_assoc]⟩

/-- Without both epochs a point motion keeps its name. -/
theorem m5_point_motion_name (n : String) (e : Option α) :
    point_motion_name n none e = n ∧ point_motion_name n e none = n := by
  unfold point_motion_name
  cases e <;> exact ⟨rfl, rfl⟩

/-- The interpolation CRS of an operation is the one it was built with, whatever its kind. -/
theorem m5_interpolation (c : Conversion α) (t : Transformation α) (k : ConcatenatedOperation α) :
    interpolation_crs_of (.Conversion c) = c.interpolation ∧ interpolation_crs_of (.Transformation t) = t.interpolation ∧
    interpolation_crs_of (.Concatenated k) = k.interpolation := ⟨rfl, rfl, rfl⟩

/-- Two optional CRS agree when both are absent or both are there and equivalent; one alone never agrees with none. -/
theorem m5_crs_option (a b : Crs α) :
    crs_option (none : Option (Crs α)) none = true ∧ crs_option (some a) none = false ∧ crs_option none (some a) = false ∧
    crs_option (some a) (some b) = a.is_equivalent_to b := ⟨rfl, rfl, rfl, rfl⟩

/-- Two empty lists of parameters are the same, and by the strict criterion two lists of different lengths never are. -/
theorem m5_values_equivalent (l r : Array (Parameter α)) (h : values_equivalent l r .Strict = true) :
    l.size = r.size ∧ ∀ c, values_equivalent (#[] : Array (Parameter α)) #[] c = true := by
  constructor
  · unfold values_equivalent at h
    simp only [id_run, id_pure, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Int.ofNat_inj.mp h.1
  · intro c
    have o : ∀ d, one_way_parameters (#[] : Array (Parameter α)) #[] d = some false := by
      intro d
      simp [one_way_parameters, Id.run, pure, bind]
    cases c <;> simp [values_equivalent, Id.run, pure, bind, o]

/-- `lcc2sp_parallels_swapped`: a cone given with its two parallels exchanged, and the rest equal, is recognised. -/
theorem m5_lcc_swapped (a b : Conversion ℝ) (h1 : a.numeric_degrees 8823 = b.numeric_degrees 8824)
    (h2 : a.numeric_degrees 8824 = b.numeric_degrees 8823)
    (h : ∀ c ∈ [8821, 8822, 8826, 8827], a.numeric_si c = b.numeric_si c) : lcc2sp_parallels_swapped a b = true := by
  have n : ∀ x : ℝ, Num.abs (x - x) ≤ (2.0e-10 : ℝ) * Num.abs x := by
    intro x
    show |x - x| ≤ (2.0e-10 : ℝ) * |x|
    rw [sub_self, abs_zero]
    positivity
  have k1 := h 8821 (by simp)
  have k2 := h 8822 (by simp)
  have k3 := h 8826 (by simp)
  have k4 := h 8827 (by simp)
  unfold lcc2sp_parallels_swapped
  simp only [h1, h2, decide_eq_true (n _), Bool.and_self, Bool.true_and]
  simp [k1, k2, k3, k4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

/-- The interpolation CRS of an empty chain is absent, and that of one step is the step's own. -/
theorem m5_concatenation_interpolation (op : CoordinateOperation α) :
    concatenation_interpolation (#[] : Array (CoordinateOperation α)) = none ∧
    concatenation_interpolation #[op] = interpolation_crs_of op := by
  constructor
  · rfl
  · unfold concatenation_interpolation
    simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
    cases interpolation_crs_of op <;> rfl

/-- The operation of a step is taken as it is, or inverted when the step is marked reversed. -/
theorem m5_step_operation (s : ConcatenatedStep α) :
    step_operation s = if s.reverse then s.operation.inverse else s.operation := by
  rcases s with ⟨o, _ | _⟩ <;> rfl

/-- The two helpers of the Adams projection: an absent parameter counts as 0. -/
theorem m5_adams (c : Conversion α) (n : String) (h : adams_measure c n = none) :
    adams_degrees c n = 0.0 ∧ adams_metres c n = 0.0 := by
  unfold adams_degrees adams_metres
  rw [h]; exact ⟨rfl, rfl⟩

/-- Two transformations match by their Helmert parameters only when both can be written as `+towgs84`. -/
theorem m5_helmert_match (a b : Transformation α) (h : helmert_parameters_match a b = true) :
    ∃ x y, a.towgs84_strict = .ok (some x) ∧ b.towgs84_strict = .ok (some y) := by
  unfold helmert_parameters_match at h
  rcases e : a.towgs84_strict with _ | _ | x <;> rcases e' : b.towgs84_strict with _ | _ | y <;>
    simp only [e, e', id_run, id_pure, Bool.false_eq_true] at h
  exact ⟨x, y, rfl, rfl⟩

/-- A measure is found in a parameter value exactly when the value is one. -/
theorem m5_measure_ref (v : ParameterValue α) (m : Measure α) : measure_ref v = some m ↔ v = .Measure m := by
  cases v <;> simp [measure_ref]

/-- Geocentric here is a geodetic CRS with geocentric axes, and nothing else: neither a geographic or spherical one nor a bound one. -/
theorem m5_is_geocentric (crs : Crs α) : transformations.is_geocentric crs = true ↔ ∃ g, crs = .Geodetic (.Geocentric g) := by
  cases crs with
  | Geodetic g => cases g <;> simp [transformations.is_geocentric]
  | _ => simp [transformations.is_geocentric]

end ProjModel.Gen.iso19111.buildop
