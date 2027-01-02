import ProjModel.Gen.iso19111.projfam.s00
import ProjModel.Gen.iso19111.projfam.s02
import ProjModel.Gen.iso19111.conversion_export.s02
import ProjModel.Gen.iso19111.esri_parammap.s01
import ProjModel.Gen.iso19111.proj_crs.s02
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.ctor.s02
import Mathlib.Tactic

/-! # Small answers of the CRS modules: what each says and what it leaves as it was -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Q3Small

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-- A spherical EPSG method is named only on a sphere, 1027 for `laea` and 1029 for `eqc`. -/
theorem q3_spherical_method_code (p : String) (f : α) (c : Int) (h : projfam.spherical_method_code p f = some c) :
    Num.eq f (0.0 : α) ∧ ((p = "laea" ∧ c = 1027) ∨ (p = "eqc" ∧ c = 1029)) := by
  unfold projfam.spherical_method_code at h
  dsimp only at h
  split at h
  · next e => cases h; injection e with e1 e2; exact ⟨of_decide_eq_true e2, .inl ⟨e1, rfl⟩⟩
  · next e => cases h; injection e with e1 e2; exact ⟨of_decide_eq_true e2, .inr ⟨e1, rfl⟩⟩
  · cases h

/-- One parameter alone has a default of its own: `lat_0` of `peirce_q`. -/
theorem q3_default_value (p : String) (m : parammap.ParamMap) :
    (projfam.default_value (α := α) p m).isSome = true ↔ p = "peirce_q" ∧ m.proj_name = some "lat_0" := by
  unfold projfam.default_value
  split
  · next h => simpa using h
  · next h => simpa using h

/-- The text found for an ESRI parameter is the one written beside a name equivalent to it. -/
theorem q3_equivalent_text (l : Array (String × String)) (n v : String) (h : esri_parammap.equivalent_text (α := α) l n = some v) :
    ∃ m, (m, v) ∈ l ∧ equiv.are_equivalent_parameters (α := α) m n = true := by
  unfold esri_parammap.equivalent_text at h
  obtain ⟨⟨m, w⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨m, Array.mem_of_find?_eq_some hx, by simpa using Array.find?_some hx⟩

/-- A number of an ESRI definition is read once the spaces around it are gone, and a text that is no number is refused, not taken for zero. -/
theorem q3_parse_esri_number (t : String) :
    (∀ v : α, esri_parammap.parse_esri_number t = .ok v ↔ (Rs.parseF (Rs.trim t) : Except Unit α) = .ok v) ∧
    ((Rs.parseF (Rs.trim t) : Except Unit α) = .error () →
      esri_parammap.parse_esri_number (α := α) t = .error (.Invalid ("unhandled parameter value type : " ++ t))) := by
  unfold esri_parammap.parse_esri_number
  cases (Rs.parseF (Rs.trim t) : Except Unit α) <;> simp [Except.mapError]

/-- A title is one that is not empty; without one the name is "unknown", so the name is never empty. -/
theorem q3_title (t : Array (String × String)) :
    (∀ s, proj_crs.title (α := α) t = some s → s ≠ "" ∧ s = projstring.token (α := α) t "title") ∧ proj_crs.title_or_unknown (α := α) t ≠ "" := by
  have key : ∀ s, proj_crs.title (α := α) t = some s → s ≠ "" ∧ s = projstring.token (α := α) t "title" := by
    intro s h
    unfold proj_crs.title at h
    dsimp only at h
    split at h
    · next k => cases h; exact ⟨fun e => by rw [e] at k; exact absurd k (by decide), rfl⟩
    · cases h
  refine ⟨key, ?_⟩
  unfold proj_crs.title_or_unknown
  cases h : proj_crs.title (α := α) t with
  | none => decide
  | some s => exact (key s h).1

/-- The datum is left as it was when no key gives the shape of the Earth, or when `datum` names it. -/
theorem q3_named_datum (f : model.GeodeticReferenceFrame α) (t : Array (String × String))
    (h : (∀ k ∈ #["R", "ellps", "a", "b", "rf", "f", "e", "es"], projstring.token (α := α) t k = "") ∨ projstring.token (α := α) t "datum" ≠ "") :
    proj_crs.titled_datum f t = f ∧ proj_crs.grid_datum f t = f := by
  have key : ∀ o, proj_crs.named_datum f t o = f := by
    intro o
    unfold proj_crs.named_datum
    dsimp only [Id.run]
    rw [ite_eq_left]
    · rfl
    · rcases h with h | h
      · left
        rw [Array.any_eq_true']
        rintro ⟨k, hk, e⟩
        rw [h k hk] at e
        exact absurd e (by decide)
      · right
        simpa using h
  exact ⟨key _, key _⟩

/-- A CRS that is not compound is its own horizontal part; of a compound one it is the first component, its base when that is bound. -/
theorem q3_horizontal_component (c : model.Crs α) :
    ((∀ d, c ≠ .Compound d) → conversion_export.horizontal_component c = c) ∧
    (∀ d f, c = .Compound d → Rs.getO d.components' 0 = some f → (∀ b, f ≠ .Bound b) → conversion_export.horizontal_component c = f) ∧
    (∀ d b, c = .Compound d → Rs.getO d.components' 0 = some (.Bound b) → conversion_export.horizontal_component c = b.source_crs) := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold conversion_export.horizontal_component
    split
    · next d => exact absurd rfl (h d)
    · rfl
  · rintro d f rfl h k
    unfold conversion_export.horizontal_component
    dsimp only
    rw [h]
    split
    · next b e => cases e; exact absurd rfl (k b)
    · next e => cases e; rfl
    · next e => cases e
  · rintro d b rfl h
    unfold conversion_export.horizontal_component
    dsimp only
    rw [h]

/-- A token written in a list of steps goes to the last one: as many steps, the others as they were, nothing without a step. -/
theorem q3_push_param (l : Array pipeline.Step) (s : pipeline.Step) (t : String) :
    pipeline.push_param (α := α) #[] t = #[] ∧
    pipeline.push_param (α := α) (l.push s) t = l.push { s with params := s.params.push (pipeline.split_param (α := α) t) } := by
  constructor
  · rfl
  · unfold pipeline.push_param
    have h1 : (0 : Int) ≤ Int.ofNat (l.push s).size - 1 ∧ Int.ofNat (l.push s).size - 1 < Int.ofNat (l.push s).size := by
      rw [Array.size_push]; constructor <;> simp
    have h2 : (Int.ofNat (l.push s).size - 1).toNat = l.size := by rw [Array.size_push]; simp
    simp only [Id.run]
    rw [ite_eq_left h1]
    simp only [Rs.setIdx, Rs.idx, h2]
    simp only [pure, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
    apply Array.ext'
    simp

/-- An EPSG number of a method is never 0, the number of a method that has none. -/
theorem q3_method_epsg_code (n : String) (c : Int) (h : ctor.method_epsg_code (α := α) n = some c) :
    c ≠ 0 ∧ ∃ m, parammap.method_by_name (α := α) n = some m ∧ m.epsg_code = c := by
  unfold ctor.method_epsg_code at h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨m, h3, h4⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨of_decide_eq_true h2, m, h3, h4⟩

/-- The two approximate transverse Mercators change only the name of the PROJ method written: datum, parameters and axes stay. -/
theorem q3_with_override (p : model.ProjectedCRS α) :
    (∀ q ∈ [p.with_approx_tmerc, p.with_approx_utm], q.base_crs = p.base_crs ∧ q.coordinate_system = p.coordinate_system ∧
      q.identified = p.identified ∧ q.conversion.method = p.conversion.method ∧ q.conversion.parameters = p.conversion.parameters) ∧
    p.with_approx_tmerc.conversion.identified.proj_method_override = some "tmerc approx" ∧
    p.with_approx_utm.conversion.identified.proj_method_override = some "utm approx" := by
  refine ⟨fun q h => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.Q3Small
