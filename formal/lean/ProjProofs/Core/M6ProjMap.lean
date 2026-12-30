import ProjProofs.LemmasC
import ProjModel.Gen.proj.s16
import ProjModel.Gen.proj.s18

/-! # `proj`: the conversions of the public object

Over any `Num`: no real number is involved. The conversions of the operations themselves are taken as they are. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6ProjMap

open Gen.proj LotC

variable {α : Type} [Num α]

/-- An object that is one CRS converts nothing: every conversion is refused, it has no inverse and no definition, it is
not `noop`; the version without errors gives the value of a failure for the three coordinates. -/
theorem m6_single (p : Proj α) (h : p.body = .Single) (x y z t : α) (w : Direction) (r : Report) (c : Gen.engine.Coord α) :
    Proj.map_xyzt p x y z t w r = .error .NotATransform ∧ Proj.map_xyz p x y z w r = .error .NotATransform ∧
      Proj.map_f64 p x y w r = .error .NotATransform ∧ Proj.convert_xyz p x y z = .error .NotATransform ∧
      Proj.convert_xyzt p x y z t = .error .NotATransform ∧ Proj.trans_coord p c w = .error .NoInverse ∧
      Proj.has_inverse p = false ∧ Proj.is_noop p = false ∧ Proj.degree_output p w = false ∧ (Proj.def' p = .error .Definition) ∧
      Proj.map_or_inf p x y z w = (Gen.proj.bounds.HUGE, Gen.proj.bounds.HUGE, Gen.proj.bounds.HUGE) := by
  have h1 : ∀ x y z t w r, Proj.map_xyzt p x y z t w r = .error .NotATransform := by
    intro x y z t w r; unfold Proj.map_xyzt; rw [h]; rfl
  refine ⟨h1 .., h1 .., ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Proj.map_f64 Proj.map_xyz; rw [h1]; rfl
  · unfold Proj.convert_xyz Proj.map_xyz; rw [h1]; rfl
  · unfold Proj.convert_xyzt; rw [h1]; rfl
  · unfold Proj.trans_coord; rw [h]
  · unfold Proj.has_inverse; rw [h]
  · unfold Proj.is_noop; rw [h]
  · unfold Proj.degree_output; rw [h]
  · unfold Proj.def'; rw [h]
    by_cases k : p.definition.isEmpty = true
    · rw [ite_eq_left k]; rfl
    · rw [ite_eq_right k]; rfl
  · unfold Proj.map_or_inf Proj.map_xyz; rw [h1]

/-- The conversion of the public object is the one of the operation it holds: same answer, and an error where it has one,
told as one of the network or with the word of the caller. -/
theorem m6_map_xyzt (p : Proj α) (h : p.body ≠ .Single) (x y z t : α) (w : Direction) (r : Report) :
    Proj.map_xyzt p x y z t w r = Except.mapError (fun e => Proj.facade_error (α := α) e r) (Proj.trans_coord p ⟨x, y, z, t⟩ w) := by
  unfold Proj.map_xyzt Proj.trans_coord
  cases k : p.body with
  | Single => exact absurd k h
  | Native op => cases w <;> rfl
  | Iso q => rfl

/-- The conversions of two, three and four coordinates agree: those that are not given are 0. -/
theorem m6_conversions (p : Proj α) (x y z : α) (w : Direction) (r : Report) :
    Proj.convert_xyz p x y z = (Proj.convert_xyzt p x y z 0.0).map (fun q => (q.1, q.2.1, q.2.2.1)) ∧
      (Proj.map_f64 p x y w r).map (fun q => q) = (Proj.map_xyzt p x y 0.0 0.0 w r).map (fun c => (c.x, c.y)) := by
  constructor
  · unfold Proj.convert_xyz Proj.convert_xyzt Proj.map_xyz
    cases Proj.map_xyzt p x y z 0.0 Direction.Forward Report.Conversion <;> rfl
  · unfold Proj.map_f64 Proj.map_xyz
    cases Proj.map_xyzt p x y 0.0 0.0 w r <;> rfl

/-- The version without errors gives the converted point when there is one. -/
theorem m6_map_or_inf (p : Proj α) (x y z : α) (w : Direction) :
    (∀ c, Proj.map_xyz p x y z w .Conversion = .ok c → Proj.map_or_inf p x y z w = (c.x, c.y, c.z)) ∧
      (∀ e, Proj.map_xyz p x y z w .Conversion = .error e → Proj.map_or_inf p x y z w = (Gen.proj.bounds.HUGE, Gen.proj.bounds.HUGE, Gen.proj.bounds.HUGE)) := by
  constructor <;> (intro c h; unfold Proj.map_or_inf; rw [h])

/-- A pair of CRS has no scale factors: they are refused, wherever the point is. -/
theorem m6_factors_pair (p : Proj α) (q : Gen.proj_iso.IsoPipeline α) (h : p.body = .Iso q) (lon lat : α) :
    ∃ e, Proj.factors p lon lat = .error e := by
  unfold Proj.factors; rw [h]; exact ⟨_, rfl⟩

/-- Only an object that is one CRS has an area of use. -/
theorem m6_area_of_use (p : Proj α) (h : p.body ≠ .Single) : Proj.area_of_use p = .error .UnknownAreaOfUse := by
  unfold Proj.area_of_use
  cases k : p.body with
  | Single => exact absurd k h
  | _ => rfl

/-- An object without a text has no definition, and an operation has the same definition in both orders of the axes. -/
theorem m6_definition (p : Proj α) :
    (p.definition = "" → Proj.def' p = .error .Definition) ∧
      ((∀ q, p.body ≠ .Iso q) → Proj.definition_in_authority_order p = Proj.def' p) := by
  constructor
  · intro h; unfold Proj.def'; rw [h]; rfl
  · intro h; unfold Proj.definition_in_authority_order
    cases k : p.body with
    | Iso q => exact absurd k (h q)
    | _ => rfl

/-- Only a pipeline can be turned round as a whole: a pair of CRS, one CRS, and an operation without its steps are
refused. -/
theorem m6_create_inverse (p : Proj α) (h : (∀ op, p.body ≠ .Native op) ∨ p.pipeline = none) :
    ∃ e, Proj.coordoperation_create_inverse p = .error e := by
  unfold Proj.coordoperation_create_inverse
  cases k : p.body with
  | Native op =>
    rcases h with h | h
    · exact absurd k (h op)
    · rw [h]; exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- A name `authority:code` is one of EPSG whatever the case of its letters and the space around it. -/
theorem m6_is_epsg (d a c : String) (h : Rs.splitOnce (Rs.trim d) (Rs.pChar ':') = some (a, c)) :
    is_epsg (α := α) d = true ↔ Rs.eqIgnoreCase a "EPSG" = true ∧ ∀ ch ∈ c.toList, Rs.isDigit (Rs.cp ch) = true := by
  unfold is_epsg
  rw [h]
  simp [Rs.chars]

end ProjModel.M6ProjMap
