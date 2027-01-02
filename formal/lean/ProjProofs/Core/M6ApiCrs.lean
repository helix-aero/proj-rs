import ProjProofs.LemmasC
import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.api.crs.s05
import ProjModel.Gen.api.crs.s07
import ProjModel.Gen.api.crs.s11
import ProjModel.Gen.api.crs.s17
import ProjModel.Gen.api.crs.s22
import ProjModel.Gen.api.metadata
import ProjModel.Gen.api.transformer

/-! # `api::crs`: a CRS of the public interface

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6ApiCrs

open Gen.api.crs LotC

variable {α : Type} [Num α]

/-- An empty text, or one with nothing but space, is refused, and so is one with a zero in it; a CRS that is made keeps the
context it was asked in. -/
theorem m6_from_user_input (c : Gen.api.context.Context α) (t : String) :
    ((Rs.trim t).isEmpty = true → ∃ m, Crs.from_user_input c t = .error (.InvalidInput m)) ∧
    (Rs.contains t (Rs.pChar '\x00') = true → ∃ m, Crs.from_user_input c t = .error (.InvalidInput m)) ∧
    (∀ r, Crs.from_user_input c t = .ok r → r.context = c) := by
  refine ⟨fun h => ?_, fun h => ?_, fun r h => ?_⟩
  · unfold Crs.from_user_input; dsimp only; rw [ite_eq_left h]; exact ⟨_, rfl⟩
  · unfold Crs.from_user_input; dsimp only
    by_cases k : (Rs.trim t).isEmpty = true
    · rw [ite_eq_left k]; exact ⟨_, rfl⟩
    · rw [ite_eq_right k, ite_eq_left h]; exact ⟨_, rfl⟩
  · unfold Crs.from_user_input at h; dsimp only at h
    by_cases k : (Rs.trim t).isEmpty = true
    · rw [ite_eq_left k] at h; cases h
    · rw [ite_eq_right k] at h
      by_cases k2 : Rs.contains t (Rs.pChar '\x00') = true
      · rw [ite_eq_left k2] at h; cases h
      · rw [ite_eq_right k2] at h
        obtain ⟨o, -, h⟩ := bind_eq_ok h
        have h := Except.ok.inj h
        rw [← h]

/-- Without its database a CRS is written in no form: the three exports give the error of the database. -/
theorem m6_exports_without_database (c : Crs α) (v : WktVersion) (e : Gen.api.error.Error) (h : Crs.database c = .error e) :
    Crs.to_proj_string c = .error e ∧ Crs.to_projjson c = .error e ∧ Crs.to_wkt c v = .error e := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Crs.to_proj_string; rw [h]; rfl
  · unfold Crs.to_projjson; rw [h]; rfl
  · unfold Crs.to_wkt; rw [h]; rfl

/-- Every failure of an export is told as one of an export. -/
theorem m6_export_errors (c : Crs α) (e : Gen.api.error.Error) :
    (Crs.database c = .error e → ∃ m, e = .Export m) ∧ (Crs.to_proj_string c = .error e → ∃ m, e = .Export m) ∧
      (Crs.to_projjson c = .error e → ∃ m, e = .Export m) := by
  have base : ∀ {β : Type} (x : Except Gen.iso19111.model.FactoryError β) (e : Gen.api.error.Error),
      Except.mapError (fun error => Gen.api.error.Error.Export ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) x = .error e →
        ∃ m, e = .Export m := by
    intro β x e h
    cases x with
    | ok a => cases h
    | error a => exact ⟨_, (Except.error.inj h).symm⟩
  refine ⟨fun h => base _ _ h, fun h => ?_, fun h => ?_⟩
  · unfold Crs.to_proj_string at h
    cases k : Crs.database c with
    | error a => rw [k] at h; cases h; exact base _ _ k
    | ok d => rw [k] at h; exact base _ _ h
  · unfold Crs.to_projjson at h
    cases k : Crs.database c with
    | error a => rw [k] at h; cases h; exact base _ _ k
    | ok d => rw [k] at h; exact base _ _ h

/-- Two versions of WKT are never written with the same rules. -/
theorem m6_wkt_versions (a b : WktVersion) (h : WktVersion.convention (α := α) a = WktVersion.convention (α := α) b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by simp [WktVersion.convention]))

/-- A CRS without a domain has no name of area and no area; an area that is given is the one of the first domain, with
its four sides at their place. -/
theorem m6_area_of_use (c : Crs α) :
    (Rs.getO (Gen.iso19111.model.Crs.domains (α := α) c.object) 0 = none → Crs.area_of_use c = none ∧ Crs.area_name c = none) ∧
    (∀ d b, Rs.getO (Gen.iso19111.model.Crs.domains (α := α) c.object) 0 = some d → Gen.iso19111.model.ObjectDomain.bounding_box d = some b →
      Crs.area_of_use c = some ⟨Gen.iso19111.model.BoundingBox.west_bound_longitude b, Gen.iso19111.model.BoundingBox.south_bound_latitude b,
        Gen.iso19111.model.BoundingBox.east_bound_longitude b, Gen.iso19111.model.BoundingBox.north_bound_latitude b⟩) := by
  constructor
  · intro h
    constructor
    · unfold Crs.area_of_use; rw [h]; rfl
    · unfold Crs.area_name; rw [h]; rfl
  · intro d b h h2
    unfold Crs.area_of_use; rw [h]
    simp only [Option.bind_eq_bind, Option.bind_some, h2]
    rfl

/-- The kind of a CRS does not depend on how it is written: a geodetic CRS is geographic or geocentric after its axes. -/
theorem m6_kind (c : Gen.api.context.Context α) :
    (∀ g, Crs.kind (⟨.Geographic g, c⟩ : Crs α) = .Geographic) ∧ (∀ g, Crs.kind (⟨.Geodetic (.Geographic g), c⟩ : Crs α) = .Geographic) ∧
      (∀ g, Crs.kind (⟨.Geodetic (.Geocentric g), c⟩ : Crs α) = .Geocentric) ∧ (∀ g, Crs.kind (⟨.Projected g, c⟩ : Crs α) = .Projected) ∧
      (∀ g, Crs.kind (⟨.Compound g, c⟩ : Crs α) = .Compound) ∧ (∀ g, Crs.kind (⟨.Bound g, c⟩ : Crs α) = .Bound) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A builder starts with the axes of the authority, no area, and the approximate operations allowed. -/
theorem m6_builder (a b : Crs α) :
    (Gen.api.transformer.Transformer.builder a b).order = .Authority ∧ (Gen.api.transformer.Transformer.builder a b).area = none ∧
      (Gen.api.transformer.Transformer.builder a b).ballpark = .Allowed ∧ (Gen.api.transformer.Transformer.builder a b).only_best = .Default ∧
      (Gen.api.transformer.Transformer.builder a b).source = a ∧ (Gen.api.transformer.Transformer.builder a b).target = b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Over the reals, two operations are said to be equal exactly when all that is told of them is the same. -/
theorem m6_operation_beq (a b : Gen.api.transformer.OperationInfo ℝ) :
    Gen.api.transformer.OperationInfo.beq a b = true ↔ a = b := by
  obtain ⟨n, x, p, k⟩ := a
  obtain ⟨n', x', p', k'⟩ := b
  unfold Gen.api.transformer.OperationInfo.beq
  cases x <;> cases x' <;> simp [Num.eq, and_assoc]

end ProjModel.M6ApiCrs
