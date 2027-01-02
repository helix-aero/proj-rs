import ProjProofs.LemmasC
import ProjModel.Gen.crs.s00

/-! # `crs`: small functions of the search of a path between two CRS

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6CrsText

open Gen.crs LotC

variable {α : Type} [Num α]

/-! ## The steps -/

/-! ## Codes and units -/

/-- A code read from `EPSG:n` is a whole number of 32 bits, whatever the case of the authority; another authority has none. -/
theorem m6_authority_code (t a c : String) (h : Rs.splitOnce t (Rs.pChar ':') = some (a, c)) :
    authority_code (α := α) t = if Rs.eqIgnoreCase a "EPSG" = true then (Rs.parseInt 0 (2 ^ 32 - 1) c).toOption else none := by
  unfold authority_code
  rw [h]
  by_cases k : Rs.eqIgnoreCase a "EPSG" = true <;> simp [k]

/-- A parameter without a unit is taken as it is; a unit of a kind that is not known is refused. -/
theorem m6_param_number (p : RawParam α) (k : String) :
    (p.unit_type = "" → param_number p k = .ok p.value) ∧
    (p.unit_type ∉ ["angle", "length", "scale", ""] → ∃ e, param_number p k = .error e) ∧
    (p.unit_type = "length" → p.conv = none → ∃ e, param_number p k = .error e) := by
  unfold param_number
  refine ⟨fun h => by simp [h], fun h => ?_, fun h h2 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · simp only [h, h2]; exact ⟨_, rfl⟩

end ProjModel.M6CrsText
