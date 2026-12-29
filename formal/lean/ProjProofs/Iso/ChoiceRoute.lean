import ProjProofs.LemmasC
import ProjModel.Gen.api.transformer

/-! # `api::transformer`: a missing grid is an error, never a silent substitute -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.api.transformer

open LotC

variable {α : Type} [Num α]

/-- A transformer whose best operation misses a grid refuses every point, both ways, with that message. -/
theorem map_unavailable (self : Transformer α) (msg : String) (h : self.route = .Unavailable msg)
    (coord : Gen.engine.Coord α) (way : Gen.proj.Direction) : self.map coord way = .error (.MissingGrid msg) := by
  unfold Transformer.map
  rw [h]
  cases way <;> rfl

/-- The same for a slice: it fails as soon as it has one point, and an empty one is left empty. -/
theorem map_slice_unavailable (self : Transformer α) (msg : String) (h : self.route = .Unavailable msg)
    (coords : Array (Gen.engine.Coord α)) (way : Gen.proj.Direction) :
    self.map_slice coords way = if coords = #[] then .ok #[] else .error (.MissingGrid msg) := by
  unfold Transformer.map_slice
  rw [h]
  dsimp only
  by_cases c : coords = #[]
  · subst c
    rw [if_pos rfl, rangeI_nil 0 (Int.ofNat (#[] : Array (Gen.engine.Coord α)).size) (by simp)]
    rfl
  · have s : 0 < coords.size := Array.size_pos_iff.mpr c
    rw [if_neg c, rangeI_cons 0 (Int.ofNat coords.size) (by simpa using s), ← Array.forIn_toList]
    simp [List.forIn_cons, map_unavailable self msg h, except_bind_error]

/-- A `TransformerBuilder` only makes a transformer without its grid when the policy is not `Error`. -/
theorem select_unavailable (self : TransformerBuilder α) (policy : Gen.iso19111.alternatives.BestPolicy) (msg : String)
    (h : self.select policy = .ok (.Unavailable msg)) : policy ≠ .Error := by
  unfold TransformerBuilder.select at h
  obtain ⟨db, _, h⟩ := bind_eq_ok h
  obtain ⟨area, _, h⟩ := bind_eq_ok h
  obtain ⟨sel, _, h⟩ := bind_eq_ok h
  dsimp only at h
  cases sel with
  | Several a => cases h
  | Single best =>
    cases best with
    | Pipeline definition x name accuracy ballpark =>
      obtain ⟨op, _, h⟩ := bind_eq_ok h
      cases h
    | MissingGrid m =>
      dsimp only at h
      split_ifs at h with p
      exact p
    | Refused m => cases h

end ProjModel.Gen.api.transformer
