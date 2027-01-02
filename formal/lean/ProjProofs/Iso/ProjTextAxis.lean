import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s03

/-! # CRS to PROJ string: axis order, angular unit steps, prime meridian -/

namespace ProjProofs.ProjTextG6

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

/-- The four directions a horizontal slot of `+order=` can name. -/
def Slots : List String := ["1", "-1", "2", "-2"]

private theorem split_two (a b : String) (ha : a ∈ Slots) (hb : b ∈ Slots) :
    Rs.split (a ++ "," ++ b) (Rs.pChar ',') = #[a, b] := by
  simp only [Slots, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  have key : ∀ (s : String) (l : List Char) (r : List String), s.toList = l →
      Rs.splitGo (Rs.pChar ',') l.length l = r → Rs.split s (Rs.pChar ',') = r.toArray := by
    intro s l r h1 h2
    unfold Rs.split
    rw [← String.length_toList, h1, h2]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    exact key _ _ _ (by simp; rfl) rfl

private theorem pair_reads (a b : String) (ha : a ∈ Slots) (hb : b ∈ Slots) (unit : UnitOfMeasure ℝ)
    (kind : AxisKind) :
    ∃ x y, axis_for_slot a unit kind = .ok x ∧ axis_for_slot b unit kind = .ok y ∧
      axis_pair (some (a ++ "," ++ b)) unit kind = .ok #[x, y] ∧
      (a ≠ b → axes_order #[x, y] = if a = "1" ∧ b = "2" then none else some (a ++ "," ++ b)) ∧
      (a ≠ b → axis_order_text #[x, y] = if a = "1" ∧ b = "2" then none else some (a ++ "," ++ b)) := by
  have hs := split_two a b ha hb
  unfold axis_pair
  simp only [hs]
  rw [if_neg (show ¬ Int.ofNat #[a, b].size < (2 : Int) by simp)]
  simp only [Slots, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> cases kind <;>
    simp [Rs.slice, Rs.sequence, axis_for_slot, bind, Except.bind, pure, Except.pure] <;>
    refine ⟨?_, ?_⟩ <;> rfl

/-- Reading `+order=a,b` into axes and writing the axes back gives the same swap: none for `1,2`,
`a,b` for every other pair of distinct slots, geographic and projected alike. -/
theorem order_round_trip (a b : String) (ha : a ∈ Slots) (hb : b ∈ Slots) (hab : a ≠ b)
    (unit : UnitOfMeasure ℝ) (kind : AxisKind) :
    ∃ axes, axis_pair (some (a ++ "," ++ b)) unit kind = .ok axes ∧
      axes_order axes = if a = "1" ∧ b = "2" then none else some (a ++ "," ++ b) := by
  obtain ⟨x, y, _, _, h, h1, _⟩ := pair_reads a b ha hb unit kind
  exact ⟨_, h, h1 hab⟩

/-- The same for the writer of geographic CRS (`axis_order_text`). -/
theorem order_round_trip_text (a b : String) (ha : a ∈ Slots) (hb : b ∈ Slots) (hab : a ≠ b)
    (unit : UnitOfMeasure ℝ) (kind : AxisKind) :
    ∃ axes, axis_pair (some (a ++ "," ++ b)) unit kind = .ok axes ∧
      axis_order_text axes = if a = "1" ∧ b = "2" then none else some (a ++ "," ++ b) := by
  obtain ⟨x, y, _, _, h, _, h2⟩ := pair_reads a b ha hb unit kind
  exact ⟨_, h, h2 hab⟩

/-- A slot becomes an axis whose direction names the same slot again. -/
theorem slot_round_trip (slot : String) (h : slot ∈ Slots) (unit : UnitOfMeasure ℝ) (kind : AxisKind) :
    ∃ axis, axis_for_slot slot unit kind = .ok axis ∧ axis_slot (α := ℝ) axis.direction = some slot ∧
      axis.unit = unit := by
  simp only [Slots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases kind <;> exact ⟨_, rfl, rfl, rfl⟩

/-- The step into radians and the step out of radians answer for the same CRS with the same unit, whatever it is; both are
absent for a CRS without axis or in radians. -/
theorem angular_steps_mirror (g : GeographicCRS ℝ) :
    (∃ u, u ≠ "rad" ∧ angular_text g = some u ∧
      angular_to_radians g = some ("+proj=unitconvert +xy_in=" ++ u ++ " +xy_out=rad") ∧
      radians_to_angular g = some ("+proj=unitconvert +xy_in=rad +xy_out=" ++ u)) ∨
    (angular_text g = none ∧ angular_to_radians g = none ∧ radians_to_angular g = none) := by
  unfold angular_to_radians radians_to_angular
  have k : ∀ u, angular_text g = some u → u ≠ "rad" := by
    intro u h
    unfold angular_text at h
    cases e : Rs.getO g.coordinate_system'.axes' (0 : Int) with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e] at h
      change (if decide (Gen.iso19111.transform_export.unit_text a.unit' ≠ "rad") = true then
        some (Gen.iso19111.transform_export.unit_text a.unit') else none) = some u at h
      split at h
      · rename_i d; cases h; simpa using d
      · cases h
  cases h : angular_text g with
  | none => exact .inr ⟨rfl, rfl, rfl⟩
  | some u => exact .inl ⟨u, k u h, rfl, rfl, rfl⟩

end ProjProofs.ProjTextG6
