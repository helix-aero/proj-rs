import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02

/-! # `iso19111::projstring`: the axes written by `+order` are the ones read back -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.projstring
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

private theorem parts : Rs.split "1,-2" (Rs.pChar ',') = #["1", "-2"] ∧ Rs.split "-1,2" (Rs.pChar ',') = #["-1", "2"] ∧
    Rs.split "-1,-2" (Rs.pChar ',') = #["-1", "-2"] ∧ Rs.split "2,1" (Rs.pChar ',') = #["2", "1"] ∧
    Rs.split "2,-1" (Rs.pChar ',') = #["2", "-1"] ∧ Rs.split "-2,1" (Rs.pChar ',') = #["-2", "1"] ∧
    Rs.split "-2,-1" (Rs.pChar ',') = #["-2", "-1"] := by decide +kernel

private theorem read (o s t : String) (h : Rs.split o (Rs.pChar ',') = #[s, t]) (u : UnitOfMeasure α) (k : AxisKind) (c d : Axis α)
    (hc : axis_for_slot s u k = .ok c) (hd : axis_for_slot t u k = .ok d) : axis_pair (some o) u k = .ok #[c, d] := by
  unfold axis_pair
  simp only [h, show ¬ Int.ofNat (#[s, t] : Array String).size < (2 : Int) by simp, ite_false]
  have e : (Rs.slice #[s, t] 0 2).map (fun x => axis_for_slot x u k) = #[axis_for_slot s u k, axis_for_slot t u k] := by
    simp [Rs.slice]
  show Rs.sequence ((Rs.slice #[s, t] 0 2).map (fun x => axis_for_slot x u k)) = _
  rw [e, hc, hd]; rfl

/-- One axis of longitude, east or west, and one of latitude, north or south, in either order: the text of `+order` that is written
for them, nothing at all for east then north, is read back as two axes with the same directions, in the same order. -/
theorem m5_order_round_trip (a b : Axis α) (u : UnitOfMeasure α) (k : AxisKind)
    (h : (a.direction ∈ ["east", "west"] ∧ b.direction ∈ ["north", "south"]) ∨ (a.direction ∈ ["north", "south"] ∧ b.direction ∈ ["east", "west"])) :
    ∃ c d, axis_pair (axis_order_text #[a, b]) u k = .ok #[c, d] ∧ c.direction = a.direction ∧ d.direction = b.direction ∧ c.unit = u ∧ d.unit = u := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := parts
  have e : ∃ c : Axis α, axis_for_slot "1" u k = .ok c ∧ c.direction = "east" ∧ c.unit = u := by cases k <;> exact ⟨_, rfl, rfl, rfl⟩
  have w : ∃ c : Axis α, axis_for_slot "-1" u k = .ok c ∧ c.direction = "west" ∧ c.unit = u := by cases k <;> exact ⟨_, rfl, rfl, rfl⟩
  have n : ∃ c : Axis α, axis_for_slot "2" u k = .ok c ∧ c.direction = "north" ∧ c.unit = u := by cases k <;> exact ⟨_, rfl, rfl, rfl⟩
  have s : ∃ c : Axis α, axis_for_slot "-2" u k = .ok c ∧ c.direction = "south" ∧ c.unit = u := by cases k <;> exact ⟨_, rfl, rfl, rfl⟩
  have z : Rs.split "1,2" (Rs.pChar ',') = #["1", "2"] := by decide +kernel
  have z' : axis_pair none u k = axis_pair (α := α) (some "1,2") u k := by
    unfold axis_pair
    simp only [z, show ¬ Int.ofNat (#["1", "2"] : Array String).size < (2 : Int) by simp, ite_false]
  have x0 : Rs.idx #[a, b] 0 = a := rfl
  have x1 : Rs.idx #[a, b] 1 = b := rfl
  have x : axis_order_text #[a, b] = (do
      let f ← axis_slot (α := α) a.direction
      let g ← axis_slot (α := α) b.direction
      if f = "1" ∧ g = "2" then none else some (f ++ "," ++ g)) := by
    unfold axis_order_text
    simp only [show ¬ Int.ofNat (#[a, b] : Array (Axis α)).size < (2 : Int) by simp, ite_false, x0, x1, Axis.direction']
  rw [x]
  obtain ⟨c1, e1, e2, e3⟩ := e
  obtain ⟨c2, w1, w2, w3⟩ := w
  obtain ⟨c3, n1, n2, n3⟩ := n
  obtain ⟨c4, s1, s2, s3⟩ := s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨h | h, g | g⟩ | ⟨h | h, g | g⟩ <;> rw [h, g]
  · exact ⟨c1, c3, z'.trans (read _ _ _ z u k _ _ e1 n1), e2, n2, e3, n3⟩
  · exact ⟨c1, c4, read "1,-2" _ _ p1 u k _ _ e1 s1, e2, s2, e3, s3⟩
  · exact ⟨c2, c3, read "-1,2" _ _ p2 u k _ _ w1 n1, w2, n2, w3, n3⟩
  · exact ⟨c2, c4, read "-1,-2" _ _ p3 u k _ _ w1 s1, w2, s2, w3, s3⟩
  · exact ⟨c3, c1, read "2,1" _ _ p4 u k _ _ n1 e1, n2, e2, n3, e3⟩
  · exact ⟨c3, c2, read "2,-1" _ _ p5 u k _ _ n1 w1, n2, w2, n3, w3⟩
  · exact ⟨c4, c1, read "-2,1" _ _ p6 u k _ _ s1 e1, s2, e2, s3, e3⟩
  · exact ⟨c4, c2, read "-2,-1" _ _ p7 u k _ _ s1 w1, s2, w2, s3, w3⟩

end ProjModel.Gen.iso19111.projstring
