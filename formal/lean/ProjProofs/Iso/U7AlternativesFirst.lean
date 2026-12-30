import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.alternatives.s16

/-! # `iso19111::alternatives`: the first candidate of a point -/

set_option linter.unusedSimpArgs false

namespace ProjModel.U7AlternativesFirst

open ProjModel Gen.iso19111.alternatives

local notation "Coord" => Gen.engine.Coord
local notation "Way" => Gen.proj.Direction

variable {α : Type} [Num α]

theorem u7_range : Rs.rangeI 0 ((2 : Int) + 1) = ((0 : ℤ) :: (Rs.rangeI 1 (2 + 1)).toList).toArray := by
  rw [LotC.rangeI_cons 0 (2 + 1) (by norm_num)]
  simp

/-- The first candidate that `suggest` gives, with nothing excluded, decides alone when its operation answers or misses the network: no other one is
tried. Its result is the result, a grid that the network did not give is the error `Network`. -/
theorem u7_transform_from_first (a : Alternatives α) (x : Coord α) (w : Way) (log : Array LogLine) (i : ℤ) (op : Gen.engine.Operation α)
    (hs : a.suggest (a.box_point x w) #[none, none] (if a.policy = .Warn ∧ a.warn = false then .InstantiableOnly else .Any) w = some i)
    (hp : (Rs.idx a.items i).pipeline a.grids = some op) :
    (∀ y, apply op x w = .ok y → (a.transform_from x w log).1.1 = .ok y) ∧
    (apply op x w = .error .NetworkUnavailable → (a.transform_from x w log).1.1 = .error .Network) := by
  have hs' : a.suggest (a.box_point x w) #[none, none] (if a.policy = .Warn ∧ ¬ a.warn = true then .InstantiableOnly else .Any) w = some i := by
    simpa only [Bool.not_eq_true] using hs
  constructor
  · intro y ha
    unfold Alternatives.transform_from
    rw [u7_range]
    generalize (Rs.rangeI 1 (2 + 1)).toList = l
    simp only [List.forIn_toArray, List.forIn_cons, hs', hp, ha, gt_iff_lt, lt_self_iff_false, ↓reduceIte]
    split <;> rfl
  · intro ha
    unfold Alternatives.transform_from
    rw [u7_range]
    generalize (Rs.rangeI 1 (2 + 1)).toList = l
    simp only [List.forIn_toArray, List.forIn_cons, hs', hp, ha, gt_iff_lt, lt_self_iff_false, ↓reduceIte]
    split <;> rfl

/-- Under `ONLY_BEST=YES`, when `suggest` gives a candidate, it is the only one tried, and the result is complete: the answer of its operation, the error `Network` when the network did
not give its grid, and for any other failure, or without an operation, its message of the missing grid. -/
theorem u7_transform_from_only_best (a : Alternatives α) (x : Coord α) (w : Way) (log : Array LogLine) (i : ℤ) (hq : a.policy = .Error)
    (hs : a.suggest (a.box_point x w) #[none, none] .Any w = some i) :
    (a.transform_from x w log).1.1 = match ((Rs.idx a.items i).pipeline a.grids).map fun op => apply op x w with
      | some (.ok y) => .ok y
      | some (.error .NetworkUnavailable) => .error .Network
      | _ => .error (.MissingGrid (Rs.idx a.items i).grid_message) := by
  have hs' : a.suggest (a.box_point x w) #[none, none] (if a.policy = .Warn ∧ ¬ a.warn = true then .InstantiableOnly else .Any) w = some i := by
    rw [ite_eq_right (by rw [hq]; rintro ⟨h, -⟩; cases h)]; exact hs
  cases hp : (Rs.idx a.items i).pipeline a.grids with
  | some op =>
    cases ha : apply op x w with
    | ok y => rw [Option.map_some, ha]; exact (u7_transform_from_first a x w log i op (by simpa only [Bool.not_eq_true] using hs') hp).1 y ha
    | error e =>
      by_cases he : e = .NetworkUnavailable
      · subst he
        rw [Option.map_some, ha]
        exact (u7_transform_from_first a x w log i op (by simpa only [Bool.not_eq_true] using hs') hp).2 ha
      · unfold Alternatives.transform_from
        rw [u7_range]
        generalize (Rs.rangeI 1 (2 + 1)).toList = l
        simp only [List.forIn_toArray, List.forIn_cons, hs', hp, ha, gt_iff_lt, lt_self_iff_false, ↓reduceIte, Option.map_some]
        simp only [hq]
        cases e <;> first | exact absurd rfl he | (split <;> rfl)
  | none =>
    unfold Alternatives.transform_from
    rw [u7_range]
    generalize (Rs.rangeI 1 (2 + 1)).toList = l
    simp only [List.forIn_toArray, List.forIn_cons, hs', hp, gt_iff_lt, lt_self_iff_false, ↓reduceIte, Option.map_none]
    simp only [hq]
    split <;> rfl

end ProjModel.U7AlternativesFirst
