-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.has_d_prefix {α : Type} [Num α] (name : String) : Bool :=
  (Option.map (fun (head : (Array Int)) => decide (head.map Rs.lowerI = #[(68 : Int), (95 : Int)].map Rs.lowerI)) (if 0 ≤ (2 : Int) ∧ (2 : Int) ≤ Int.ofNat (Rs.bytes name).size then some (Rs.slice (Rs.bytes name) 0 (2 : Int)) else none)).getD false

@[nospecialize] def Gen.iso19111.identify.UNKNOWN_BASED_ON {α : Type} [Num α] : String :=
  "Unknown based on "

@[nospecialize] def Gen.iso19111.identify.starts_unknown_based {α : Type} [Num α] (name : String) : Bool :=
  (decide ((Rs.slen name) ≥ (Rs.slen (Gen.iso19111.identify.UNKNOWN_BASED_ON (α := α) : String)))) && (Rs.eqIgnoreCase (Rs.sliceStr name 0 (Rs.slen (Gen.iso19111.identify.UNKNOWN_BASED_ON (α := α) : String))) (Gen.iso19111.identify.UNKNOWN_BASED_ON (α := α) : String))

@[nospecialize] def Gen.iso19111.identify.insignificant {α : Type} [Num α] (name : String) : Bool :=
  (name.isEmpty || (Rs.eqIgnoreCase name "unknown")) || (Rs.eqIgnoreCase name "unnamed")

@[nospecialize] def Gen.iso19111.identify.prefer {α : Type} [Num α] (left_wins : Bool) (right_wins : Bool) : Ordering :=
  match (left_wins, right_wins) with | (true, false) => Ordering.lt | (false, true) => Ordering.gt | _ => Ordering.eq

@[nospecialize] def Gen.iso19111.identify.BALLPARK_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Ballpark geocentric translation"

@[nospecialize] def Gen.iso19111.identify.NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

structure Gen.iso19111.identify.CandidateFlags where
  name_equivalent : Bool
  non_matching_id : Bool
deriving Inhabited, Repr, DecidableEq

end ProjModel
