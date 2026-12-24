-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.identify

def BALLPARK_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Ballpark geocentric translation"

structure CandidateFlags where
  name_equivalent : Bool
  non_matching_id : Bool
deriving Inhabited, Repr, DecidableEq

def NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

def UNKNOWN_BASED_ON {α : Type} [Num α] : String :=
  "Unknown based on "

def insignificant {α : Type} [Num α] (name : String) : Bool :=
  (name.isEmpty || (Rs.eqIgnoreCase name "unknown")) || (Rs.eqIgnoreCase name "unnamed")

def prefer {α : Type} [Num α] (left_wins : Bool) (right_wins : Bool) : Ordering :=
  match (left_wins, right_wins) with | (true, false) => Ordering.lt | (false, true) => Ordering.gt | _ => Ordering.eq

def starts_unknown_based {α : Type} [Num α] (name : String) : Bool :=
  (decide ((Rs.slen name) ≥ (Rs.slen (Gen.iso19111.identify.UNKNOWN_BASED_ON (α := α) : String)))) && (Rs.eqIgnoreCase (Rs.sliceStr name 0 (Rs.slen (Gen.iso19111.identify.UNKNOWN_BASED_ON (α := α) : String))) (Gen.iso19111.identify.UNKNOWN_BASED_ON (α := α) : String))

end Gen.iso19111.identify

end ProjModel
