-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.Base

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

end Gen.iso19111.identify

end ProjModel
