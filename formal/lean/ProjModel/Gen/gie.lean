-- Written by formal/extract from src/gie.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.gie

structure Counts where
  passed : Int
  failed : Int
  skipped : Int
deriving Inhabited, Repr, DecidableEq

inductive Readiness where
  | Ready
  | Unsupported
  | Rejected
  | RejectedNoInverse
deriving Inhabited, Repr, DecidableEq
def Readiness.toIdx : Readiness → Int
  | .Ready => 0
  | .Unsupported => 1
  | .Rejected => 2
  | .RejectedNoInverse => 3

structure Report where
  counts : Gen.gie.Counts
  notes : (Array String)
deriving Inhabited, Repr, DecidableEq

def decorative {α : Type} [Num α] (line : String) : Bool := Id.run do
  let mut chars := Rs.chars line
  let t'1 := Rs.getO chars 0
  chars := Rs.slice chars 1 (Int.ofNat chars.size)
  let .some first := t'1
    | return false
  if (((Rs.isAlnum (Rs.cp first)) = true) ∨ (first = '+')) ∨ (first = '<') then
    return false
  return decide ((Int.ofNat ((Rs.slice (Rs.chars line) 0 (5 : Int)).filter (fun (ch : Char) => decide (ch = first))).size) ≥ (5 : Int))

def deg_to_rad {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  ({ x := Rs.toRadians coord.x, y := Rs.toRadians coord.y, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def errno_name {α : Type} [Num α] (error : Gen.engine.TransformError) : String :=
  match error with | Gen.engine.TransformError.OutsideDomain => "coord_transfm_outside_projection_domain" | Gen.engine.TransformError.OutsideGrid => "coord_transfm_outside_grid" | Gen.engine.TransformError.MissingTime => "coord_transfm_missing_time" | Gen.engine.TransformError.InvalidCoord => "coord_transfm_invalid_coord" | Gen.engine.TransformError.NoInverse => "no_inverse_op" | Gen.engine.TransformError.NonFinite => "coord_transfm_invalid_coord" | Gen.engine.TransformError.NetworkUnavailable => "network_error"

def split_tag {α : Type} [Num α] (line : String) : (String × String) := Id.run do
  let TAGS : (Array String) := #["operation", "accept", "expect", "roundtrip", "direction", "tolerance",
    "require_grid", "ignore", "skip", "banner", "verbose", "echo",
    "crs_src", "crs_dst", "use_proj4_init_rules"]
  for tag in TAGS do
    if ((line = tag) ∨ ((Rs.startsWith line (Rs.pStr (tag ++ " "))) = true)) ∨ ((Rs.startsWith line (Rs.pStr (tag ++ "\t"))) = true) then
      return (tag, Rs.trim (Rs.sliceStr line (Rs.slen tag) (Rs.slen line)))
  return ("", line)

def strip_comment {α : Type} [Num α] (line : String) : String :=
  (Rs.getO (Rs.split line (Rs.pChar '#')) 0).getD line

end Gen.gie

end ProjModel
