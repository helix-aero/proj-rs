-- Written by formal/extract from src/bin/support/lists.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.dms
import ProjModel.Gen.listing

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.lists.ellipsoids {α : Type} [Num α] : String := Id.run do
  let mut out : String := ""
  for entry in (Gen.listing.ELLIPSOIDS (α := α) : (Array Gen.listing.EllipsoidEntry)) do
    out := out ++ ((Rs.padLeft 9 ' ' entry.id') ++ " " ++ (Rs.padRight 16 ' ' entry.major) ++ " " ++ (Rs.padRight 16 ' ' entry.ell) ++ " " ++ entry.name ++ "\n")
  return out

@[nospecialize] def Gen.bin.lists.units {α : Type} [Num α] : String := Id.run do
  let mut out : String := ""
  for unit in (Gen.listing.linear_units (α := α)).getD default do
    let factor : String := ((Gen.bin.dms.format_number (α := α)) "%.15g" unit.conv_factor).getD default
    out := out ++ ((Rs.padLeft 12 ' ' unit.short_name) ++ " " ++ (Rs.padRight 20 ' ' factor) ++ " " ++ unit.name ++ "\n")
  return out

end ProjModel
