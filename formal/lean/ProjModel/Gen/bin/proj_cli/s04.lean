-- Written by formal/extract from src/bin/support/proj_cli.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.proj_cli.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.proj_cli.CrsAxes.of {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.bin.proj_cli.CrsAxes α) := Id.run do
  let axes := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)
  let t'1 := axes
  if ¬ ((2 ≤ t'1.size)) then
    return (Gen.bin.proj_cli.CrsAxes.EAST_NORTH (α := α) : (Gen.bin.proj_cli.CrsAxes α))
  let first := Rs.idx t'1 0
  let second := Rs.idx t'1 1
  let vertical := fun (axis : (Gen.iso19111.model.Axis α)) => match Gen.iso19111.model.Axis.direction' (α := α) axis with | "north" | "south" => true | _ => false
  let named := fun (axis : (Gen.iso19111.model.Axis α)) (prefix' : String) => (Option.map (fun (start : String) => Rs.eqIgnoreCase start prefix') (Rs.getStr (Gen.iso19111.model.Axis.name' (α := α) axis) 0 (Rs.slen prefix'))).getD false
  let northing_first := if ((Gen.iso19111.model.Axis.direction' (α := α) first) = (Gen.iso19111.model.Axis.direction' (α := α) second)) ∧ ((vertical first) = true) then ((named first "northing") && (named second "easting")) else (vertical first)
  let slots := (Option.map (fun (order : (Array Int)) => order.map (fun (slot : Int) => (let axis := if (Int.ofNat slot.natAbs) = (1 : Int) then Gen.bin.proj_cli.Slot.East else Gen.bin.proj_cli.Slot.North; (axis, (Num.ofInt slot.sign : α))))) (Gen.iso19111.model.ProjectedCRS.axis_order (α := α) projected)).getD (Gen.bin.proj_cli.CrsAxes.EAST_NORTH (α := α) : (Gen.bin.proj_cli.CrsAxes α)).slots
  return ({ slots := slots, northing_first := northing_first } : (Gen.bin.proj_cli.CrsAxes α))

end ProjModel
