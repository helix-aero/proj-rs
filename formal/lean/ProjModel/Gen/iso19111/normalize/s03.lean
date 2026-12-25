-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.normalize.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] partial def Gen.iso19111.normalize.has_no_horizontal_axes {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Vertical _ => true | Gen.iso19111.model.Crs.Derived derived => (Gen.iso19111.normalize.has_no_horizontal_axes (α := α)) (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) derived) | Gen.iso19111.model.Crs.Compound compound => (Option.map (Gen.iso19111.normalize.has_no_horizontal_axes (α := α)) (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0)).getD false | _ => false

@[nospecialize] def Gen.iso19111.normalize.ends_to_switch {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Bool × Bool) :=
  (let swap_source := (Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) source; let swap_target := (Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) target; match ((Gen.iso19111.normalize.has_no_horizontal_axes (α := α)) source, (Gen.iso19111.normalize.has_no_horizontal_axes (α := α)) target) with | (false, true) => (swap_source, swap_source) | (true, false) => (swap_target, swap_target) | _ => (swap_source, swap_target))

end ProjModel
