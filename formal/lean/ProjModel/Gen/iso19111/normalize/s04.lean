-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.normalize.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.normalize.reversed.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) := do
  let mut t'1 : (Gen.iso19111.model.Crs α) := default
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    t'1 := Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.normalize.reversed_geographic (α := α)) geographic)
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    t'1 := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic ((Gen.iso19111.normalize.reversed_geographic (α := α)) geographic))
  | Gen.iso19111.model.Crs.Projected projected =>
    t'1 := Gen.iso19111.model.Crs.Projected ((Gen.iso19111.normalize.reversed_projected (α := α)) projected)
  | Gen.iso19111.model.Crs.Compound compound =>
    let t'6 ← (Rs.getO compound.components 0).map fun x => (x, Rs.slice compound.components 1 (Int.ofNat compound.components.size))
    let (first, rest) := t'6
    let t'7 ← (rec') first
    let first'8 := t'7
    let mut name := Gen.iso19111.model.Crs.name (α := α) first'8
    let mut components := #[first'8]
    for component in rest do
      name := name ++ " + "
      name := name ++ (Gen.iso19111.model.Crs.name (α := α) component)
      components := components.push component
    let mut identified := compound.identified
    let t'10 := Gen.iso19111.normalize.reverse_identified (α := α) identified (some name)
    identified := t'10
    t'1 := Gen.iso19111.model.Crs.Compound ({ identified := identified, components := components } : (Gen.iso19111.model.CompoundCRS α))
  | Gen.iso19111.model.Crs.DerivedProjected derived =>
    t'1 := Gen.iso19111.model.Crs.DerivedProjected ((Gen.iso19111.normalize.reversed_derived_projected (α := α)) derived)
  | Gen.iso19111.model.Crs.Engineering engineering =>
    let mut engineering'13 := engineering
    let Gen.iso19111.model.CoordinateSystem.Cartesian kept := engineering'13.coordinate_system
      | return (← none)
    let mut cs := kept
    if (Int.ofNat cs.axes.size) < (2 : Int) then
      return (← none)
    let t'16 := Gen.iso19111.normalize.reverse_cartesian (α := α) cs
    cs := t'16
    engineering'13 := ({ engineering'13 with coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian cs } : (Gen.iso19111.model.EngineeringCRS α))
    let t'18 := Gen.iso19111.normalize.reverse_identified (α := α) engineering'13.identified none
    engineering'13 := ({ engineering'13 with identified := t'18 } : (Gen.iso19111.model.EngineeringCRS α))
    t'1 := Gen.iso19111.model.Crs.Engineering engineering'13
  | _ =>
    return (← none)
  some t'1

@[nospecialize] def Gen.iso19111.normalize.reversed.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.normalize.reversed.once (α := α) (Gen.iso19111.normalize.reversed.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.normalize.reversed {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.normalize.reversed.once (α := α) (Gen.iso19111.normalize.reversed.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.normalize.normalized_crs.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) := do
  if ((Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) crs) = true then
    return (← (Gen.iso19111.normalize.reversed (α := α)) crs)
  let mut t'1 : (Gen.iso19111.model.Crs α) := default
  match crs with
  | Gen.iso19111.model.Crs.Bound bound =>
    let t'3 ← (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)
    t'1 := Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) t'3 (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Gen.iso19111.model.BoundCRS.transformation' (α := α) bound))
  | other =>
    t'1 := other
  some t'1

@[nospecialize] def Gen.iso19111.normalize.normalized_crs.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.normalize.normalized_crs.once (α := α) (Gen.iso19111.normalize.normalized_crs.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.normalize.normalized_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.normalize.normalized_crs.once (α := α) (Gen.iso19111.normalize.normalized_crs.deep (α := α) Rs.loopFuel) crs

end ProjModel
