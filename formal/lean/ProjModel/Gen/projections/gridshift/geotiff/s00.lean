-- Written by formal/extract from src/projections/gridshift/geotiff/mod.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.contained {α : Type} [Num α] {T' : Type} [Inhabited T'] (read : (Unit → (Except Unit T'))) : (Except Unit T') :=
  read ()

@[nospecialize] def Gen.projections.gridshift.geotiff.is_tiff {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  ((decide ((Int.ofNat bytes.size) ≥ (4 : Int))) && (((decide ((Rs.idx bytes (0 : Int)) = (73 : Int))) && (decide ((Rs.idx bytes (1 : Int)) = (73 : Int)))) || ((decide ((Rs.idx bytes (0 : Int)) = (77 : Int))) && (decide ((Rs.idx bytes (1 : Int)) = (77 : Int)))))) && (((((decide ((Rs.idx bytes (2 : Int)) = (42 : Int))) && (decide ((Rs.idx bytes (3 : Int)) = (0 : Int)))) || ((decide ((Rs.idx bytes (3 : Int)) = (42 : Int))) && (decide ((Rs.idx bytes (2 : Int)) = (0 : Int))))) || ((decide ((Rs.idx bytes (2 : Int)) = (43 : Int))) && (decide ((Rs.idx bytes (3 : Int)) = (0 : Int))))) || ((decide ((Rs.idx bytes (3 : Int)) = (43 : Int))) && (decide ((Rs.idx bytes (2 : Int)) = (0 : Int)))))

@[nospecialize] def Gen.projections.gridshift.geotiff.contained_written {α : Type} [Num α] {T' : Type} [Inhabited T'] (read : (Unit → (Except Unit T'))) : (Except Unit T') :=
  read ()

end ProjModel
