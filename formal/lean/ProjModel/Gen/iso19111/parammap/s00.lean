-- Written by formal/extract from src/iso19111/parammap.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.parammap.GRID_METHOD_NAME_CODES {α : Type} [Num α] : (Array (String × String)) :=
  #[("Vertical Offset by Grid Interpolation (NZLVD)", "1071"), ("Vertical Offset by Grid Interpolation (BEV AT)", "1080"), ("Vertical Offset by Grid Interpolation (gtx)", "1084"), ("Vertical Offset by Grid Interpolation (asc)", "1085"), ("Vertical Offset by Grid Interpolation (PL txt)", "1101"), ("Vertical Offset by Grid Interpolation (gtg)", "1129"),
    ("Vertical Offset using NEU velocity grid (NTv2_Vel)", "1113"), ("Vertical Offset by velocity grid (NRCan NTv2_Vel)", "1113"), ("Geocentric translations using NEU velocity grid (gtg)", "1144"), ("Geocen translations by grid (gtg) & Geocen translations NEU velocities (gtg)", "1142"), ("Position Vector (geocen) & Geocen translations NEU velocities (gtg)", "1143")]

@[nospecialize] def Gen.iso19111.parammap.canonical_name {α : Type} [Num α] (name : String) : String :=
  String.ofList (((Rs.chars name).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '{') ∨ (ch = '}') ∨ (ch = '(') ∨ (ch = ')') ∨ (ch = '.') ∨ (ch = '&') ∨ (ch = ','))))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList

end ProjModel
