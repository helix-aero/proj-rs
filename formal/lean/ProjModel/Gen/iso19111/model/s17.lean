-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s16

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'3 := Gen.iso19111.wkt.export_datum_standalone (α := α) self formatter
  match t'3 with
  | .ok (t'1, t'2) =>
    formatter := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, formatter)

@[nospecialize] def Gen.iso19111.model.Datum.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.Datum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  match self with
  | Gen.iso19111.model.Datum.Geodetic datum =>
    let t'4 := Gen.iso19111.model.GeodeticReferenceFrame.export_to_wkt (α := α) datum formatter
    match t'4 with
    | .ok (t'2, t'3) =>
      formatter := t'3
    | .error _ => pure ()
    let t'5 ← Except.map (fun x => x.1) t'4
    return (t'5, formatter)
  | Gen.iso19111.model.Datum.Vertical datum =>
    let t'8 := Gen.iso19111.wkt.export_vertical_datum (α := α) datum formatter
    formatter := t'8
    let t'9 := formatter.result
    formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
    return (t'9, formatter)
  | Gen.iso19111.model.Datum.Engineering datum =>
    let t'12 := Gen.iso19111.wkt.export_engineering_datum (α := α) datum formatter
    formatter := t'12
    let t'13 := formatter.result
    formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
    return (t'13, formatter)

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let geodetic := match Rs.getO self.members 0 with | some (Gen.iso19111.model.Datum.Geodetic _) => true | _ => false
  if (geodetic = true) ∧ (¬ ((formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true))) then
    let t'2 := Gen.iso19111.wkt.export_ensemble_as_datum (α := α) self formatter
    formatter := t'2
  else
    let t'4 := Gen.iso19111.wkt.export_ensemble (α := α) self formatter
    formatter := t'4
  let t'5 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'5, formatter)

end ProjModel
