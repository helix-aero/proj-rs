-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.bound_ops.s18
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s06
import ProjModel.Gen.iso19111.select.s08
import ProjModel.Gen.iso19111.select.s12

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.select.geodetic_to_crs {α : Type} [Num α] (base : (Gen.iso19111.model.Crs α)) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.engine.Operation α))) := do
  if (match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false) = true then
    return none
  let horizontal := match crs with | Gen.iso19111.model.Crs.Compound compound => Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 | _ => none
  let crs'1 := horizontal.getD crs
  let context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) base crs'1 context
  let operations := t'2
  let t'3 ← Rs.okOr ((operations.find? (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ((Gen.iso19111.select.grid_names (α := α)) operation).isEmpty)).or (Rs.getO operations 0)) (Gen.iso19111.model.FactoryError.Format ("no operation from the base of " ++ (Gen.iso19111.model.Crs.name (α := α) crs'1)))
  let chosen := t'3
  let t'4 ← (Gen.iso19111.select.export_operation (α := α)) chosen db
  let text := t'4
  Except.mapError (fun (error : Gen.engine.CreateError) => Gen.iso19111.model.FactoryError.Format ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) (Except.map some ((Gen.engine.Operation.create (α := α)) text))

def Gen.iso19111.select.base_to_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.engine.Operation α))) := do
  if (match crs with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true then
    return none
  let some base := (Gen.iso19111.select.reference_base (α := α)) crs
    | throw (Gen.iso19111.model.FactoryError.Format "a CRS has no geodetic base to prepare its candidates")
  (Gen.iso19111.select.geodetic_to_crs (α := α)) base crs db

def Gen.iso19111.select.geocentric_to_lon_lat {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.engine.Operation α)) := do
  let Gen.iso19111.model.Crs.Geodetic geocentric := crs
    | throw (Gen.iso19111.model.FactoryError.Format "not a geocentric CRS")
  let t'2 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) "unnamed crs" (Gen.iso19111.model.GeodeticCRS.datum (α := α) geocentric) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geocentric) ((Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
  let lon_lat := Gen.iso19111.model.Crs.Geographic t'2
  let context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) crs lon_lat context
  let operations := t'3
  let t'4 := operations
  if ¬ ((t'4.size = 1)) then
    throw (Gen.iso19111.model.FactoryError.Format "no single operation from a geocentric CRS to geographic")
  let operation := Rs.idx t'4 0
  let t'5 ← (Gen.iso19111.select.export_operation (α := α)) operation db
  let text := t'5
  Except.mapError (fun (error : Gen.engine.CreateError) => Gen.iso19111.model.FactoryError.Format ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) ((Gen.engine.Operation.create (α := α)) text)

def Gen.iso19111.select.creation_warning {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (filter : (Gen.iso19111.select.CandidateFilter α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (log : Gen.iso19111.select.PipelineLog) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.select.PipelineLog)) := do
  let mut log := log
  let mut known := context
  let (t'1, t'2) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) known Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
  known := t'2
  let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source target known
  let known_ops := t'3.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Gen.iso19111.select.CandidateFilter.keeps (α := α) filter operation)
  let t'4 := known_ops
  if ¬ ((t'4.size = 1)) then
    return (false, log)
  let operation := Rs.idx t'4 0
  let grids := ((Gen.iso19111.select.proj_grids (α := α)) operation db).toOption.getD ((Gen.iso19111.select.grid_names (α := α)) operation)
  let on_disk := grids.all (fun (grid : String) => (Gen.gridpath.known_available (α := α)) grid)
  let instantiable := on_disk && ((Gen.iso19111.select.export' (α := α)) operation source target db).toOption.isSome
  if instantiable = true then
    return (false, log)
  log := ({ log with creation := log.creation.push ((Gen.iso19111.alternatives.LogLine.debug (α := α)) (((Gen.iso19111.select.missing_grid_message (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) grids) ++ (Gen.iso19111.alternatives.WARN_SUFFIX (α := α) : String))) } : Gen.iso19111.select.PipelineLog)
  return (true, log)

end ProjModel
