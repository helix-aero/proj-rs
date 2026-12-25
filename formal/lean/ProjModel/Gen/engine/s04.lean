-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.datum_ops.s00
import ProjModel.Gen.engine.datum_ops.s03
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02
import ProjModel.Gen.projections.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.build_helmert {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.datum_ops.build (α := α)) "helmert" params frame
  Rs.okOr t'1 (Gen.engine.CreateError.IllegalValue "helmert")

@[nospecialize] def Gen.engine.CATALOGUE {α : Type} [Num α] : (Array (Gen.engine.Built α)) :=
  #[({ name := "tmerc", keys := #["approx", "algo"], build := Gen.engine.build_tmerc (α := α) } : (Gen.engine.Built α)), ({ name := "etmerc", keys := #[], build := Gen.engine.build_etmerc (α := α) } : (Gen.engine.Built α)), ({ name := "utm", keys := #["zone", "south", "approx", "algo"], build := Gen.engine.build_utm (α := α) } : (Gen.engine.Built α)), ({ name := "lcc", keys := #["lat_1", "lat_2"], build := Gen.engine.build_lcc (α := α) } : (Gen.engine.Built α)), ({ name := "merc", keys := #["lat_ts"], build := Gen.engine.build_merc (α := α) } : (Gen.engine.Built α)), ({ name := "helmert", keys := (Gen.engine.datum_ops.HELMERT_KEYS (α := α) : (Array String)), build := Gen.engine.build_helmert (α := α) } : (Gen.engine.Built α)),
    ({ name := "cart", keys := #[], build := Gen.engine.build_cart (α := α) } : (Gen.engine.Built α)), ({ name := "geocent", keys := #[], build := Gen.engine.build_geocent (α := α) } : (Gen.engine.Built α)), ({ name := "longlat", keys := #[], build := Gen.engine.build_longlat (α := α) } : (Gen.engine.Built α)), ({ name := "latlong", keys := #[], build := Gen.engine.build_longlat (α := α) } : (Gen.engine.Built α)), ({ name := "latlon", keys := #[], build := Gen.engine.build_longlat (α := α) } : (Gen.engine.Built α)), ({ name := "lonlat", keys := #[], build := Gen.engine.build_longlat (α := α) } : (Gen.engine.Built α))]

@[nospecialize] def Gen.engine.catalogue {α : Type} [Num α] : (Array (Gen.engine.Built α)) :=
  (Gen.engine.CATALOGUE (α := α) : (Array (Gen.engine.Built α)))

@[nospecialize] def Gen.engine.own_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  ((Option.map (fun (spec : (Gen.engine.Built α)) => spec.keys) ((Gen.engine.catalogue (α := α)).find? (fun (spec : (Gen.engine.Built α)) => decide (spec.name = name)))).or ((Gen.engine.datum_ops.extra_keys (α := α)) name)).or ((Gen.projections.extra_keys (α := α)) name)

@[nospecialize] def Gen.engine.check_keys {α : Type} [Num α] (name : String) (params : Gen.engine.Params) : (Except Gen.engine.CreateError Unit) := do
  let some extra := (Gen.engine.own_keys (α := α)) name
    | return ()
  let rotated := if name = "ob_tran" then (((Gen.engine.Params.text (α := α) params "o_proj").bind (Gen.engine.own_keys (α := α))).getD #[]) else #[]
  for key in Gen.engine.Params.keys (α := α) params do
    if ((((Gen.engine.GLOBAL_KEYS (α := α) : (Array String)).contains key) = true) ∨ ((extra.contains key) = true)) ∨ ((rotated.contains key) = true) then
      continue
    throw (Gen.engine.CreateError.UnknownParameter key)
  return ()

end ProjModel
