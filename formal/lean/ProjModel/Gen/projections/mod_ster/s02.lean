-- Written by formal/extract from src/projections/mod_ster.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.projections.mod_ster.s00
import ProjModel.Gen.projections.mod_ster.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.mod_ster.ModSter.toKernel {α : Type} [Num α] (self : (Gen.projections.mod_ster.ModSter α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.mod_ster.ModSter.forward (α := α) self, inverse := Gen.projections.mod_ster.ModSter.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.mod_ster.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let input_es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let input_a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth
  let ellipsoid := decide (¬ Num.eq input_es (0.0 : α))
  let mut t'1 : (α × α × (Array (Gen.projections.mod_ster.Complex α)) × α × α) := default
  let t'2 := name
  match t'2 with
  | "mil_os" =>
    t'1 := ((20.0 : α), (18.0 : α), (Gen.projections.mod_ster.MIL_OS (α := α) : (Array (Gen.projections.mod_ster.Complex α))), input_a, (0.0 : α))
  | "lee_os" =>
    t'1 := ((-165.0 : α), (-10.0 : α), (Gen.projections.mod_ster.LEE_OS (α := α) : (Array (Gen.projections.mod_ster.Complex α))), input_a, (0.0 : α))
  | "gs48" =>
    t'1 := ((-96.0 : α), (39.0 : α), (Gen.projections.mod_ster.GS48 (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
  | "alsk" =>
    if (ellipsoid = true) then
      t'1 := ((-152.0 : α), (64.0 : α), (Gen.projections.mod_ster.ALSK_E (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6378206.4 : α), (Gen.projections.mod_ster.ALASKA_ES (α := α) : α))
    else
      match t'2 with
      | "alsk" =>
        t'1 := ((-152.0 : α), (64.0 : α), (Gen.projections.mod_ster.ALSK_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
      | "gs50" =>
        if (ellipsoid = true) then
          t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_E (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6378206.4 : α), (Gen.projections.mod_ster.ALASKA_ES (α := α) : α))
        else
          match t'2 with
          | "gs50" =>
            t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
          | _ =>
            return none
      | _ =>
        match t'2 with
        | "gs50" =>
          t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
        | _ =>
          return none
  | _ =>
    match t'2 with
    | "alsk" =>
      t'1 := ((-152.0 : α), (64.0 : α), (Gen.projections.mod_ster.ALSK_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
    | "gs50" =>
      if (ellipsoid = true) then
        t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_E (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6378206.4 : α), (Gen.projections.mod_ster.ALASKA_ES (α := α) : α))
      else
        match t'2 with
        | "gs50" =>
          t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
        | _ =>
          return none
    | _ =>
      match t'2 with
      | "gs50" =>
        t'1 := ((-120.0 : α), (45.0 : α), (Gen.projections.mod_ster.GS50_S (α := α) : (Array (Gen.projections.mod_ster.Complex α))), (6370997.0 : α), (0.0 : α))
      | _ =>
        return none
  let (lam0_deg, phi0_deg, coeff, a, es) := t'1
  let e := Num.sqrt es
  let phi0 := Rs.toRadians phi0_deg
  let chio := if ¬ Num.eq es (0.0 : α) then ((Gen.projections.mod_ster.conformal (α := α)) phi0 e) else phi0
  let mut placed := frame
  let t'19 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) a es)
  placed := ({ placed with earth := t'19 } : (Gen.engine.Frame α))
  placed := ({ placed with factor_es := es } : (Gen.engine.Frame α))
  placed := ({ placed with lam0 := Rs.toRadians lam0_deg } : (Gen.engine.Frame α))
  placed := ({ placed with phi0 := phi0 } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.mod_ster.ModSter.toKernel (α := α) ({ coeff := coeff, phi0 := phi0, schio := Num.sin chio, cchio := Num.cos chio, e := e } : (Gen.projections.mod_ster.ModSter α))))

end ProjModel
