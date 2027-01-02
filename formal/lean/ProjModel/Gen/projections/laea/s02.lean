-- Written by formal/extract from src/projections/laea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.laea.s00
import ProjModel.Gen.projections.laea.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.laea.Laea.toKernel {α : Type} [Num α] (self : (Gen.projections.laea.Laea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.laea.Laea.forward (α := α) self, inverse := Gen.projections.laea.Laea.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.laea.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "laea" then
    return none
  let t := Num.abs frame.phi0
  let mode := if (Num.abs (t - (Rs.fracPi2 : α))) < (Gen.projections.laea.EPS10 (α := α) : α) then (if frame.phi0 < (0.0 : α) then Gen.projections.laea.Mode.South else Gen.projections.laea.Mode.North) else (if t < (Gen.projections.laea.EPS10 (α := α) : α) then Gen.projections.laea.Mode.Equator else Gen.projections.laea.Mode.Oblique)
  let ellips := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α))
  let (sinb1, cosb1, xmf, ymf, qp, dd, rq) := if ellips = true then (let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth; let qp := (Gen.projmath.authalic_q (α := α)) (1.0 : α) e (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth); match mode with | Gen.projections.laea.Mode.North | Gen.projections.laea.Mode.South => ((0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α), qp, (1.0 : α), (0.0 : α)) | Gen.projections.laea.Mode.Equator => (let rq := Num.sqrt ((0.5 : α) * qp); ((0.0 : α), (0.0 : α), (1.0 : α), (0.5 : α) * qp, qp, (1.0 : α) / rq, rq)) | Gen.projections.laea.Mode.Oblique => (let rq := Num.sqrt ((0.5 : α) * qp); let sinphi := Num.sin frame.phi0; let b1 := (Gen.projmath.authalic_forward (α := α)) frame.phi0 sinphi (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth) e (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth) qp; let sinb1 := Num.sin b1; let cosb1 := Num.cos b1; let dd := (Num.cos frame.phi0) / (((Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sinphi) * sinphi))) * rq) * cosb1); let xmf := rq * dd; let ymf := rq / dd; (sinb1, cosb1, xmf, ymf, qp, dd, rq))) else (let (sinb1, cosb1) := if mode = Gen.projections.laea.Mode.Oblique then (Num.sin frame.phi0, Num.cos frame.phi0) else ((0.0 : α), (0.0 : α)); (sinb1, cosb1, (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α)))
  let n := Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth
  let series := (ellips && (decide ((Num.abs n) < (Gen.projections.laea.SERIES_N (α := α) : α)))) && (match mode with | Gen.projections.laea.Mode.Oblique | Gen.projections.laea.Mode.Equator => true | _ => false)
  let coefficients := fun from' to => ((Gen.projmath.auxlat_coeffs (α := α)) n from' to).filter (fun (_ : (Array α)) => series)
  let (forward_series, inverse_series) := (coefficients Gen.projmath.AuxLat.Geographic Gen.projmath.AuxLat.Authalic, coefficients Gen.projmath.AuxLat.Authalic Gen.projmath.AuxLat.Geographic)
  let kernel := ({ mode := mode, sinb1 := sinb1, cosb1 := cosb1, xmf := xmf, ymf := ymf, qp := qp, dd := dd, rq := rq, phi0 := frame.phi0, ellips := ellips, n := n, e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth, fwd_coeffs := forward_series.getD (Array.replicate (Int.toNat (6 : Int)) (0.0 : α)), inv_coeffs := inverse_series.getD (Array.replicate (Int.toNat (6 : Int)) (0.0 : α)) } : (Gen.projections.laea.Laea α))
  if (forward_series.isSome = true) ∧ (inverse_series.isSome = true) then
    return some ((Gen.engine.classic_step_batch (α := α)) frame (Gen.projections.laea.Laea.toKernel (α := α) kernel) default)
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.laea.Laea.toKernel (α := α) kernel))

end ProjModel
