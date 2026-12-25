-- Written by formal/extract from src/projections/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.adams.s00
import ProjModel.Gen.projections.aea.s00
import ProjModel.Gen.projections.aeqd.s00
import ProjModel.Gen.projections.affine.s00
import ProjModel.Gen.projections.airocean.s00
import ProjModel.Gen.projections.airy.s00
import ProjModel.Gen.projections.axisswap.s00
import ProjModel.Gen.projections.bipc.s00
import ProjModel.Gen.projections.bonne.s00
import ProjModel.Gen.projections.calcofi.s00
import ProjModel.Gen.projections.cass.s00
import ProjModel.Gen.projections.ccon.s00
import ProjModel.Gen.projections.cea.s00
import ProjModel.Gen.projections.chamb.s00
import ProjModel.Gen.projections.col_urban.s00
import ProjModel.Gen.projections.conversions.s00
import ProjModel.Gen.projections.ellip.s00
import ProjModel.Gen.projections.eqc.s00
import ProjModel.Gen.projections.eqdc.s00
import ProjModel.Gen.projections.geos.s00
import ProjModel.Gen.projections.gnom.s00
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.guyou.s00
import ProjModel.Gen.projections.healpix.s00
import ProjModel.Gen.projections.hourglass.s00
import ProjModel.Gen.projections.imw_p.s00
import ProjModel.Gen.projections.interrupt.s00
import ProjModel.Gen.projections.interrupted.s00
import ProjModel.Gen.projections.krovak.s00
import ProjModel.Gen.projections.labrd.s00
import ProjModel.Gen.projections.laea.s00
import ProjModel.Gen.projections.lagrng.s00
import ProjModel.Gen.projections.lcca.s00
import ProjModel.Gen.projections.misc.s00
import ProjModel.Gen.projections.mod_ster.s00
import ProjModel.Gen.projections.models.s01
import ProjModel.Gen.projections.more.s00
import ProjModel.Gen.projections.nsper.s00
import ProjModel.Gen.projections.nzmg.s00
import ProjModel.Gen.projections.ob_tran.s00
import ProjModel.Gen.projections.ocea.s00
import ProjModel.Gen.projections.oea.s00
import ProjModel.Gen.projections.omerc.s00
import ProjModel.Gen.projections.ortho.s00
import ProjModel.Gen.projections.patterson.s00
import ProjModel.Gen.projections.peirce.s00
import ProjModel.Gen.projections.polyhedral.s00
import ProjModel.Gen.projections.qsc.s00
import ProjModel.Gen.projections.robin.s00
import ProjModel.Gen.projections.rouss.s00
import ProjModel.Gen.projections.s2.s00
import ProjModel.Gen.projections.sch.s00
import ProjModel.Gen.projections.simple.s00
import ProjModel.Gen.projections.som.s00
import ProjModel.Gen.projections.sphere2.s00
import ProjModel.Gen.projections.sphere3.s00
import ProjModel.Gen.projections.sphere_ops.s00
import ProjModel.Gen.projections.spheroid.s00
import ProjModel.Gen.projections.spilhaus.s00
import ProjModel.Gen.projections.stere.s00
import ProjModel.Gen.projections.sterea.s00
import ProjModel.Gen.projections.tmerczoned.s00
import ProjModel.Gen.projections.topocentric.s00
import ProjModel.Gen.projections.tpeqd.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  match (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((Gen.projections.simple.extra_keys (α := α)) name).or ((Gen.projections.adams.extra_keys (α := α)) name)).or ((Gen.projections.aeqd.extra_keys (α := α)) name)).or ((Gen.projections.affine.extra_keys (α := α)) name)).or ((Gen.projections.airocean.extra_keys (α := α)) name)).or ((Gen.projections.axisswap.extra_keys (α := α)) name)).or ((Gen.projections.airy.extra_keys (α := α)) name)).or ((Gen.projections.bipc.extra_keys (α := α)) name)).or ((Gen.projections.calcofi.extra_keys (α := α)) name)).or ((Gen.projections.cass.extra_keys (α := α)) name)).or ((Gen.projections.ccon.extra_keys (α := α)) name)).or ((Gen.projections.cea.extra_keys (α := α)) name)).or ((Gen.projections.chamb.extra_keys (α := α)) name)).or ((Gen.projections.col_urban.extra_keys (α := α)) name)).or ((Gen.projections.conversions.extra_keys (α := α)) name)).or ((Gen.projections.ellip.extra_keys (α := α)) name)).or ((Gen.projections.geos.extra_keys (α := α)) name)).or ((Gen.projections.gnom.extra_keys (α := α)) name)).or ((Gen.projections.gridshift.extra_keys (α := α)) name)).or ((Gen.projections.guyou.extra_keys (α := α)) name)).or ((Gen.projections.imw_p.extra_keys (α := α)) name)).or ((Gen.projections.healpix.extra_keys (α := α)) name)).or ((Gen.projections.hourglass.extra_keys (α := α)) name)).or ((Gen.projections.interrupt.extra_keys (α := α)) name)).or ((Gen.projections.interrupted.extra_keys (α := α)) name)).or ((Gen.projections.krovak.extra_keys (α := α)) name)).or ((Gen.projections.labrd.extra_keys (α := α)) name)).or ((Gen.projections.laea.extra_keys (α := α)) name)).or ((Gen.projections.lcca.extra_keys (α := α)) name)).or ((Gen.projections.lagrng.extra_keys (α := α)) name)).or ((Gen.projections.misc.extra_keys (α := α)) name)).or ((Gen.projections.more.extra_keys (α := α)) name)).or ((Gen.projections.mod_ster.extra_keys (α := α)) name)).or ((Gen.projections.models.extra_keys (α := α)) name)).or ((Gen.projections.nsper.extra_keys (α := α)) name)).or ((Gen.projections.nzmg.extra_keys (α := α)) name)).or ((Gen.projections.ob_tran.extra_keys (α := α)) name)).or ((Gen.projections.ocea.extra_keys (α := α)) name)).or ((Gen.projections.oea.extra_keys (α := α)) name)).or ((Gen.projections.omerc.extra_keys (α := α)) name)).or ((Gen.projections.patterson.extra_keys (α := α)) name)).or ((Gen.projections.peirce.extra_keys (α := α)) name)).or ((Gen.projections.polyhedral.extra_keys (α := α)) name)).or ((Gen.projections.qsc.extra_keys (α := α)) name)).or ((Gen.projections.robin.extra_keys (α := α)) name)).or ((Gen.projections.rouss.extra_keys (α := α)) name)).or ((Gen.projections.s2.extra_keys (α := α)) name)).or ((Gen.projections.sch.extra_keys (α := α)) name)).or ((Gen.projections.som.extra_keys (α := α)) name)).or ((Gen.projections.sphere2.extra_keys (α := α)) name)).or ((Gen.projections.sphere3.extra_keys (α := α)) name)).or ((Gen.projections.sphere_ops.extra_keys (α := α)) name)).or ((Gen.projections.spheroid.extra_keys (α := α)) name)).or ((Gen.projections.spilhaus.extra_keys (α := α)) name)).or ((Gen.projections.stere.extra_keys (α := α)) name)).or ((Gen.projections.sterea.extra_keys (α := α)) name)).or ((Gen.projections.tmerczoned.extra_keys (α := α)) name)).or ((Gen.projections.tpeqd.extra_keys (α := α)) name)).or ((Gen.projections.topocentric.extra_keys (α := α)) name) with
  | some keys =>
    return some keys
  | _ =>
    pure ()
  match name with
  | "aea" | "leac" =>
    return some (Gen.projections.aea.KEYS (α := α) : (Array String))
  | "bonne" =>
    return some (Gen.projections.bonne.KEYS (α := α) : (Array String))
  | "eqc" =>
    return some (Gen.projections.eqc.KEYS (α := α) : (Array String))
  | "eqdc" =>
    return some (Gen.projections.eqdc.KEYS (α := α) : (Array String))
  | "ortho" =>
    return some (Gen.projections.ortho.KEYS (α := α) : (Array String))
  | _ =>
    return none

end ProjModel
