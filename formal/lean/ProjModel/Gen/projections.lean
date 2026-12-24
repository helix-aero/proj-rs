-- Written by formal/extract from src/projections/mod.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projections.adams
import ProjModel.Gen.projections.aea
import ProjModel.Gen.projections.aeqd
import ProjModel.Gen.projections.affine
import ProjModel.Gen.projections.airocean
import ProjModel.Gen.projections.airy
import ProjModel.Gen.projections.axisswap
import ProjModel.Gen.projections.bipc
import ProjModel.Gen.projections.bonne
import ProjModel.Gen.projections.calcofi
import ProjModel.Gen.projections.cass
import ProjModel.Gen.projections.ccon
import ProjModel.Gen.projections.cea
import ProjModel.Gen.projections.chamb
import ProjModel.Gen.projections.col_urban
import ProjModel.Gen.projections.ellip
import ProjModel.Gen.projections.eqc
import ProjModel.Gen.projections.eqdc
import ProjModel.Gen.projections.geos
import ProjModel.Gen.projections.gnom
import ProjModel.Gen.projections.gridshift
import ProjModel.Gen.projections.guyou
import ProjModel.Gen.projections.healpix
import ProjModel.Gen.projections.hourglass
import ProjModel.Gen.projections.imw_p
import ProjModel.Gen.projections.interrupt
import ProjModel.Gen.projections.interrupted
import ProjModel.Gen.projections.krovak
import ProjModel.Gen.projections.labrd
import ProjModel.Gen.projections.laea
import ProjModel.Gen.projections.lagrng
import ProjModel.Gen.projections.lcca
import ProjModel.Gen.projections.misc
import ProjModel.Gen.projections.mod_ster
import ProjModel.Gen.projections.models
import ProjModel.Gen.projections.more
import ProjModel.Gen.projections.nsper
import ProjModel.Gen.projections.nzmg
import ProjModel.Gen.projections.ob_tran
import ProjModel.Gen.projections.ocea
import ProjModel.Gen.projections.oea
import ProjModel.Gen.projections.omerc
import ProjModel.Gen.projections.ortho
import ProjModel.Gen.projections.patterson
import ProjModel.Gen.projections.peirce
import ProjModel.Gen.projections.polyhedral
import ProjModel.Gen.projections.qsc
import ProjModel.Gen.projections.robin
import ProjModel.Gen.projections.rouss
import ProjModel.Gen.projections.s2
import ProjModel.Gen.projections.sch
import ProjModel.Gen.projections.simple
import ProjModel.Gen.projections.som
import ProjModel.Gen.projections.sphere2
import ProjModel.Gen.projections.sphere3
import ProjModel.Gen.projections.sphere_ops
import ProjModel.Gen.projections.spheroid
import ProjModel.Gen.projections.spilhaus
import ProjModel.Gen.projections.stere
import ProjModel.Gen.projections.sterea
import ProjModel.Gen.projections.tmerczoned
import ProjModel.Gen.projections.topocentric
import ProjModel.Gen.projections.tpeqd

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  match (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((Gen.projections.simple.extra_keys (α := α)) name).or ((Gen.projections.adams.extra_keys (α := α)) name)).or ((Gen.projections.aeqd.extra_keys (α := α)) name)).or ((Gen.projections.affine.extra_keys (α := α)) name)).or ((Gen.projections.airocean.extra_keys (α := α)) name)).or ((Gen.projections.axisswap.extra_keys (α := α)) name)).or ((Gen.projections.airy.extra_keys (α := α)) name)).or ((Gen.projections.bipc.extra_keys (α := α)) name)).or ((Gen.projections.calcofi.extra_keys (α := α)) name)).or ((Gen.projections.cass.extra_keys (α := α)) name)).or ((Gen.projections.ccon.extra_keys (α := α)) name)).or ((Gen.projections.cea.extra_keys (α := α)) name)).or ((Gen.projections.chamb.extra_keys (α := α)) name)).or ((Gen.projections.col_urban.extra_keys (α := α)) name)).or ((Gen.projections.conversions.extra_keys (α := α)) name)).or ((Gen.projections.ellip.extra_keys (α := α)) name)).or ((Gen.projections.geos.extra_keys (α := α)) name)).or ((Gen.projections.gnom.extra_keys (α := α)) name)).or ((Gen.projections.gridshift.extra_keys (α := α)) name)).or ((Gen.projections.guyou.extra_keys (α := α)) name)).or ((Gen.projections.imw_p.extra_keys (α := α)) name)).or ((Gen.projections.healpix.extra_keys (α := α)) name)).or ((Gen.projections.hourglass.extra_keys (α := α)) name)).or ((Gen.projections.interrupt.extra_keys (α := α)) name)).or ((Gen.projections.interrupted.extra_keys (α := α)) name)).or ((Gen.projections.krovak.extra_keys (α := α)) name)).or ((Gen.projections.labrd.extra_keys (α := α)) name)).or ((Gen.projections.laea.extra_keys (α := α)) name)).or ((Gen.projections.lcca.extra_keys (α := α)) name)).or ((Gen.projections.lagrng.extra_keys (α := α)) name)).or ((Gen.projections.misc.extra_keys (α := α)) name)).or ((Gen.projections.more.extra_keys (α := α)) name)).or ((Gen.projections.mod_ster.extra_keys (α := α)) name)).or ((Gen.projections.models.extra_keys (α := α)) name)).or ((Gen.projections.nsper.extra_keys (α := α)) name)).or ((Gen.projections.nzmg.extra_keys (α := α)) name)).or ((Gen.projections.ob_tran.extra_keys (α := α)) name)).or ((Gen.projections.ocea.extra_keys (α := α)) name)).or ((Gen.projections.oea.extra_keys (α := α)) name)).or ((Gen.projections.omerc.extra_keys (α := α)) name)).or ((Gen.projections.patterson.extra_keys (α := α)) name)).or ((Gen.projections.peirce.extra_keys (α := α)) name)).or ((Gen.projections.polyhedral.extra_keys (α := α)) name)).or ((Gen.projections.qsc.extra_keys (α := α)) name)).or ((Gen.projections.robin.extra_keys (α := α)) name)).or ((Gen.projections.rouss.extra_keys (α := α)) name)).or ((Gen.projections.s2.extra_keys (α := α)) name)).or ((Gen.projections.sch.extra_keys (α := α)) name)).or ((Gen.projections.som.extra_keys (α := α)) name)).or ((Gen.projections.sphere2.extra_keys (α := α)) name)).or ((Gen.projections.sphere3.extra_keys (α := α)) name)).or ((Gen.projections.sphere_ops.extra_keys (α := α)) name)).or ((Gen.projections.spheroid.extra_keys (α := α)) name)).or ((Gen.projections.spilhaus.extra_keys (α := α)) name)).or ((Gen.projections.stere.extra_keys (α := α)) name)).or ((Gen.projections.sterea.extra_keys (α := α)) name)).or ((Gen.projections.tmerczoned.extra_keys (α := α)) name)).or ((Gen.projections.tpeqd.extra_keys (α := α)) name)).or ((Gen.projections.topocentric.extra_keys (α := α)) name) with
  | .some keys =>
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

def Gen.projections.forces_sphere_factors {α : Type} [Num α] (name : String) : Bool :=
  match name with | "adams_hemi" | "adams_ws1" | "adams_ws2" | "airy" | "aitoff" | "apian" | "august" | "bacon" | "bipc" | "boggs" | "cc" | "chamb" | "collg" | "comill" | "crast" | "denoy" | "eck1" | "eck2" | "eck3" | "eck4" | "eck5" | "eck6" | "euler" | "fahey" | "fouc" | "fouc_s" | "gall" | "gins8" | "gn_sinu" | "gnom" | "goode" | "gs48" | "guyou" | "hammer" | "hatano" | "igh" | "igh_o" | "imoll" | "imoll_o" | "kav5" | "kav7" | "lagrng" | "larr" | "lask" | "lee_os" | "loxim" | "mbt_fps" | "mbt_s" | "mbtfpp" | "mbtfpq" | "mbtfps" | "mil_os" | "mill" | "moll" | "murd1" | "murd2" | "murd3" | "natearth" | "natearth2" | "nell" | "nell_h" | "nicol" | "nsper" | "ocea" | "oea" | "ortel" | "patterson" | "pconic" | "putp1" | "putp2" | "putp3" | "putp3p" | "putp4p" | "putp5" | "putp5p" | "putp6" | "putp6p" | "qua_aut" | "robin" | "rpoly" | "tcc" | "tcea" | "times" | "tissot" | "tpeqd" | "tpers" | "urm5" | "urmfps" | "vandg" | "vandg3" | "vandg4" | "vitk1" | "wag1" | "wag2" | "wag3" | "wag4" | "wag5" | "wag6" | "wag7" | "weren" | "wink1" | "wink2" | "wintri" => true | _ => false

end ProjModel
