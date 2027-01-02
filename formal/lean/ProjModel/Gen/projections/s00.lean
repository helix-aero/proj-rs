-- Written by formal/extract from src/projections/mod.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.forces_sphere_factors {α : Type} [Num α] (name : String) : Bool :=
  match name with | "adams_hemi" | "adams_ws1" | "adams_ws2" | "airy" | "aitoff" | "apian" | "august" | "bacon" | "bertin1953" | "bipc" | "boggs" | "cc" | "chamb" | "collg" | "comill" | "crast" | "denoy" | "eck1" | "eck2" | "eck3" | "eck4" | "eck5" | "eck6" | "euler" | "fahey" | "fouc" | "fouc_s" | "gall" | "gins8" | "gn_sinu" | "gnom" | "goode" | "gs48" | "guyou" | "hammer" | "hatano" | "igh" | "igh_o" | "imoll" | "imoll_o" | "kav5" | "kav7" | "lagrng" | "larr" | "lask" | "lee_os" | "loxim" | "mbt_fps" | "mbt_s" | "mbtfpp" | "mbtfpq" | "mbtfps" | "mil_os" | "mill" | "moll" | "murd1" | "murd2" | "murd3" | "natearth" | "natearth2" | "nell" | "nell_h" | "nicol" | "nsper" | "ocea" | "oea" | "ortel" | "patterson" | "pconic" | "peirce_q" | "putp1" | "putp2" | "putp3" | "putp3p" | "putp4p" | "putp5" | "putp5p" | "putp6" | "putp6p" | "qua_aut" | "robin" | "rpoly" | "tcc" | "tcea" | "times" | "tissot" | "tpeqd" | "tpers" | "urm5" | "urmfps" | "vandg" | "vandg3" | "vandg4" | "vitk1" | "wag1" | "wag2" | "wag3" | "wag4" | "wag5" | "wag6" | "wag7" | "weren" | "wink1" | "wink2" | "wintri" => true | _ => false

end ProjModel
