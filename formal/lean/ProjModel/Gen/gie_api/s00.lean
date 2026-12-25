-- Written by formal/extract from src/gie_api.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gie_api.DEFAULT_STEP {α : Type} [Num α] : α :=
  (1.0e-5 : α)

structure Gen.gie_api.Factors (α : Type) where
  meridional_scale : α
  parallel_scale : α
  areal_scale : α
  angular_distortion : α
  meridian_parallel_angle : α
  meridian_convergence : α
  tissot_semimajor : α
  tissot_semiminor : α
  dx_dlam : α
  dx_dphi : α
  dy_dlam : α
  dy_dphi : α
deriving Inhabited

@[nospecialize] def Gen.gie_api.FACTOR_EPS {α : Type} [Num α] : α :=
  (1.0e-12 : α)

@[nospecialize] def Gen.gie_api.inside_pole {α : Type} [Num α] (lat : α) (h : α) : α :=
  (let limit := (Rs.fracPi2 : α) - h; if (Num.abs lat) ≤ limit then lat else (if lat < (0.0 : α) then (-limit) else limit))

@[nospecialize] def Gen.gie_api.Factors.beq {α : Type} [Num α] (a b : (Gen.gie_api.Factors α)) : Bool :=
  (decide (Num.eq a.meridional_scale b.meridional_scale)) && (decide (Num.eq a.parallel_scale b.parallel_scale)) && (decide (Num.eq a.areal_scale b.areal_scale)) && (decide (Num.eq a.angular_distortion b.angular_distortion)) && (decide (Num.eq a.meridian_parallel_angle b.meridian_parallel_angle)) && (decide (Num.eq a.meridian_convergence b.meridian_convergence)) && (decide (Num.eq a.tissot_semimajor b.tissot_semimajor)) && (decide (Num.eq a.tissot_semiminor b.tissot_semiminor)) && (decide (Num.eq a.dx_dlam b.dx_dlam)) && (decide (Num.eq a.dx_dphi b.dx_dphi)) && (decide (Num.eq a.dy_dlam b.dy_dlam)) && (decide (Num.eq a.dy_dphi b.dy_dphi))

@[nospecialize] def Gen.gie_api.OPERATIONS {α : Type} [Num α] : (Array String) :=
  #["adams_hemi", "adams_ws1", "adams_ws2", "aea", "aeqd", "affine",
    "airy", "aitoff", "alsk", "apian", "august", "axisswap",
    "bacon", "bertin1953", "bipc", "boggs", "bonne", "calcofi",
    "cart", "cass", "cc", "ccon", "cea", "chamb",
    "collg", "col_urban", "comill", "crast", "defmodel", "deformation",
    "denoy", "dsea", "airocean", "eck1", "eck2", "eck3",
    "eck4", "eck5", "eck6", "eqearth", "eqc", "eqdc",
    "euler", "etmerc", "fahey", "fouc", "fouc_s", "gall",
    "geoc", "geogoffset", "geos", "gins8", "gn_sinu", "gnom",
    "goode", "gridshift", "gs48", "gs50", "guyou", "hammer",
    "hatano", "healpix", "rhealpix", "helmert", "hgridshift", "horner",
    "hourglass", "igh", "igh_o", "imoll", "imoll_o", "imw_p",
    "interrupted", "isea", "ivea", "kav5", "kav7", "krovak",
    "labrd", "laea", "lagrng", "larr", "lask", "lonlat",
    "latlon", "lcc", "lcca", "leac", "lee_os", "loxim",
    "lsat", "mbt_s", "mbt_fps", "mbtfpp", "mbtfpq", "mbtfps",
    "merc", "mil_os", "mill", "misrsom", "mod_krovak", "moll",
    "molobadekas", "molodensky", "murd1", "murd2", "murd3", "natearth",
    "natearth2", "nell", "nell_h", "nicol", "nsper", "nzmg",
    "noop", "ob_tran", "ocea", "oea", "omerc", "ortel",
    "ortho", "pconic", "patterson", "peirce_q", "pipeline", "poly",
    "pop", "push", "putp1", "putp2", "putp3", "putp3p",
    "putp4p", "putp5", "putp5p", "putp6", "putp6p", "qua_aut",
    "qsc", "robin", "rouss", "rpoly", "s2", "sch",
    "set", "sinu", "som", "somerc", "spilhaus", "stere",
    "sterea", "gstmerc", "tcc", "tcea", "times", "tinshift",
    "tissot", "tmerc", "tmerczoned", "tobmerc", "topocentric", "tpeqd",
    "tpers", "tsea", "unitconvert", "ups", "urm5", "urmfps",
    "utm", "vandg", "vandg2", "vandg3", "vandg4", "vertoffset",
    "vitk1", "vgridshift", "wag1", "wag2", "wag3", "wag4",
    "wag5", "wag6", "wag7", "webmerc", "weren", "wink1",
    "wink2", "wintri", "xyzgridshift"]

@[nospecialize] def Gen.gie_api.list_ellps {α : Type} [Num α] : (Array String) :=
  (Gen.ellipsoid.PJ_ELLPS (α := α) : (Array (String × String × α × α × Bool))).map (fun (row : (String × String × α × α × Bool)) => row.1)

@[nospecialize] def Gen.gie_api.list_operations {α : Type} [Num α] : (Array String) :=
  (Gen.gie_api.OPERATIONS (α := α) : (Array String))

end ProjModel
