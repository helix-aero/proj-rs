-- Written by formal/extract from src/gie_api.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine
import ProjModel.Gen.iso19111.projstring
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.gie_api

inductive BatchError where
  | Uniform (f0 : Gen.engine.TransformError)
  | Mixed
deriving Inhabited, Repr, DecidableEq

def DEFAULT_STEP {α : Type} [Num α] : α :=
  (1.0e-5 : α)

def FACTOR_EPS {α : Type} [Num α] : α :=
  (1.0e-12 : α)

structure Factors (α : Type) where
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

def Factors.beq {α : Type} [Num α] (a b : (Gen.gie_api.Factors α)) : Bool :=
  (decide (Num.eq a.meridional_scale b.meridional_scale)) && (decide (Num.eq a.parallel_scale b.parallel_scale)) && (decide (Num.eq a.areal_scale b.areal_scale)) && (decide (Num.eq a.angular_distortion b.angular_distortion)) && (decide (Num.eq a.meridian_parallel_angle b.meridian_parallel_angle)) && (decide (Num.eq a.meridian_convergence b.meridian_convergence)) && (decide (Num.eq a.tissot_semimajor b.tissot_semimajor)) && (decide (Num.eq a.tissot_semiminor b.tissot_semiminor)) && (decide (Num.eq a.dx_dlam b.dx_dlam)) && (decide (Num.eq a.dx_dphi b.dx_dphi)) && (decide (Num.eq a.dy_dlam b.dy_dlam)) && (decide (Num.eq a.dy_dphi b.dy_dphi))

def OPERATIONS {α : Type} [Num α] : (Array String) :=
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

def check_factor_range {α : Type} [Num α] (lon : α) (lat : α) : (Except Gen.engine.TransformError Unit) := do
  if (((Num.abs lat) - (Rs.fracPi2 : α)) > (Gen.gie_api.FACTOR_EPS (α := α) : α)) ∨ ((Num.abs lon) > (10.0 : α)) then
    throw Gen.engine.TransformError.InvalidCoord
  return ()

def factors_from_derivatives {α : Type} [Num α] (x_l : α) (y_p : α) (x_p : α) (y_l : α) (lat : α) (es : α) (one_es : α) : (Except Gen.engine.TransformError (Gen.gie_api.Factors α)) := do
  let cosphi := Num.cos lat
  let mut hs := Num.hypot x_p y_p
  let mut k := (Num.hypot x_l y_l) / cosphi
  let mut t'1 : α := default
  if Num.eq es (0.0 : α) then
    t'1 := (1.0 : α)
  else
    let mut t := Num.sin lat
    t := (1.0 : α) - ((es * t) * t)
    let n := Num.sqrt t
    hs := hs * ((t * n) / one_es)
    k := k * n
    t'1 := (t * t) / one_es
  let r := t'1
  let conv := -(Num.atan2 x_p y_p)
  let s := (((y_p * x_l) - (x_p * y_l)) * r) / cosphi
  let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) (s / (hs * k)))
  let thetap := t'2
  let mut t := (k * k) + (hs * hs)
  let a_axis := Num.sqrt (t + ((2.0 : α) * s))
  t := t - ((2.0 : α) * s)
  let t'3 := if t > (0.0 : α) then (Num.sqrt t) else (0.0 : α)
  let b := (0.5 : α) * (a_axis - t'3)
  let a_axis := (0.5 : α) * (a_axis + t'3)
  let t'4 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) ((a_axis - b) / (a_axis + b)))
  let omega := (2.0 : α) * t'4
  return ({ meridional_scale := hs, parallel_scale := k, areal_scale := s, angular_distortion := omega, meridian_parallel_angle := thetap, meridian_convergence := conv, tissot_semimajor := a_axis, tissot_semiminor := b, dx_dlam := x_l, dx_dphi := x_p, dy_dlam := y_l, dy_dphi := y_p } : (Gen.gie_api.Factors α))

def inside_pole {α : Type} [Num α] (lat : α) (h : α) : α :=
  (let limit := (Rs.fracPi2 : α) - h; if (Num.abs lat) ≤ limit then lat else (if lat < (0.0 : α) then (-limit) else limit))

def list_ellps {α : Type} [Num α] : (Array String) :=
  (Gen.ellipsoid.PJ_ELLPS (α := α) : (Array (String × String × α × α × Bool))).map (fun (row : (String × String × α × α × Bool)) => row.1)

def list_operations {α : Type} [Num α] : (Array String) :=
  (Gen.gie_api.OPERATIONS (α := α) : (Array String))

def list_prime_meridians {α : Type} [Num α] : (Array (String × α)) :=
  (Gen.iso19111.projstring.PRIME_MERIDIANS (α := α) : (Array (String × α)))

def pj_deriv {α : Type} [Num α] (lam : α) (phi : α) (h : α) (forward : (α → α → (Except Gen.engine.TransformError (α × α)))) : (Except Gen.engine.TransformError (Array α)) := do
  let mut forward := forward
  let (lam, phi) := (lam + h, phi + h)
  if (Num.abs phi) > (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let step := (2.0 : α) * h
  let t'1 ← forward lam phi
  let (x, y) := t'1
  let (x_l, y_p, x_p, y_l) := (x, y, x, y)
  let mut x_l := x_l
  let mut y_p := y_p
  let mut x_p := x_p
  let mut y_l := y_l
  let phi := phi - step
  if (Num.abs phi) > (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let t'2 ← forward lam phi
  let (x, y) := t'2
  x_l := x_l + x
  y_p := y_p - y
  x_p := x_p - x
  y_l := y_l + y
  let lam := lam - step
  let t'3 ← forward lam phi
  let (x, y) := t'3
  x_l := x_l - x
  y_p := y_p - y
  x_p := x_p - x
  y_l := y_l - y
  let phi := phi + step
  let t'4 ← forward lam phi
  let (x, y) := t'4
  x_l := x_l - x
  y_p := y_p + y
  x_p := x_p + x
  y_l := y_l - y
  let divisor := (2.0 : α) * step
  return #[x_l / divisor, y_p / divisor, x_p / divisor, y_l / divisor]

def xy_dist {α : Type} [Num α] (a : (Gen.engine.Coord α)) (b : (Gen.engine.Coord α)) : α :=
  Num.hypot (a.x - b.x) (a.y - b.y)

end Gen.gie_api

end ProjModel
