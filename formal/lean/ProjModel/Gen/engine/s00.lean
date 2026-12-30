-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.coord
import ProjModel.Gen.dms
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.errno
import ProjModel.Gen.error
import ProjModel.Gen.fmath
import ProjModel.Gen.proj_words

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.GLOBAL_KEYS {α : Type} [Num α] : (Array String) :=
  #["proj", "ellps", "datum", "a", "b", "rf",
    "f", "es", "e", "R", "r_a", "R_A",
    "R_V", "R_a", "R_g", "R_h", "R_lat_a", "R_lat_g",
    "R_C", "lon_0", "lat_0", "x_0", "y_0", "z_0",
    "t_0", "k", "k_0", "units", "to_meter", "vunits",
    "vto_meter", "no_defs", "nodefs", "wktext", "type", "pm",
    "axis", "over", "geoc", "lon_wrap", "inv", "omit_fwd",
    "omit_inv", "step", "towgs84", "nadgrids", "geoidgrids", "break_cs2cs_recursion"]

inductive Gen.engine.CreateError where
  | UnknownProj (f0 : String)
  | UnknownParameter (f0 : String)
  | IllegalValue (f0 : String)
  | MissingArgument (f0 : String)
  | Unsupported (f0 : String)
  | NoInverse (f0 : String)
  | Rejected (code : Int) (text : String)
  | NoShape
  | Syntax (f0 : String)
deriving Inhabited, Repr, DecidableEq

inductive Gen.engine.DatumMode where
  | Shift
  | Projection
deriving Inhabited, Repr, DecidableEq
def Gen.engine.DatumMode.toIdx : Gen.engine.DatumMode → Int
  | .Shift => 0
  | .Projection => 1

structure Gen.engine.ParamUse where
  text : String
  used : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.engine.Coord (α : Type) where
  x : α
  y : α
  z : α
  t : α
deriving Inhabited

inductive Gen.engine.IoKind where
  | Angular
  | Degrees
  | Projected
  | Cartesian
  | Any
deriving Inhabited, Repr, DecidableEq
def Gen.engine.IoKind.toIdx : Gen.engine.IoKind → Int
  | .Angular => 0
  | .Degrees => 1
  | .Projected => 2
  | .Cartesian => 3
  | .Any => 4

structure Gen.engine.PipelineStack (α : Type) where
  axes : (Array (Array α))
deriving Inhabited

inductive Gen.engine.TransformError where
  | OutsideDomain
  | OutsideGrid
  | MissingTime
  | NoInverse
  | InvalidCoord
  | NonFinite
  | NetworkUnavailable
deriving Inhabited, Repr, DecidableEq
def Gen.engine.TransformError.toIdx : Gen.engine.TransformError → Int
  | .OutsideDomain => 0
  | .OutsideGrid => 1
  | .MissingTime => 2
  | .NoInverse => 3
  | .InvalidCoord => 4
  | .NonFinite => 5
  | .NetworkUnavailable => 6

inductive Gen.engine.Prepare where
  | Run
  | Skip
deriving Inhabited, Repr, DecidableEq
def Gen.engine.Prepare.toIdx : Gen.engine.Prepare → Int
  | .Run => 0
  | .Skip => 1

structure Gen.engine.Frame (α : Type) where
  earth : (Gen.ellipsoid.Ellipsoid α)
  factor_es : α
  factor_one_es : α
  lam0 : α
  phi0 : α
  x0 : α
  y0 : α
  z0 : α
  k0 : α
  to_meter : α
  fr_meter : α
  vto_meter : α
  vfr_meter : α
  over : Bool
  geoc : Bool
  from_greenwich : α
  lon_wrap : (Option α)
  prepare : Gen.engine.Prepare
deriving Inhabited

structure Gen.engine.UnitForward (α : Type) where
  lam0 : α
  unit_forward : (α → α → (Except Gen.engine.TransformError (α × α)))
  unit_inverse : (α → α → (Except Gen.engine.TransformError (α × α)))
deriving Inhabited

structure Gen.engine.UnitProjection (α : Type) where
  frame : (Gen.engine.Frame α)
  forward : (Gen.engine.UnitForward α)
deriving Inhabited

@[nospecialize] def Gen.engine.CreateError.rejected {α : Type} [Num α] (code : Int) (text : String) : Gen.engine.CreateError :=
  Gen.engine.CreateError.Rejected code text

@[nospecialize] def Gen.engine.CreateError.illegal {α : Type} [Num α] (text : String) : Gen.engine.CreateError :=
  (Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int) text

structure Gen.engine.Item where
  key : String
  value : (Option String)
  text : String
  visible : Bool
  used : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.engine.Params where
  items : (Array Gen.engine.Item)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.engine.Item.mark_used {α : Type} [Num α] (self : Gen.engine.Item) : Gen.engine.Item := Id.run do
  let mut item := self
  item := ({ item with used := true } : Gen.engine.Item)
  return item

@[nospecialize] def Gen.engine.Params.lookup {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Option Gen.engine.Item) :=
  self.items.find? (fun (item : Gen.engine.Item) => item.visible && (decide (item.key = key)))

@[nospecialize] def Gen.engine.Params.read {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Option Gen.engine.Item) := do
  let t'1 ← Gen.engine.Params.lookup (α := α) self key
  let item := t'1
  some item

@[nospecialize] def Gen.engine.Params.flag {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Bool :=
  (Gen.engine.Params.read (α := α) self key).isSome

@[nospecialize] def Gen.engine.Params.switch {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError Bool) := do
  let some item := Gen.engine.Params.read (α := α) self key
    | return false
  match Rs.getO (Rs.bytes (item.value.getD "")) 0 with
  | none | some 84 | some 116 =>
    return true
  | some 70 | some 102 =>
    return false
  | some _ =>
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int) "")

@[nospecialize] def Gen.engine.Params.is_on {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Bool :=
  (Gen.engine.Params.switch (α := α) self key).toOption.getD false

@[nospecialize] def Gen.engine.Params.text {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Option String) :=
  Option.map (fun (item : Gen.engine.Item) => item.value.getD "") (Gen.engine.Params.read (α := α) self key)

@[nospecialize] def Gen.engine.leak_key {α : Type} [Num α] (key : String) : String :=
  match key with | "lat_0" => "lat_0" | "lat_1" => "lat_1" | "lat_2" => "lat_2" | "lon_0" => "lon_0" | "k" | "k_0" => "k_0" | "x_0" => "x_0" | "y_0" => "y_0" | "a" | "R" => "a" | "b" => "b" | "rf" => "rf" | "f" => "f" | "es" => "es" | "e" => "e" | "ellps" => "ellps" | "zone" => "zone" | "pm" => "pm" | "units" => "units" | "to_meter" => "to_meter" | _ => "parameter"

@[nospecialize] def Gen.engine.proj_number {α : Type} [Num α] (text : String) : (Option α) := Id.run do
  let text'1 := Rs.trim text
  if text'1.isEmpty = true then
    return none
  let mut filtered : String := ""
  for ch in Rs.chars text'1 do
    if ch ≠ '_' then
      filtered := filtered.push ch
  let mut end' := (0 : Int)
  let bytes := Rs.bytes filtered
  if ((Rs.getO bytes 0) = (some (43 : Int))) ∨ ((Rs.getO bytes 0) = (some (45 : Int))) then
    end' := (1 : Int)
  let mut saw_digit := false
  let mut saw_dot := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (end' < (Int.ofNat bytes.size)) then break
    let t'2 := Rs.idx bytes end'
    let part__3 := t'2
    if ((48 : Int) ≤ part__3 ∧ part__3 ≤ (57 : Int)) then
      saw_digit := true
      end' := end' + (1 : Int)
    else
      match t'2 with
      | 46 =>
        let t'6 := end'
        if (¬ (saw_dot = true)) then
          saw_dot := true
          end' := end' + (1 : Int)
        else
          match t'2 with
          | 101 | 69 =>
            let t'9 := end'
            if (saw_digit = true) then
              end' := end' + (1 : Int)
              if (end' < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes end') = (43 : Int)) ∨ ((Rs.idx bytes end') = (45 : Int))) then
                end' := end' + (1 : Int)
              let exp := end'
              for _ in [0:Rs.loopFuel] do
                if ¬ ((end' < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes end')) = true)) then break
                end' := end' + (1 : Int)
              if end' = exp then
                end' := end' - (1 : Int)
                if ((Rs.getO bytes end') = (some (43 : Int))) ∨ ((Rs.getO bytes end') = (some (45 : Int))) then
                  end' := end' - (1 : Int)
              break
            else
              match t'2 with
              | _ =>
                let t'12 := end'
                break
          | _ =>
            match t'2 with
            | _ =>
              let t'15 := end'
              break
      | _ =>
        match t'2 with
        | 101 | 69 =>
          let t'18 := end'
          if (saw_digit = true) then
            end' := end' + (1 : Int)
            if (end' < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes end') = (43 : Int)) ∨ ((Rs.idx bytes end') = (45 : Int))) then
              end' := end' + (1 : Int)
            let exp := end'
            for _ in [0:Rs.loopFuel] do
              if ¬ ((end' < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes end')) = true)) then break
              end' := end' + (1 : Int)
            if end' = exp then
              end' := end' - (1 : Int)
              if ((Rs.getO bytes end') = (some (43 : Int))) ∨ ((Rs.getO bytes end') = (some (45 : Int))) then
                end' := end' - (1 : Int)
            break
          else
            match t'2 with
            | _ =>
              let t'21 := end'
              break
        | _ =>
          match t'2 with
          | _ =>
            let t'24 := end'
            break
  let digits := Rs.trimStartMatches filtered (Rs.pAny #['+', '-'])
  let hexadecimal := (Rs.startsWith digits (Rs.pStr "0x")) || (Rs.startsWith digits (Rs.pStr "0X"))
  if (¬ (saw_digit = true)) ∨ (hexadecimal = true) then
    return none
  return (Rs.parseF (Rs.sliceStr filtered 0 end') : Except Unit α).toOption

@[nospecialize] def Gen.engine.Params.number {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option α)) := do
  let some text := Gen.engine.Params.text (α := α) self key
    | return none
  if text.isEmpty = true then
    return some (0.0 : α)
  Rs.okOr (Option.map some (((Gen.engine.proj_number (α := α)) text).filter (fun (value : α) => (Num.isFinite value) && (!(Rs.contains text (Rs.pChar '_')))))) (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))

@[nospecialize] def Gen.engine.Params.radians {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option α)) := do
  let some text := Gen.engine.Params.text (α := α) self key
    | return none
  let text'1 := Rs.trim text
  if text'1.isEmpty = true then
    return some (0.0 : α)
  let (value, end') := (Gen.dms.dmstor_with_end (α := α)) (Rs.bytes text'1)
  let rest : (Array Int) := (if end' ≤ (Int.ofNat (Rs.bytes text'1).size) ∧ (Int.ofNat (Rs.bytes text'1).size) ≤ Int.ofNat (Rs.bytes text'1).size then some (Rs.slice (Rs.bytes text'1) end' (Int.ofNat (Rs.bytes text'1).size)) else none).getD default
  if ((match rest with | #[] | #[(109 : Int)] | #[(77 : Int)] | #[(109 : Int), (110 : Int)] | #[(114 : Int)] => true | _ => false) = true) ∧ ((Num.isFinite value) = true) then
    return some value
  else
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))

@[nospecialize] def Gen.engine.WITHOUT_ELLIPSOID {α : Type} [Num α] : (Array String) :=
  #["affine", "axisswap", "geocent", "geogoffset", "gridshift", "helmert",
    "hgridshift", "molobadekas", "noop", "pipeline", "pop", "push",
    "set", "unitconvert", "vgridshift", "xyzgridshift"]

@[nospecialize] def Gen.engine.ell_err {α : Type} [Num α] (error : Gen.error.EllipsoidError) : Gen.engine.CreateError :=
  match error with | Gen.error.EllipsoidError.NonFiniteParameter | Gen.error.EllipsoidError.NonPositiveSemiMajorAxis | Gen.error.EllipsoidError.InvalidFlattening => Gen.engine.CreateError.NoShape

@[nospecialize] def Gen.engine.DEFAULTS_INHIBITED {α : Type} [Num α] : (Array String) :=
  #["no_defs", "datum", "ellps", "a", "b", "rf",
    "f", "e", "es"]

@[nospecialize] def Gen.engine.named_ellipsoid {α : Type} [Num α] (name : String) : (Except Gen.engine.CreateError (Gen.ellipsoid.Ellipsoid α)) := do
  let some (_, _, first, second, rf) := (Gen.ellipsoid.PJ_ELLPS (α := α) : (Array (String × String × α × α × Bool))).find? (fun ((id', _, _, _, _) : (String × String × α × α × Bool)) => decide (id' = name))
    | throw Gen.engine.CreateError.NoShape
  let built := if rf = true then (let f := (1.0 : α) / second; (Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) first (f * ((2.0 : α) - f))) else (if Num.eq first second then ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) first (0.0 : α)) else (let f := (first - second) / first; (Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) first (f * ((2.0 : α) - f))))
  Except.mapError (Gen.engine.ell_err (α := α)) built

@[nospecialize] def Gen.engine.shape_in_range {α : Type} [Num α] (value : α) : Bool :=
  (decide (value ≥ (0.0 : α))) && (decide (value < (1.0 : α)))

@[nospecialize] def Gen.engine.shape_es {α : Type} [Num α] (params : Gen.engine.Params) (previous_es : α) (previous_a : α) : (Except Gen.engine.CreateError α) := do
  let t'1 ← Gen.engine.Params.number (α := α) params "rf"
  match t'1 with
  | some rf =>
    if rf ≤ (1.0 : α) then
      throw Gen.engine.CreateError.NoShape
    let f := (1.0 : α) / rf
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  let t'2 ← Gen.engine.Params.number (α := α) params "f"
  match t'2 with
  | some f =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) f) = true) then
      throw Gen.engine.CreateError.NoShape
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  let t'3 ← Gen.engine.Params.number (α := α) params "es"
  match t'3 with
  | some es =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) es) = true) then
      throw Gen.engine.CreateError.NoShape
    return es
  | _ =>
    pure ()
  let t'4 ← Gen.engine.Params.number (α := α) params "e"
  match t'4 with
  | some e =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) e) = true) then
      throw Gen.engine.CreateError.NoShape
    return e * e
  | _ =>
    pure ()
  let previous := previous_a
  let t'5 ← Gen.engine.Params.number (α := α) params "b"
  match t'5 with
  | some b =>
    let t'6 ← Gen.engine.Params.number (α := α) params "a"
    let a := t'6.getD previous
    if (b ≤ (0.0 : α)) ∨ (a ≤ (0.0 : α)) then
      throw Gen.engine.CreateError.NoShape
    if Num.eq b a then
      return (0.0 : α)
    let f := (a - b) / a
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  return previous_es

@[nospecialize] def Gen.engine.given_ellipsoid {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Gen.ellipsoid.Ellipsoid α)) := do
  if (Gen.engine.Params.flag (α := α) params "R") = true then
    let t'1 ← Gen.engine.Params.number (α := α) params "R"
    let radius := t'1.getD (0.0 : α)
    return (← Except.mapError (Gen.engine.ell_err (α := α)) ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) radius (0.0 : α)))
  let mut t'2 : (Gen.ellipsoid.Ellipsoid α) := default
  match Gen.engine.Params.text (α := α) params "ellps" with
  | some name =>
    let t'3 ← (Gen.engine.named_ellipsoid (α := α)) name
    t'2 := t'3
  | _ =>
    if ¬ (((Gen.engine.DEFAULTS_INHIBITED (α := α) : (Array String)).any (fun (key : String) => Gen.engine.Params.flag (α := α) params key)) = true) then
      t'2 := Gen.ellipsoid.Ellipsoid.grs80 (α := α)
    else
      if (Gen.engine.Params.flag (α := α) params "a") = true then
        let t'4 ← Except.mapError (Gen.engine.ell_err (α := α)) ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) (1.0 : α) (0.0 : α))
        t'2 := t'4
      else
        throw Gen.engine.CreateError.NoShape
  let named := t'2
  let t'5 ← Gen.engine.Params.number (α := α) params "a"
  let a := t'5.getD (Gen.ellipsoid.Ellipsoid.a' (α := α) named)
  if ((Num.isNan a) = true) ∨ (a ≤ (0.0 : α)) then
    throw Gen.engine.CreateError.NoShape
  let t'6 ← (Gen.engine.shape_es (α := α)) params (Gen.ellipsoid.Ellipsoid.es' (α := α) named) a
  let es := t'6
  Except.mapError (Gen.engine.ell_err (α := α)) ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) a es)

@[nospecialize] def Gen.engine.has_size {α : Type} [Num α] (params : Gen.engine.Params) : Bool := Id.run do
  let given' := fun (key : String) => match Gen.engine.Params.number (α := α) params key with | .ok (some size) => (if (¬ Num.eq size (0.0 : α)) then true else (match Gen.engine.Params.number (α := α) params key with | _ => false)) | _ => (match Gen.engine.Params.number (α := α) params key with | _ => false)
  if (Gen.engine.Params.flag (α := α) params "R") = true then
    return given' "R"
  let named := (Option.map (fun (name : String) => ((Gen.engine.named_ellipsoid (α := α)) name).toOption.isSome) (Gen.engine.Params.text (α := α) params "ellps")).getD false
  return named || (given' "a")

@[nospecialize] def Gen.engine.earth_from_params {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Gen.ellipsoid.Ellipsoid α)) := do
  let earth := (Gen.engine.given_ellipsoid (α := α)) params
  let name := (Gen.engine.Params.text (α := α) params "proj").getD ""
  if ((earth.toOption.isNone = true) ∧ (((Gen.engine.WITHOUT_ELLIPSOID (α := α) : (Array String)).contains name) = true)) ∧ (¬ (((Gen.engine.has_size (α := α)) params) = true)) then
    let f := (1.0 : α) / (298.257223563 : α)
    return (← Except.mapError (Gen.engine.ell_err (α := α)) ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) (6378137.0 : α) (f * ((2.0 : α) - f))))
  earth

@[nospecialize] def Gen.engine.meter_ratio {α : Type} [Num α] (text : String) (key : String) : (Except Gen.engine.CreateError α) := do
  let (num, den) := (Rs.splitOnce text (Rs.pChar '/')).getD (text, "")
  let value := ((Gen.engine.proj_number (α := α)) num).getD (0.0 : α)
  if (Rs.contains text (Rs.pChar '/')) = true then
    let denom := ((Gen.engine.proj_number (α := α)) den).getD (0.0 : α)
    if Num.eq denom (0.0 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) ("Invalid value for " ++ key ++ " donominator"))
    return value / denom
  return value

@[nospecialize] def Gen.engine.linear_unit {α : Type} [Num α] (params : Gen.engine.Params) (units_key : String) (meter_key : String) : (Except Gen.engine.CreateError α) := do
  let UNITS : (Array (String × α)) := #[("km", (1000.0 : α)), ("m", (1.0 : α)), ("dm", (0.1 : α)), ("cm", (0.01 : α)), ("mm", (0.001 : α)), ("kmi", (1852.0 : α)),
    ("in", (0.0254 : α)), ("ft", (0.3048 : α)), ("yd", (0.9144 : α)), ("mi", (1609.344 : α)), ("fath", (1.8288 : α)), ("ch", (20.1168 : α)),
    ("link", (0.201168 : α)), ("us-in", (100.0 : α) / (3937.0 : α)), ("us-ft", (1200.0 : α) / (3937.0 : α)), ("us-yd", (3600.0 : α) / (3937.0 : α)), ("us-ch", (79200.0 : α) / (3937.0 : α)), ("us-mi", (6336000.0 : α) / (3937.0 : α)),
    ("ind-yd", (0.91439523 : α)), ("ind-ft", (0.30479841 : α)), ("ind-ch", (20.11669506 : α))]
  let mut t'1 : α := default
  match Gen.engine.Params.text (α := α) params units_key with
  | some name =>
    let t'2 ← Rs.okOr (Option.map (fun ((_, factor) : (String × α)) => factor) (UNITS.find? (fun ((id', _) : (String × α)) => decide (id' = name)))) ((Gen.engine.CreateError.illegal (α := α)) ("Invalid value for " ++ units_key))
    t'1 := t'2
  | _ =>
    match Gen.engine.Params.text (α := α) params meter_key with
    | some raw =>
      let t'3 ← (Gen.engine.meter_ratio (α := α)) raw meter_key
      t'1 := t'3
    | _ =>
      t'1 := (1.0 : α)
  let text := t'1
  if ¬ (text > (0.0 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) ("Invalid value for " ++ meter_key))
  return text

@[nospecialize] def Gen.engine.hemisphere {α : Type} [Num α] (text : String) : (Option α) :=
  match Rs.trim text with | "" => none | "N" | "n" | "E" | "e" => some (1.0 : α) | "S" | "s" | "W" | "w" => some (-1.0 : α) | _ => none

@[nospecialize] def Gen.engine.hemisphere_only {α : Type} [Num α] (signed : α) (rest : String) : (Option α) :=
  Option.map (fun (hemi : α) => (Num.abs signed) * hemi) ((Gen.engine.hemisphere (α := α)) rest)

@[nospecialize] def Gen.engine.take_number {α : Type} [Num α] (text : String) : (Option (α × String)) := do
  let trimmed := Rs.trimStart text
  let offset := (Rs.slen text) - (Rs.slen trimmed)
  let mut end' := (0 : Int)
  let bytes := Rs.bytes trimmed
  if ((Rs.getO bytes 0) = (some (43 : Int))) ∨ ((Rs.getO bytes 0) = (some (45 : Int))) then
    end' := (1 : Int)
  let mut saw := false
  let mut dot := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (end' < (Int.ofNat bytes.size)) then break
    let t'1 := Rs.idx bytes end'
    let part__2 := t'1
    if ((48 : Int) ≤ part__2 ∧ part__2 ≤ (57 : Int)) then
      saw := true
      end' := end' + (1 : Int)
    else
      match t'1 with
      | 95 =>
        let t'5 := end'
        end' := end' + (1 : Int)
      | 46 =>
        let t'8 := end'
        if (¬ (dot = true)) then
          dot := true
          end' := end' + (1 : Int)
        else
          match t'1 with
          | 101 | 69 =>
            let t'11 := end'
            if (saw = true) then
              let mark := end'
              end' := end' + (1 : Int)
              if (end' < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes end') = (43 : Int)) ∨ ((Rs.idx bytes end') = (45 : Int))) then
                end' := end' + (1 : Int)
              let exp := end'
              for _ in [0:Rs.loopFuel] do
                if ¬ ((end' < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes end')) = true)) then break
                end' := end' + (1 : Int)
              if end' = exp then
                end' := mark
              break
            else
              match t'1 with
              | _ =>
                let t'14 := end'
                break
          | _ =>
            match t'1 with
            | _ =>
              let t'17 := end'
              break
      | _ =>
        match t'1 with
        | 101 | 69 =>
          let t'20 := end'
          if (saw = true) then
            let mark := end'
            end' := end' + (1 : Int)
            if (end' < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes end') = (43 : Int)) ∨ ((Rs.idx bytes end') = (45 : Int))) then
              end' := end' + (1 : Int)
            let exp := end'
            for _ in [0:Rs.loopFuel] do
              if ¬ ((end' < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes end')) = true)) then break
              end' := end' + (1 : Int)
            if end' = exp then
              end' := mark
            break
          else
            match t'1 with
            | _ =>
              let t'23 := end'
              break
        | _ =>
          match t'1 with
          | _ =>
            let t'26 := end'
            break
  if ¬ (saw = true) then
    return (← none)
  let t'27 ← (Gen.engine.proj_number (α := α)) (Rs.sliceStr trimmed 0 end')
  let value := t'27
  some (value, Rs.sliceStr text (offset + end') (Rs.slen text))

@[nospecialize] def Gen.engine.assemble_dms {α : Type} [Num α] (text : String) : (Option α) := do
  let t'1 ← (Gen.engine.take_number (α := α)) (Rs.trim text)
  let (signed, rest) := t'1
  let sign := if (Num.isSignNegative signed) = true then (-1.0 : α) else (1.0 : α)
  let mut degrees := Num.abs signed
  let rest'2 := Rs.trimStart rest
  if rest'2.isEmpty = true then
    return (← some signed)
  let bytes := Rs.bytes rest'2
  if ((Rs.idx bytes (0 : Int)) ≠ (100 : Int)) ∧ ((Rs.idx bytes (0 : Int)) ≠ (68 : Int)) then
    return (← (Gen.engine.hemisphere_only (α := α)) signed rest'2)
  let mut cursor := Rs.trimStart (Rs.sliceStr rest'2 (1 : Int) (Rs.slen rest'2))
  match (Gen.engine.take_number (α := α)) cursor with
  | some (minutes, next) =>
    degrees := degrees + ((Num.abs minutes) / (60.0 : α))
    cursor := Rs.trimStart next
    if (((Rs.startsWith cursor (Rs.pChar '\'')) = true) ∨ ((Rs.startsWith cursor (Rs.pChar 'm')) = true)) ∨ ((Rs.startsWith cursor (Rs.pChar 'M')) = true) then
      cursor := Rs.trimStart (Rs.sliceStr cursor (1 : Int) (Rs.slen cursor))
    match (Gen.engine.take_number (α := α)) cursor with
    | some (seconds, next'3) =>
      degrees := degrees + ((Num.abs seconds) / (3600.0 : α))
      cursor := Rs.trimStart next'3
      if ((Rs.startsWith cursor (Rs.pChar '"')) = true) ∨ ((((Rs.startsWith cursor (Rs.pChar 's')) = true) ∨ ((Rs.startsWith cursor (Rs.pChar 'S')) = true)) ∧ (((Gen.engine.hemisphere (α := α)) cursor).isNone = true)) then
        cursor := Rs.trimStart (Rs.sliceStr cursor (1 : Int) (Rs.slen cursor))
    | _ =>
      pure ()
  | _ =>
    pure ()
  match (Gen.engine.hemisphere (α := α)) cursor with
  | some hemi =>
    return (← some ((Num.abs degrees) * hemi))
  | _ =>
    pure ()
  if ¬ (cursor.isEmpty = true) then
    return (← none)
  some (degrees * sign)

@[nospecialize] def Gen.engine.parse_dms_degrees {α : Type} [Num α] (text : String) : (Option α) :=
  (Gen.engine.assemble_dms (α := α)) (Rs.trim text)

@[nospecialize] def Gen.engine.prime_meridian {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError α) := do
  let some name := Gen.engine.Params.text (α := α) params "pm"
    | return (0.0 : α)
  let MERIDIANS : (Array (String × String)) := #[("greenwich", "0dE"), ("lisbon", "9d07'54.862\"W"), ("paris", "2d20'14.025\"E"), ("bogota", "74d04'51.3\"W"), ("madrid", "3d41'16.58\"W"), ("rome", "12d27'8.4\"E"),
    ("bern", "7d26'22.5\"E"), ("jakarta", "106d48'27.79\"E"), ("ferro", "17d40'W"), ("brussels", "4d22'4.71\"E"), ("stockholm", "18d3'29.8\"E"), ("athens", "23d42'58.815\"E"),
    ("oslo", "10d43'22.5\"E"), ("copenhagen", "12d34'40.35\"E")]
  Rs.okOr (let t'1 := MERIDIANS.find? (fun ((id', _) : (String × String)) => decide (id' = name)); match t'1 with | some (_, text) => Option.map (fun (x__ : α) => Rs.toRadians x__) ((Gen.engine.parse_dms_degrees (α := α)) text) | none => (if (name.isEmpty = true) then none else (match t'1 with | none => (Gen.engine.Params.radians (α := α) params "pm").toOption.join | _ => default)) | _ => (match t'1 with | none => (Gen.engine.Params.radians (α := α) params "pm").toOption.join | _ => default)) ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for pm")

inductive Gen.engine.LatitudeMean where
  | Arithmetic
  | Geometric
deriving Inhabited, Repr, DecidableEq
def Gen.engine.LatitudeMean.toIdx : Gen.engine.LatitudeMean → Int
  | .Arithmetic => 0
  | .Geometric => 1

@[nospecialize] def Gen.engine.latitude_radius {α : Type} [Num α] (params : Gen.engine.Params) (a : α) (es : α) (key : String) (kind : Gen.engine.LatitudeMean) : (Except Gen.engine.CreateError α) := do
  let mut t'1 : α := default
  match Gen.engine.Params.radians (α := α) params key with
  | .ok (some phi) =>
    t'1 := phi
  | .ok none =>
    t'1 := (0.0 : α)
  | .error _ =>
    throw (Gen.engine.CreateError.IllegalValue key)
  let phi := t'1
  if (Num.abs phi) > (Rs.fracPi2 : α) then
    throw (Gen.engine.CreateError.IllegalValue key)
  let sinphi := Num.sin phi
  let t := (1.0 : α) - ((es * sinphi) * sinphi)
  if Num.eq t (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue key)
  let radius := match kind with | Gen.engine.LatitudeMean.Arithmetic => (a * (((1.0 : α) - es) + t)) / (((2.0 : α) * t) * (Num.sqrt t)) | Gen.engine.LatitudeMean.Geometric => (a * (Num.sqrt ((1.0 : α) - es))) / t
  if (¬ ((Num.isFinite radius) = true)) ∨ (radius ≤ (0.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue key)
  return radius

@[nospecialize] def Gen.engine.spherify {α : Type} [Num α] (params : Gen.engine.Params) (earth : (Gen.ellipsoid.Ellipsoid α)) : (Except Gen.engine.CreateError (Gen.ellipsoid.Ellipsoid α)) := do
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
  let a := Gen.ellipsoid.Ellipsoid.a' (α := α) earth
  let b := Gen.ellipsoid.Ellipsoid.b (α := α) earth
  let mut t'1 : α := default
  if (Gen.engine.Params.flag (α := α) params "R_A") = true then
    t'1 := a * ((1.0 : α) - (es * (((1.0 : α) / (6.0 : α)) + (es * (((17.0 : α) / (360.0 : α)) + ((es * (67.0 : α)) / (3024.0 : α)))))))
  else
    if (Gen.engine.Params.flag (α := α) params "R_V") = true then
      t'1 := a * ((1.0 : α) - (es * (((1.0 : α) / (6.0 : α)) + (es * (((5.0 : α) / (72.0 : α)) + ((es * (55.0 : α)) / (1296.0 : α)))))))
    else
      if (Gen.engine.Params.flag (α := α) params "R_a") = true then
        t'1 := (a + b) / (2.0 : α)
      else
        if (Gen.engine.Params.flag (α := α) params "R_g") = true then
          t'1 := Num.sqrt (a * b)
        else
          if (Gen.engine.Params.flag (α := α) params "R_h") = true then
            t'1 := (((2.0 : α) * a) * b) / (a + b)
          else
            if ((Gen.engine.Params.flag (α := α) params "R_lat_a") = true) ∨ ((Gen.engine.Params.flag (α := α) params "R_lat_g") = true) then
              let (key, kind) := if (Gen.engine.Params.flag (α := α) params "R_lat_a") = true then ("R_lat_a", Gen.engine.LatitudeMean.Arithmetic) else ("R_lat_g", Gen.engine.LatitudeMean.Geometric)
              let t'2 ← (Gen.engine.latitude_radius (α := α)) params a es key kind
              t'1 := t'2
            else
              if (Gen.engine.Params.flag (α := α) params "R_C") = true then
                let t'3 ← Gen.engine.Params.radians (α := α) params "lat_0"
                let sine := Num.sin (t'3.getD (0.0 : α))
                t'1 := (a * (Num.sqrt ((1.0 : α) - es))) / ((1.0 : α) - ((es * sine) * sine))
              else
                return earth
  let radius := t'1
  Except.mapError (Gen.engine.ell_err (α := α)) ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) radius (0.0 : α))

@[nospecialize] def Gen.engine.Item.new {α : Type} [Num α] (key : String) (value : (Option String)) (text : String) (visible : Bool) : Gen.engine.Item :=
  ({ key := key, value := value, text := text, visible := visible, used := false } : Gen.engine.Item)

@[nospecialize] def Gen.engine.Params.append {α : Type} [Num α] (self : Gen.engine.Params) (text : String) (visible : Bool) : (Int × Gen.engine.Params) := Id.run do
  let mut self := self
  let (key, value) := match Rs.splitOnce text (Rs.pChar '=') with | some (key, value) => (key, some value) | none => (text, none)
  self := ({ self with items := self.items.push ((Gen.engine.Item.new (α := α)) key value text visible) } : Gen.engine.Params)
  return ((Int.ofNat self.items.size) - (1 : Int), self)

@[nospecialize] def Gen.engine.Params.hide {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Gen.engine.Params := Id.run do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.items.size) do
    let t'5 := t'2
    if (Rs.idx self.items t'5).key = key then
      self := ({ self with items := Rs.setIdx self.items t'5 ({ (Rs.idx self.items t'5) with visible := false } : Gen.engine.Item) } : Gen.engine.Params)
  return self

@[nospecialize] def Gen.engine.Item.is_used {α : Type} [Num α] (self : Gen.engine.Item) : Bool :=
  self.used

@[nospecialize] def Gen.engine.Params.listing {α : Type} [Num α] (self : Gen.engine.Params) : (Array Gen.engine.ParamUse) :=
  self.items.map (fun (item : Gen.engine.Item) => ({ text := item.text, used := Gen.engine.Item.is_used (α := α) item } : Gen.engine.ParamUse))

@[nospecialize] def Gen.engine.Params.parse {α : Type} [Num α] (input : String) : (Except Gen.engine.CreateError Gen.engine.Params) := do
  let input'1 := (Gen.proj_words.shrink (α := α)) input
  let mut items : (Array Gen.engine.Item) := #[]
  let line := (Rs.getO (Rs.split input'1 (Rs.pChar '#')) 0).getD ""
  for raw in (Gen.proj_words.split (α := α)) line do
    let word := (Gen.proj_words.unquote (α := α)) raw
    let token := Rs.trimStartMatches word (Rs.pChar '+')
    if token.isEmpty = true then
      continue
    let text := Rs.trimStartMatches raw (Rs.pChar '+')
    match Rs.splitOnce token (Rs.pChar '=') with
    | some (key, value) =>
      if key.isEmpty = true then
        throw (Gen.engine.CreateError.IllegalValue "parameter")
      items := items.push ((Gen.engine.Item.new (α := α)) key (some value) text true)
    | _ =>
      items := items.push ((Gen.engine.Item.new (α := α)) token none text true)
  return ({ items := items } : Gen.engine.Params)

@[nospecialize] def Gen.engine.PipelineStack.new {α : Type} [Num α] : (Gen.engine.PipelineStack α) :=
  ({ axes := #[#[], #[], #[], #[]] } : (Gen.engine.PipelineStack α))

@[nospecialize] def Gen.engine.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

inductive Gen.engine.UnknownKeys where
  | Refuse
  | Keep
deriving Inhabited, Repr, DecidableEq
def Gen.engine.UnknownKeys.toIdx : Gen.engine.UnknownKeys → Int
  | .Refuse => 0
  | .Keep => 1

@[nospecialize] def Gen.engine.Params.contains {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Bool :=
  (Gen.engine.Params.lookup (α := α) self key).isSome

@[nospecialize] def Gen.engine.append_default_ellipsoid {α : Type} [Num α] (params : Gen.engine.Params) : Gen.engine.Params := Id.run do
  let mut params := params
  if ((Gen.engine.DEFAULTS_INHIBITED (α := α) : (Array String)).any (fun (key : String) => Gen.engine.Params.flag (α := α) params key)) = true then
    return params
  let (t'1, t'2) := Gen.engine.Params.append (α := α) params "ellps=GRS80" false
  params := t'2
  let index := t'1
  if ¬ ((Gen.engine.Params.contains (α := α) params "R") = true) then
    pure ()
  return params

@[nospecialize] def Gen.engine.Coord.xy {α : Type} [Num α] (x : α) (y : α) : (Gen.engine.Coord α) :=
  ({ x := x, y := y, z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.Params.first_visible {α : Type} [Num α] (self : Gen.engine.Params) : (Array Gen.engine.Item) :=
  (self.items.mapIdx fun k x => ((k : Int), x)).filterMap (fun ((index, item) : (Int × Gen.engine.Item)) => (let shadowed := (Rs.slice self.items (0 : Int) index).any (fun (earlier : Gen.engine.Item) => earlier.visible && (decide (earlier.key = item.key))); if (item.visible && (!shadowed)) then some item else none))

@[nospecialize] def Gen.engine.Params.pairs {α : Type} [Num α] (self : Gen.engine.Params) : (Array (String × (Option String))) :=
  (Gen.engine.Params.first_visible (α := α) self).map (fun (item : Gen.engine.Item) => (item.key, item.value))

structure Gen.engine.CartStep (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

@[nospecialize] def Gen.engine.CartStep.computes_height {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : Bool :=
  true

@[nospecialize] def Gen.engine.CartStep.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.geodetic_to_cartesian {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) (lam : α) (phi : α) (height : α) : (α × α × α) :=
  (let sinphi := Num.sin phi; let cosphi := Num.cos phi; let n := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α) then (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) else ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * sinphi) * sinphi)))); let x := ((n + height) * cosphi) * (Num.cos lam); let y := ((n + height) * cosphi) * (Num.sin lam); let z := ((n * ((1.0 : α) - (Gen.ellipsoid.Ellipsoid.es' (α := α) earth))) + height) * sinphi; (x, y, z))

@[nospecialize] def Gen.engine.geocentric_to_geographic {α : Type} [Num α] (phi : α) (one_es : α) : α :=
  (let limit := (Rs.fracPi2 : α) - (1.0e-9 : α); if ((phi > limit) ∨ (phi < (-limit))) ∨ (Num.eq one_es (1.0 : α)) then phi else (Num.atan ((Num.tan phi) / one_es)))

@[nospecialize] def Gen.engine.latitude_gate {α : Type} [Num α] (lat : α) : (Except Gen.engine.TransformError α) := do
  if (Num.abs lat) ≤ (Rs.fracPi2 : α) then
    return lat
  if lat > (0.0 : α) then
    if (lat - (Rs.fracPi2 : α)) > (Gen.engine.EPS_LAT (α := α) : α) then
      throw Gen.engine.TransformError.InvalidCoord
    return (Rs.fracPi2 : α)
  else
    if (lat + (Rs.fracPi2 : α)) < (-(Gen.engine.EPS_LAT (α := α) : α)) then
      throw Gen.engine.TransformError.InvalidCoord
    else
      return -(Rs.fracPi2 : α)

@[nospecialize] def Gen.engine.prepare_forward {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lon := lon
  let mut lat := lat
  if (¬ ((Num.isFinite lon) = true)) ∨ (¬ ((Num.isFinite lat) = true)) then
    throw Gen.engine.TransformError.NonFinite
  if frame.prepare = Gen.engine.Prepare.Skip then
    return (lon, lat)
  let t'1 ← (Gen.engine.latitude_gate (α := α)) lat
  lat := t'1
  if (Num.abs lon) > (Num.pi : α) then
    if (Num.abs lon) > (10.0 : α) then
      throw Gen.engine.TransformError.InvalidCoord
    if ¬ (frame.over = true) then
      lon := (Gen.angle.adjlon (α := α)) lon
  if frame.geoc = true then
    lat := (Gen.engine.geocentric_to_geographic (α := α)) lat frame.factor_one_es
  lon := (lon - frame.from_greenwich) - frame.lam0
  if ¬ (frame.over = true) then
    lon := (Gen.angle.adjlon (α := α)) lon
  return (lon, lat)

@[nospecialize] def Gen.engine.CartStep.forward {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let (x, y, z) := (Gen.engine.geodetic_to_cartesian (α := α)) self.frame.earth lam phi coord.z
  return ({ x := self.frame.fr_meter * x, y := self.frame.fr_meter * y, z := self.frame.fr_meter * z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.CartStep.input_kind {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.geocentric_radius {α : Type} [Num α] (a : α) (b_div_a : α) (cosphi : α) (sinphi : α) : α :=
  (let cos2 := cosphi * cosphi; let sin2 := sinphi * sinphi; let b2 := b_div_a * b_div_a; let b2sin2 := b2 * sin2; a * (Num.sqrt ((cos2 + (b2 * b2sin2)) / (cos2 + b2sin2))))

@[nospecialize] def Gen.engine.cartesian_to_geodetic {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let x_div := x * (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth); let y_div := y * (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth); let z_div := z * (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth); let p_div := Num.sqrt ((x_div * x_div) + (y_div * y_div)); let b_div := (1.0 : α) - (Gen.ellipsoid.Ellipsoid.flattening (α := α) earth); let p_b := p_div * b_div; let norm := Num.sqrt ((z_div * z_div) + (p_b * p_b)); let (c, s) := if ¬ Num.eq norm (0.0 : α) then (let inv_norm := (1.0 : α) / norm; (p_b * inv_norm, z_div * inv_norm)) else ((1.0 : α), (0.0 : α)); let y_phi := z_div + (((((Gen.ellipsoid.Ellipsoid.e2s (α := α) earth) * b_div) * s) * s) * s); let x_phi := p_div - ((((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * c) * c) * c); let norm_phi := Num.sqrt ((y_phi * y_phi) + (x_phi * x_phi)); let (cosphi, sinphi, phi) := if x_phi ≤ (0.0 : α) then (let sign := if z ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α); ((0.0 : α), sign, sign * (Rs.fracPi2 : α))) else (if ¬ Num.eq norm_phi (0.0 : α) then (let inv_norm_phi := (1.0 : α) / norm_phi; let cosphi := x_phi * inv_norm_phi; let sinphi := y_phi * inv_norm_phi; (cosphi, sinphi, Num.atan (y_phi / x_phi))) else ((1.0 : α), (0.0 : α), (0.0 : α))); let lam := Num.atan2 y_div x_div; let height := if cosphi < (1.0e-6 : α) then (let r := (Gen.engine.geocentric_radius (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) b_div cosphi sinphi; (Num.abs z) - r) else (let n := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α) then (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) else ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * sinphi) * sinphi)))); (((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) * p_div) / cosphi) - n); (lam, phi, height))

@[nospecialize] def Gen.engine.geographic_to_geocentric {α : Type} [Num α] (phi : α) (one_es : α) : α :=
  (let limit := (Rs.fracPi2 : α) - (1.0e-9 : α); if ((phi > limit) ∨ (phi < (-limit))) ∨ (Num.eq one_es (1.0 : α)) then phi else (Num.atan (one_es * (Num.tan phi))))

@[nospecialize] def Gen.engine.CartStep.inverse {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let (lam, phi, z) := (Gen.engine.cartesian_to_geodetic (α := α)) self.frame.earth (self.frame.to_meter * coord.x) (self.frame.to_meter * coord.y) (self.frame.to_meter * coord.z)
  let mut lam := lam
  let mut phi := phi
  lam := (lam + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi self.frame.factor_one_es
  return ({ x := lam, y := phi, z := z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.CartStep.output_kind {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.engine.CartStep.lam0 {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : α :=
  self.frame.lam0

@[nospecialize] def Gen.engine.CartStep.unit_forward {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x, y, _) := (Gen.engine.geodetic_to_cartesian (α := α)) self.frame.earth lam phi (0.0 : α); .ok (x, y))

@[nospecialize] def Gen.engine.CartStep.unit_inverse {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) self.frame.earth x y (0.0 : α); .ok (lam, phi))

@[nospecialize] def Gen.engine.CartStep.toUnitForward {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : (Gen.engine.UnitForward α) :=
  let base : (Gen.engine.UnitForward α) := { (default : (Gen.engine.UnitForward α)) with lam0 := Gen.engine.CartStep.lam0 (α := α) self, unit_forward := Gen.engine.CartStep.unit_forward (α := α) self, unit_inverse := Gen.engine.CartStep.unit_inverse (α := α) self }
  base

@[nospecialize] def Gen.engine.CartStep.unit_projection {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : (Option (Gen.engine.UnitProjection α)) :=
  some ({ frame := self.frame, forward := Gen.engine.CartStep.toUnitForward (α := α) self } : (Gen.engine.UnitProjection α))

structure Gen.engine.Kernel (α : Type) where
  forward : (α → α → (Except Gen.engine.TransformError (α × α)))
  inverse : (α → α → (Except Gen.engine.TransformError (α × α)))
deriving Inhabited

structure Gen.engine.ProjectedBatch (α : Type) where
  forward : ((Array α) → (Array α) → (Array α) → (Array α) → ((Array α) × (Array α)))
  inverse : ((Array α) → (Array α) → (Array α) → (Array α) → ((Array α) × (Array α)))
deriving Inhabited

structure Gen.engine.Classic (α : Type) where
  frame : (Gen.engine.Frame α)
  kernel : (Gen.engine.Kernel α)
  batch : (Option (Gen.engine.ProjectedBatch α))
deriving Inhabited

@[nospecialize] def Gen.engine.Classic.new {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Gen.engine.Classic α) :=
  ({ frame := frame, kernel := kernel, batch := none } : (Gen.engine.Classic α))

@[nospecialize] def Gen.engine.Classic.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.Classic.forward {α : Type} [Num α] (self : (Gen.engine.Classic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let t'2 ← self.kernel.forward lam phi
  let (x, y) := t'2
  return ({ x := self.frame.fr_meter * (((Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth) * x) + self.frame.x0), y := self.frame.fr_meter * (((Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth) * y) + self.frame.y0), z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.Classic.input_kind {α : Type} [Num α] (self : (Gen.engine.Classic α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.Classic.inverse {α : Type} [Num α] (self : (Gen.engine.Classic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let x := ((self.frame.to_meter * coord.x) - self.frame.x0) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) self.frame.earth)
  let y := ((self.frame.to_meter * coord.y) - self.frame.y0) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) self.frame.earth)
  let t'1 ← self.kernel.inverse x y
  let (lam, phi) := t'1
  let mut lam := lam
  let mut phi := phi
  lam := (lam + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi self.frame.factor_one_es
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.Classic.output_kind {α : Type} [Num α] (self : (Gen.engine.Classic α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.engine.Classic.output_to_metre {α : Type} [Num α] (self : (Gen.engine.Classic α)) : α :=
  self.frame.to_meter

@[nospecialize] def Gen.engine.Classic.lam0 {α : Type} [Num α] (self : (Gen.engine.Classic α)) : α :=
  self.frame.lam0

@[nospecialize] def Gen.engine.Classic.unit_forward {α : Type} [Num α] (self : (Gen.engine.Classic α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  self.kernel.forward lam phi

@[nospecialize] def Gen.engine.Classic.unit_inverse {α : Type} [Num α] (self : (Gen.engine.Classic α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  self.kernel.inverse x y

@[nospecialize] def Gen.engine.Classic.toUnitForward {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (Gen.engine.UnitForward α) :=
  let base : (Gen.engine.UnitForward α) := { (default : (Gen.engine.UnitForward α)) with lam0 := Gen.engine.Classic.lam0 (α := α) self, unit_forward := Gen.engine.Classic.unit_forward (α := α) self, unit_inverse := Gen.engine.Classic.unit_inverse (α := α) self }
  base

@[nospecialize] def Gen.engine.Classic.unit_projection {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (Option (Gen.engine.UnitProjection α)) :=
  some ({ frame := self.frame, forward := Gen.engine.Classic.toUnitForward (α := α) self } : (Gen.engine.UnitProjection α))

@[nospecialize] def Gen.engine.TransformError.from_ProjectionError {α : Type} [Num α] (error : Gen.error.ProjectionError) : Gen.engine.TransformError :=
  match error with | Gen.error.ProjectionError.OutsideDomain | Gen.error.ProjectionError.InvalidLatitude | Gen.error.ProjectionError.InvalidParallel | Gen.error.ProjectionError.DegenerateCone => Gen.engine.TransformError.OutsideDomain | Gen.error.ProjectionError.NonFinite => Gen.engine.TransformError.NonFinite | Gen.error.ProjectionError.InvalidScale | Gen.error.ProjectionError.InvalidZone => Gen.engine.TransformError.InvalidCoord

structure Gen.engine.GeocentIdentity (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

@[nospecialize] def Gen.engine.GeocentIdentity.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.GeocentIdentity.forward {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  return ({ x := self.frame.fr_meter * lam, y := self.frame.fr_meter * phi, z := self.frame.fr_meter * coord.z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.GeocentIdentity.input_kind {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.GeocentIdentity.inverse {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut phi := self.frame.to_meter * coord.y
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi self.frame.factor_one_es
  let mut lam := ((self.frame.to_meter * coord.x) + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * (self.frame.to_meter * coord.z)) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.GeocentIdentity.output_kind {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.engine.GeocentIdentity.lam0 {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : α :=
  self.frame.lam0

@[nospecialize] def Gen.engine.GeocentIdentity.unit_forward {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (lam, phi)

@[nospecialize] def Gen.engine.GeocentIdentity.unit_inverse {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (x, y)

@[nospecialize] def Gen.engine.GeocentIdentity.toUnitForward {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : (Gen.engine.UnitForward α) :=
  let base : (Gen.engine.UnitForward α) := { (default : (Gen.engine.UnitForward α)) with lam0 := Gen.engine.GeocentIdentity.lam0 (α := α) self, unit_forward := Gen.engine.GeocentIdentity.unit_forward (α := α) self, unit_inverse := Gen.engine.GeocentIdentity.unit_inverse (α := α) self }
  base

@[nospecialize] def Gen.engine.GeocentIdentity.unit_projection {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : (Option (Gen.engine.UnitProjection α)) :=
  some ({ frame := self.frame, forward := Gen.engine.GeocentIdentity.toUnitForward (α := α) self } : (Gen.engine.UnitProjection α))

@[nospecialize] def Gen.engine.CreateError.missing {α : Type} [Num α] (text : String) : Gen.engine.CreateError :=
  (Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_MISSING_ARG (α := α) : Int) text

@[nospecialize] def Gen.engine.wrap_longitude {α : Type} [Num α] (center : (Option α)) (lam : α) : α := Id.run do
  let some center'1 := center
    | return lam
  if ¬ ((Num.isFinite lam) = true) then
    return lam
  return center'1 + ((Gen.angle.adjlon (α := α)) (lam - center'1))

@[nospecialize] def Gen.engine.finish_angular {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lam : α) (phi : α) : (α × α) := Id.run do
  let mut lam := lam
  let mut phi := phi
  lam := (lam + frame.from_greenwich) + frame.lam0
  if ¬ (frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  if frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi frame.factor_one_es
  return (lam, phi)

structure Gen.engine.LongLat (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

@[nospecialize] def Gen.engine.LongLat.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.LongLat.forward {α : Type} [Num α] (self : (Gen.engine.LongLat α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  return ({ x := (Gen.engine.wrap_longitude (α := α)) self.frame.lon_wrap lam, y := phi, z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.LongLat.input_kind {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.LongLat.inverse {α : Type} [Num α] (self : (Gen.engine.LongLat α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut phi := coord.y
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi self.frame.factor_one_es
  let mut lam := (coord.x + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.LongLat.output_kind {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

inductive Gen.engine.TmercAlgo where
  | Exact
  | Evenden
  | Auto
deriving Inhabited, Repr, DecidableEq
def Gen.engine.TmercAlgo.toIdx : Gen.engine.TmercAlgo → Int
  | .Exact => 0
  | .Evenden => 1
  | .Auto => 2

@[nospecialize] def Gen.engine.auto_is_exact_only {α : Type} [Num α] (es : α) (phi0 : α) (k0 : α) : Bool :=
  ((decide (es > (0.1 : α))) || (decide (¬ Num.eq phi0 (0.0 : α)))) || (decide ((Num.abs (k0 - (1.0 : α))) > (0.01 : α)))

structure Gen.engine.NativeProjected (α : Type) where
  frame : (Gen.engine.Frame α)
  forward_xy : (α → α → (Except Gen.error.ProjectionError (Gen.coord.Projected α)))
  inverse_xy : ((Gen.coord.Projected α) → (Except Gen.error.ProjectionError (Gen.coord.Geographic α)))
deriving Inhabited

@[nospecialize] def Gen.engine.NativeProjected.new {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (forward_xy : (α → α → (Except Gen.error.ProjectionError (Gen.coord.Projected α)))) (inverse_xy : ((Gen.coord.Projected α) → (Except Gen.error.ProjectionError (Gen.coord.Geographic α)))) : (Gen.engine.NativeProjected α) :=
  ({ frame := frame, forward_xy := forward_xy, inverse_xy := inverse_xy } : (Gen.engine.NativeProjected α))

@[nospecialize] def Gen.engine.NativeProjected.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.NativeProjected α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.NativeProjected.forward {α : Type} [Num α] (self : (Gen.engine.NativeProjected α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.latitude_gate (α := α)) coord.y
  let lat := t'1
  let t'2 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (self.forward_xy (coord.x - self.frame.from_greenwich) lat)
  let projected := t'2
  return ({ x := self.frame.fr_meter * projected.east, y := self.frame.fr_meter * projected.north, z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.NativeProjected.input_kind {α : Type} [Num α] (self : (Gen.engine.NativeProjected α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.NativeProjected.inverse {α : Type} [Num α] (self : (Gen.engine.NativeProjected α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (self.inverse_xy ({ east := self.frame.to_meter * coord.x, north := self.frame.to_meter * coord.y } : (Gen.coord.Projected α)))
  let geographic := t'1
  return ({ x := (Rs.toRadians geographic.lon_deg) + self.frame.from_greenwich, y := Rs.toRadians geographic.lat_deg, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.NativeProjected.output_kind {α : Type} [Num α] (self : (Gen.engine.NativeProjected α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.engine.NativeProjected.output_to_metre {α : Type} [Num α] (self : (Gen.engine.NativeProjected α)) : α :=
  self.frame.to_meter

structure Gen.engine.SphereTmerc (α : Type) where
  a : α
  k0 : α
  lam0 : α
  phi0 : α
  x0 : α
  y0 : α
deriving Inhabited

@[nospecialize] def Gen.engine.sphere_tmerc_forward {α : Type} [Num α] (sphere : (Gen.engine.SphereTmerc α)) (lon : α) (lat : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  let { a := a, k0 := k0, lam0 := lam0, phi0 := phi0, x0 := x0, y0 := y0 } := sphere
  let EPS10 : α := (1.0e-10 : α)
  let lam := (Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon) - lam0)
  let phi := Rs.clampF lat (-(Rs.fracPi2 : α)) (Rs.fracPi2 : α)
  let cosphi := Num.cos phi
  let b := cosphi * (Num.sin lam)
  if (Num.abs ((Num.abs b) - (1.0 : α))) ≤ EPS10 then
    throw Gen.error.ProjectionError.OutsideDomain
  let x := k0 * ((Gen.fmath.asinh (α := α)) ((Num.sin lam) / ((Gen.fmath.hypot (α := α)) (Num.tan phi) (Num.cos lam))))
  let angle := Num.atan2 (Num.sin phi) (cosphi * (Num.cos lam))
  let angle'1 := k0 * (angle - phi0)
  return ({ east := (a * x) + x0, north := (a * angle'1) + y0 } : (Gen.coord.Projected α))

@[nospecialize] def Gen.engine.sphere_tmerc_inverse {α : Type} [Num α] (sphere : (Gen.engine.SphereTmerc α)) (xy : (Gen.coord.Projected α)) : (Except Gen.error.ProjectionError (Gen.coord.Geographic α)) := do
  let { a := a, k0 := k0, lam0 := lam0, phi0 := phi0, x0 := x0, y0 := y0 } := sphere
  let x := (xy.east - x0) / a
  let y := (xy.north - y0) / a
  let g := (Gen.fmath.sinh (α := α)) (x / k0)
  if (Num.isInfinite g) = true then
    throw Gen.error.ProjectionError.OutsideDomain
  let d := phi0 + (y / k0)
  let cos_d := Num.cos d
  let phi := Num.atan2 (Num.sin d) ((Gen.fmath.hypot (α := α)) g cos_d)
  let lam := Num.atan2 g cos_d
  return ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (lam + lam0)), lat_deg := Rs.toDegrees phi } : (Gen.coord.Geographic α))

@[nospecialize] def Gen.engine.tmerc_algo {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.TmercAlgo) := do
  let mut t'1 : Bool := default
  if (Gen.engine.Params.flag (α := α) params "algo") = true then
    let t'2 ← Gen.engine.Params.switch (α := α) params "south"
    let t'3 ← Gen.engine.Params.switch (α := α) params "approx"
    t'1 := t'3
  else
    t'1 := Gen.engine.Params.is_on (α := α) params "approx"
  let approx := t'1
  if approx = true then
    return Gen.engine.TmercAlgo.Evenden
  match Gen.engine.Params.text (α := α) params "algo" with
  | none =>
    return Gen.engine.TmercAlgo.Exact
  | some "evenden_snyder" =>
    return Gen.engine.TmercAlgo.Evenden
  | some "poder_engsager" =>
    return Gen.engine.TmercAlgo.Exact
  | some "auto" =>
    return Gen.engine.TmercAlgo.Auto
  | some _ =>
    throw (Gen.engine.CreateError.IllegalValue "algo")

@[nospecialize] def Gen.engine.Params.integer {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option Int)) := do
  let some text := Gen.engine.Params.text (α := α) self key
    | return none
  if ¬ (((Rs.bytes text).all (fun (byte : Int) => Rs.isDigit byte)) = true) then
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))
  let t'1 ← Gen.engine.Params.number (α := α) self key
  let some value := t'1
    | throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))
  if ((¬ Num.eq (value - Num.trunc value) (0.0 : α)) ∨ (value < (Num.ofInt ((-(2 ^ 31)) : Int) : α))) ∨ (value > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))
  return some (Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value)

@[nospecialize] def Gen.engine.PipelineStack.pop_axis {α : Type} [Num α] (self : (Gen.engine.PipelineStack α)) (axis : Int) : ((Option α) × (Gen.engine.PipelineStack α)) := Id.run do
  let mut self := self
  let t'1 := (Rs.idx self.axes axis).back?
  self := ({ self with axes := Rs.setIdx self.axes axis (Rs.idx self.axes axis).pop } : (Gen.engine.PipelineStack α))
  return (t'1, self)

@[nospecialize] def Gen.engine.PipelineStack.push_axis {α : Type} [Num α] (self : (Gen.engine.PipelineStack α)) (axis : Int) (value : α) : (Gen.engine.PipelineStack α) := Id.run do
  let mut self := self
  self := ({ self with axes := Rs.setIdx self.axes axis ((Rs.idx self.axes axis).push value) } : (Gen.engine.PipelineStack α))
  return self

@[nospecialize] def Gen.engine.CreateError.file {α : Type} [Num α] (text : String) : Gen.engine.CreateError :=
  (Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) text

@[nospecialize] def Gen.engine.Params.mark_read_texts {α : Type} [Num α] (self : Gen.engine.Params) (texts : (Array String)) : Gen.engine.Params := Id.run do
  let texts'1 := texts
  let mut out := self
  for at' in Rs.rangeI (0 : Int) (Int.ofNat out.items.size) do
    if (texts'1.contains (Rs.idx out.items at').text) = true then
      out := ({ out with items := Rs.setIdx out.items at' (Gen.engine.Item.mark_used (α := α) (Rs.idx out.items at')) } : Gen.engine.Params)
  return out

@[nospecialize] def Gen.engine.Params.entries {α : Type} [Num α] (self : Gen.engine.Params) : (Array (String × (Option String))) :=
  (Gen.engine.Params.first_visible (α := α) self).map (fun (item : Gen.engine.Item) => (item.key, item.value))

@[nospecialize] def Gen.engine.Params.keys {α : Type} [Num α] (self : Gen.engine.Params) : (Array String) :=
  (Gen.engine.Params.first_visible (α := α) self).map (fun (item : Gen.engine.Item) => item.key)

@[nospecialize] def Gen.engine.has_word {α : Type} [Num α] (definition : String) (wanted : (Array String)) : Bool :=
  ((Gen.proj_words.words (α := α)) definition).any (fun (word : String) => wanted.contains (Rs.trimStartMatches word (Rs.pChar '+')))

@[nospecialize] def Gen.engine.has_inv {α : Type} [Num α] (definition : String) : Bool :=
  (Gen.engine.has_word (α := α)) definition #["inv"]

@[nospecialize] def Gen.engine.kinds_compatible {α : Type} [Num α] (left : Gen.engine.IoKind) (right : Gen.engine.IoKind) : Bool :=
  ((decide (left = Gen.engine.IoKind.Any)) || (decide (right = Gen.engine.IoKind.Any))) || (decide (left = right))

inductive Gen.engine.DatumShift where
  | Towgs84 (f0 : String)
  | Nadgrids (f0 : String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.engine.Params.read_datum_keys {α : Type} [Num α] (self : Gen.engine.Params) : Gen.engine.Params := Id.run do
  let first := fun (key : String) => (self.items.findIdx? (fun (item : Gen.engine.Item) => decide (item.key = key))).map Int.ofNat
  let mut out := self
  match (first "nadgrids").or (first "towgs84") with
  | some at' =>
    out := ({ out with items := Rs.setIdx out.items at' (Gen.engine.Item.mark_used (α := α) (Rs.idx out.items at')) } : Gen.engine.Params)
  | _ =>
    pure ()
  match first "geoidgrids" with
  | some at' =>
    out := ({ out with items := Rs.setIdx out.items at' (Gen.engine.Item.mark_used (α := α) (Rs.idx out.items at')) } : Gen.engine.Params)
  | _ =>
    pure ()
  return out

@[nospecialize] def Gen.engine.datum_record {α : Type} [Num α] (name : String) : (Option (String × Gen.engine.DatumShift)) := Id.run do
  let mut t'1 : (String × Gen.engine.DatumShift) := default
  match name with
  | "WGS84" =>
    t'1 := ("WGS84", Gen.engine.DatumShift.Towgs84 "0,0,0")
  | "NAD83" =>
    t'1 := ("GRS80", Gen.engine.DatumShift.Towgs84 "0,0,0")
  | "GGRS87" =>
    t'1 := ("GRS80", Gen.engine.DatumShift.Towgs84 "-199.87,74.79,246.62")
  | "NAD27" =>
    t'1 := ("clrk66", Gen.engine.DatumShift.Nadgrids "@conus,@alaska,@ntv2_0.gsb,@ntv1_can.dat")
  | "potsdam" =>
    t'1 := ("bessel", Gen.engine.DatumShift.Nadgrids "@BETA2007.gsb")
  | "carthage" =>
    t'1 := ("clrk80ign", Gen.engine.DatumShift.Towgs84 "-263.0,6.0,431.0")
  | "hermannskogel" =>
    t'1 := ("bessel", Gen.engine.DatumShift.Towgs84 "577.326,90.129,463.919,5.137,1.474,5.297,2.4232")
  | "ire65" =>
    t'1 := ("mod_airy", Gen.engine.DatumShift.Towgs84 "482.530,-130.596,564.557,-1.042,-0.214,-0.631,8.15")
  | "nzgd49" =>
    t'1 := ("intl", Gen.engine.DatumShift.Towgs84 "59.47,-5.04,187.44,0.47,-0.1,1.024,-4.5993")
  | "OSGB36" =>
    t'1 := ("airy", Gen.engine.DatumShift.Towgs84 "446.448,-125.157,542.060,0.1502,0.2470,0.8421,-20.4894")
  | _ =>
    return none
  return some t'1

@[nospecialize] def Gen.engine.expand_datum {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) := do
  let mut params := params
  match Option.map (fun (x__ : String) => x__) (Gen.engine.Params.text (α := α) params "datum") with
  | some name =>
    let some (ellps, shift) := (Gen.engine.datum_record (α := α)) name
      | throw (Gen.engine.CreateError.IllegalValue "datum")
    let visible := !(Gen.engine.Params.contains (α := α) params "ellps")
    let (t'1, t'2) := Gen.engine.Params.append (α := α) params ("ellps=" ++ ellps) visible
    params := t'2
    match shift with
    | Gen.engine.DatumShift.Towgs84 text =>
      let visible'4 := !(Gen.engine.Params.contains (α := α) params "towgs84")
      let (t'5, t'6) := Gen.engine.Params.append (α := α) params ("towgs84=" ++ text) visible'4
      params := t'6
    | Gen.engine.DatumShift.Nadgrids text =>
      let visible'8 := !(Gen.engine.Params.contains (α := α) params "nadgrids")
      let (t'9, t'10) := Gen.engine.Params.append (α := α) params ("nadgrids=" ++ text) visible'8
      params := t'10
  | _ =>
    pure ()
  return params

@[nospecialize] def Gen.engine.Params.remove {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Gen.engine.Params := Id.run do
  let mut self := self
  self := ({ self with items := self.items.filter (fun (item : Gen.engine.Item) => decide (item.key ≠ key)) } : Gen.engine.Params)
  return self

@[nospecialize] def Gen.engine.split_pipeline {α : Type} [Num α] (definition : String) : (Array String) := Id.run do
  let mut parts := #[""]
  for token in (Gen.proj_words.split (α := α)) ((Gen.proj_words.shrink (α := α)) definition) do
    if (Rs.trimStartMatches token (Rs.pChar '+')) = "step" then
      parts := parts.push ""
      continue
    let t'2 := Int.ofNat parts.size - 1
    let t'5 := t'2
    if ¬ ((Rs.idx parts t'5).isEmpty = true) then
      parts := Rs.setIdx parts t'5 ((Rs.idx parts t'5).push ' ')
    parts := Rs.setIdx parts t'5 ((Rs.idx parts t'5) ++ token)
  parts := parts.filter (fun (part : String) => !part.isEmpty)
  return parts

@[nospecialize] def Gen.engine.step_precedes_pipeline {α : Type} [Num α] (definition : String) : Bool :=
  (let words := (Gen.proj_words.words (α := α)) definition; let tokens := words.map (fun (token : String) => Rs.trimStartMatches token (Rs.pChar '+')); let step := (tokens.findIdx? (fun (token : String) => decide (token = "step"))).map Int.ofNat; let pipeline := (tokens.findIdx? (fun (token : String) => Rs.startsWith token (Rs.pStr "proj=pipeline"))).map Int.ofNat; match (step, pipeline) with | (some step_at, some pipeline_at) => decide (step_at < pipeline_at) | (some _, none) => true | _ => false)

@[nospecialize] def Gen.engine.CreateError.fmt {α : Type} [Num α] (self : Gen.engine.CreateError) (f : String) : (Except Unit String) := do
  let mut f := f
  match self with
  | Gen.engine.CreateError.UnknownProj name =>
    let t'2 := f
    f := f ++ ("unknown +proj=" ++ name)
    .ok ()
    return f
  | Gen.engine.CreateError.UnknownParameter name =>
    let t'4 := f
    f := f ++ ("unknown parameter +" ++ name)
    .ok ()
    return f
  | Gen.engine.CreateError.IllegalValue name =>
    let t'6 := f
    f := f ++ ("illegal value for +" ++ name)
    .ok ()
    return f
  | Gen.engine.CreateError.MissingArgument name =>
    let t'8 := f
    f := f ++ ("missing +" ++ name)
    .ok ()
    return f
  | Gen.engine.CreateError.Unsupported what =>
    let t'10 := f
    f := f ++ (what ++ " is not built")
    .ok ()
    return f
  | Gen.engine.CreateError.NoInverse name =>
    let t'12 := f
    f := f ++ ("Pipeline: Inverse operation for " ++ name ++ " is not available")
    .ok ()
    return f
  | Gen.engine.CreateError.Rejected _ text | Gen.engine.CreateError.Syntax text =>
    let t'14 := f
    f := f ++ text
    .ok ()
    return f
  | Gen.engine.CreateError.NoShape =>
    let t'16 := f
    f := f ++ "Must specify ellipsoid or sphere"
    .ok ()
    return f

@[nospecialize] def Gen.engine.CreateError.is_missing_file {α : Type} [Num α] (self : Gen.engine.CreateError) : Bool :=
  match self with | Gen.engine.CreateError.Unsupported what => decide (what = "grid") | Gen.engine.CreateError.Rejected code _ => decide (code = (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int)) | _ => false

@[nospecialize] def Gen.engine.TransformError.fmt {α : Type} [Num α] (self : Gen.engine.TransformError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ (match self with | Gen.engine.TransformError.OutsideDomain => "point is outside the projection domain" | Gen.engine.TransformError.OutsideGrid => "point is outside the grid" | Gen.engine.TransformError.MissingTime => "coordinate is missing a time" | Gen.engine.TransformError.NoInverse => "inverse is not available" | Gen.engine.TransformError.InvalidCoord => "coordinate is invalid" | Gen.engine.TransformError.NonFinite => "coordinate is not finite" | Gen.engine.TransformError.NetworkUnavailable => "a grid could not be downloaded")
  .ok ()
  return f

@[nospecialize] def Gen.engine.parse_gie_coord {α : Type} [Num α] (text : String) : (Option ((Gen.engine.Coord α) × Int)) := Id.run do
  let mut coord := ({ x := (0.0 : α), y := (0.0 : α), z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))
  let mut count := (0 : Int)
  for token in Rs.words text do
    if count = (4 : Int) then
      break
    let mut t'1 : α := default
    if token = "HUGE_VAL" then
      t'1 := (Num.infinity : α)
    else
      if (Rs.eqIgnoreCase token "nan") = true then
        t'1 := (Num.nan : α)
      else
        if ((((Rs.contains token (Rs.pChar 'd')) = true) ∨ ((Rs.contains token (Rs.pChar 'D')) = true)) ∨ ((Rs.contains token (Rs.pChar '\'')) = true)) ∨ ((Rs.contains token (Rs.pChar '"')) = true) then
          let some parsed := (Gen.engine.assemble_dms (α := α)) token
            | break
          t'1 := parsed
        else
          let some parsed := (Gen.engine.proj_number (α := α)) token
            | break
          t'1 := parsed
    let value := t'1
    match count with
    | 0 =>
      coord := ({ coord with x := value } : (Gen.engine.Coord α))
    | 1 =>
      coord := ({ coord with y := value } : (Gen.engine.Coord α))
    | 2 =>
      coord := ({ coord with z := value } : (Gen.engine.Coord α))
    | _ =>
      coord := ({ coord with t := value } : (Gen.engine.Coord α))
    count := count + (1 : Int)
  if count < (2 : Int) then
    return none
  else
    return some (coord, count)

@[nospecialize] def Gen.engine.lpz_dist {α : Type} [Num α] (a : α) (es : α) (left : (Gen.engine.Coord α)) (right : (Gen.engine.Coord α)) : α := Id.run do
  if (¬ ((Num.isFinite left.x) = true)) ∨ (¬ ((Num.isFinite right.x) = true)) then
    return (Num.infinity : α)
  let phi := (0.5 : α) * (left.y + right.y)
  let sinphi := Num.sin phi
  let one := (1.0 : α) - ((es * sinphi) * sinphi)
  let meridional := (a * ((1.0 : α) - es)) / (one * (Num.sqrt one))
  let parallel := (a * (Num.cos phi)) / (Num.sqrt one)
  let east := ((Gen.angle.adjlon (α := α)) (right.x - left.x)) * parallel
  let north := (right.y - left.y) * meridional
  return Num.sqrt (((east * east) + (north * north)) + (Num.powi (right.z - left.z) (2 : Int)))

@[nospecialize] def Gen.engine.xyz_dist {α : Type} [Num α] (left : (Gen.engine.Coord α)) (right : (Gen.engine.Coord α)) : α :=
  (let dx := left.x - right.x; let dy := left.y - right.y; let dz := left.z - right.z; Num.sqrt (((dx * dx) + (dy * dy)) + (dz * dz)))

@[nospecialize] def Gen.engine.BATCH_CHUNK {α : Type} [Num α] : Int :=
  (256 : Int)

@[nospecialize] def Gen.engine.Classic.with_batch {α : Type} [Num α] (self : (Gen.engine.Classic α)) (batch : (Gen.engine.ProjectedBatch α)) : (Gen.engine.Classic α) := Id.run do
  let mut self := self
  if ¬ (self.frame.over = true) then
    self := ({ self with batch := some batch } : (Gen.engine.Classic α))
  return self

@[nospecialize] def Gen.engine.Coord.beq {α : Type} [Num α] (a b : (Gen.engine.Coord α)) : Bool :=
  (decide (Num.eq a.x b.x)) && (decide (Num.eq a.y b.y)) && (decide (Num.eq a.z b.z)) && (decide (Num.eq a.t b.t))

@[nospecialize] def Gen.engine.Item.clone {α : Type} [Num α] (self : Gen.engine.Item) : Gen.engine.Item :=
  ({ key := self.key, value := self.value, text := self.text, visible := self.visible, used := Gen.engine.Item.is_used (α := α) self } : Gen.engine.Item)

@[nospecialize] def Gen.engine.to_degrees_chunk {α : Type} [Num α] (radians : (Array α)) (degrees : (Array α)) : (Array α) := Id.run do
  let mut degrees := degrees
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat degrees.size) (Int.ofNat radians.size)) do
    let t'5 := t'2
    let radian := Rs.idx radians t'2
    degrees := Rs.setIdx degrees t'5 (Rs.toDegrees radian)
  return degrees

end ProjModel
