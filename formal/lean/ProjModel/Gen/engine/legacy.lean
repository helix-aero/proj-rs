-- Written by formal/extract from src/projections/legacy.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.engine.legacy

structure DatumCart (α : Type) where
  wgs84 : (Gen.engine.Step α)
  local' : (Gen.engine.Step α)
  helmert : (Option (Gen.engine.Step α))
deriving Inhabited

structure Legacy (α : Type) where
  inner : (Gen.engine.Step α)
  horizontal : (Option (Gen.engine.Step α))
  datum : (Option (Gen.engine.legacy.DatumCart α))
  vertical : (Option (Gen.engine.Step α))
  axis : (Option (Gen.engine.Step α))
  in_kind : Gen.engine.IoKind
  out_kind : Gen.engine.IoKind
  a : α
  es : α
deriving Inhabited

def Legacy.datum_inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.horizontal with
  | .some horizontal =>
    return (← horizontal.forward coord)
  | _ =>
    pure ()
  match self.datum with
  | .some datum =>
    let t'1 ← datum.local'.forward coord
    coord := t'1
    match datum.helmert with
    | .some helmert =>
      let t'2 ← helmert.forward coord
      coord := t'2
    | _ =>
      pure ()
    let t'3 ← datum.wgs84.inverse coord
    coord := t'3
  | _ =>
    pure ()
  return coord

def Legacy.after_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.vertical with
  | .some vertical =>
    let t'1 ← vertical.inverse coord
    coord := t'1
  | _ =>
    pure ()
  Gen.engine.legacy.Legacy.datum_inverse (α := α) self coord

def Legacy.datum_forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.horizontal with
  | .some horizontal =>
    return (← horizontal.inverse coord)
  | _ =>
    pure ()
  match self.datum with
  | .some datum =>
    let t'1 ← datum.wgs84.forward coord
    coord := t'1
    match datum.helmert with
    | .some helmert =>
      let t'2 ← helmert.inverse coord
      coord := t'2
    | _ =>
      pure ()
    let t'3 ← datum.local'.inverse coord
    coord := t'3
  | _ =>
    pure ()
  return coord

def Legacy.before_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  let t'1 ← Gen.engine.legacy.Legacy.datum_forward (α := α) self coord
  coord := t'1
  match self.vertical with
  | .some vertical =>
    let t'2 ← vertical.forward coord
    coord := t'2
  | _ =>
    pure ()
  return coord

def Legacy.computes_height {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Bool :=
  self.inner.computes_height || self.vertical.isSome

def Legacy.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (α × α) :=
  (self.a, self.es)

def Legacy.forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.engine.legacy.Legacy.before_inner (α := α) self coord
  let t'2 ← self.inner.forward t'1
  let coord := t'2
  match self.axis with
  | .some axis =>
    axis.forward coord
  | _ =>
    return coord

def Legacy.input_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.in_kind

def Legacy.inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut t'1 : (Gen.engine.Coord α) := default
  match self.axis with
  | .some axis =>
    let t'2 ← axis.inverse coord
    t'1 := t'2
  | _ =>
    t'1 := coord
  let coord := t'1
  let t'3 ← self.inner.inverse coord
  Gen.engine.legacy.Legacy.after_inner (α := α) self t'3

def Legacy.output_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.out_kind

def Legacy.toStep {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (Gen.engine.Step α) where
  forward := Gen.engine.legacy.Legacy.forward (α := α) self
  inverse := Gen.engine.legacy.Legacy.inverse (α := α) self
  input_kind := Gen.engine.legacy.Legacy.input_kind (α := α) self
  output_kind := Gen.engine.legacy.Legacy.output_kind (α := α) self
  computes_height := Gen.engine.legacy.Legacy.computes_height (α := α) self

def swapped {α : Type} [Num α] (params : Gen.engine.Params) : Bool :=
  (Option.map (fun (text : String) => decide (text ≠ "enu")) (Gen.engine.Params.text (α := α) params "axis")).getD false

def applies {α : Type} [Num α] (name : String) (params : Gen.engine.Params) : Bool := Id.run do
  if (match name with | "helmert" | "hgridshift" | "vgridshift" | "gridshift" | "xyzgridshift" | "cart" | "geocent" | "axisswap" | "molodensky" | "molobadekas" | "push" | "pop" | "set" | "unitconvert" | "deformation" | "defmodel" | "tinshift" | "affine" | "noop" => true | _ => false) = true then
    return false
  return (((Gen.engine.Params.flag (α := α) params "towgs84") || (Gen.engine.Params.flag (α := α) params "nadgrids")) || (Gen.engine.Params.flag (α := α) params "geoidgrids")) || ((Gen.engine.legacy.swapped (α := α)) params)

def number {α : Type} [Num α] (value : α) : String :=
  "{value:.16}"

def local_cart {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : String := Id.run do
  match Gen.engine.Params.text (α := α) params "ellps" with
  | .some name =>
    return "+proj=cart +ellps=" ++ name
  | _ =>
    pure ()
  let earth := frame.earth
  if Num.eq (Gen.ellipsoid.Ellipsoid.flattening (α := α) earth) (0.0 : α) then
    return "+proj=cart +R=" ++ ((Gen.engine.legacy.number (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) earth))
  else
    return "+proj=cart +a=" ++ ((Gen.engine.legacy.number (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) earth)) ++ " +rf=" ++ ((Gen.engine.legacy.number (α := α)) ((1.0 : α) / (Gen.ellipsoid.Ellipsoid.flattening (α := α) earth)))

def one_by_one {α : Type} [Num α] (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) (step : ((Gen.engine.Coord α) → (Except Gen.engine.TransformError (Gen.engine.Coord α)))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let t'5 := t'2
    let t'8 := t'2
    if (Rs.idx failed t'8).isNone = true then
      match step (Rs.idx coords t'5) with
      | .ok out =>
        coords := Rs.setIdx coords t'5 out
      | .error error =>
        failed := Rs.setIdx failed t'8 (some error)
  return (coords, failed)

def wgs84_earth {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) : Bool :=
  (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) - (6378137.0 : α))) < (1.0e-8 : α))) && (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) - (0.0066943799901413 : α))) < (1.0e-15 : α)))

end Gen.engine.legacy

end ProjModel
