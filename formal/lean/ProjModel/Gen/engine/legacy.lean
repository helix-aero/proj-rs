-- Written by formal/extract from src/projections/legacy.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.legacy.DatumCart (α : Type) where
  wgs84 : (Gen.engine.Step α)
  local' : (Gen.engine.Step α)
  helmert : (Option (Gen.engine.Step α))
deriving Inhabited

structure Gen.engine.legacy.Legacy (α : Type) where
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

def Gen.engine.legacy.Legacy.datum_inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.horizontal with
  | .some horizontal =>
    return (← horizontal.forward coord)
  | _ =>
    pure ()
  match self.datum with
  | .some datum =>
    let t'4 ← datum.local'.forward coord
    coord := t'4
    match datum.helmert with
    | .some helmert =>
      let t'6 ← helmert.forward coord
      coord := t'6
    | _ =>
      pure ()
    let t'8 ← datum.wgs84.inverse coord
    coord := t'8
  | _ =>
    pure ()
  return coord

def Gen.engine.legacy.Legacy.after_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.vertical with
  | .some vertical =>
    let t'2 ← vertical.inverse coord
    coord := t'2
  | _ =>
    pure ()
  Gen.engine.legacy.Legacy.datum_inverse (α := α) self coord

def Gen.engine.legacy.Legacy.datum_forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  match self.horizontal with
  | .some horizontal =>
    return (← horizontal.inverse coord)
  | _ =>
    pure ()
  match self.datum with
  | .some datum =>
    let t'4 ← datum.wgs84.forward coord
    coord := t'4
    match datum.helmert with
    | .some helmert =>
      let t'6 ← helmert.inverse coord
      coord := t'6
    | _ =>
      pure ()
    let t'8 ← datum.local'.inverse coord
    coord := t'8
  | _ =>
    pure ()
  return coord

def Gen.engine.legacy.Legacy.before_inner {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  let t'1 ← Gen.engine.legacy.Legacy.datum_forward (α := α) self coord
  coord := t'1
  match self.vertical with
  | .some vertical =>
    let t'3 ← vertical.forward coord
    coord := t'3
  | _ =>
    pure ()
  return coord

def Gen.engine.legacy.Legacy.computes_height {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Bool :=
  self.inner.computes_height || self.vertical.isSome

def Gen.engine.legacy.Legacy.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (α × α) :=
  (self.a, self.es)

def Gen.engine.legacy.Legacy.forward {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.engine.legacy.Legacy.before_inner (α := α) self coord
  let t'2 ← self.inner.forward t'1
  let coord'3 := t'2
  match self.axis with
  | .some axis =>
    axis.forward coord'3
  | _ =>
    return coord'3

def Gen.engine.legacy.Legacy.input_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.in_kind

def Gen.engine.legacy.Legacy.inverse {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut t'1 : (Gen.engine.Coord α) := default
  match self.axis with
  | .some axis =>
    let t'3 ← axis.inverse coord
    t'1 := t'3
  | _ =>
    t'1 := coord
  let coord'5 := t'1
  let t'6 ← self.inner.inverse coord'5
  Gen.engine.legacy.Legacy.after_inner (α := α) self t'6

def Gen.engine.legacy.Legacy.output_kind {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : Gen.engine.IoKind :=
  self.out_kind

def Gen.engine.legacy.Legacy.toStep {α : Type} [Num α] (self : (Gen.engine.legacy.Legacy α)) : (Gen.engine.Step α) where
  forward := Gen.engine.legacy.Legacy.forward (α := α) self
  inverse := Gen.engine.legacy.Legacy.inverse (α := α) self
  input_kind := Gen.engine.legacy.Legacy.input_kind (α := α) self
  output_kind := Gen.engine.legacy.Legacy.output_kind (α := α) self
  computes_height := Gen.engine.legacy.Legacy.computes_height (α := α) self

def Gen.engine.legacy.swapped {α : Type} [Num α] (params : Gen.engine.Params) : Bool :=
  (Option.map (fun (text : String) => decide (text ≠ "enu")) (Gen.engine.Params.text (α := α) params "axis")).getD false

def Gen.engine.legacy.applies {α : Type} [Num α] (name : String) (params : Gen.engine.Params) : Bool := Id.run do
  if (match name with | "helmert" | "hgridshift" | "vgridshift" | "gridshift" | "xyzgridshift" | "cart" | "geocent" | "axisswap" | "molodensky" | "molobadekas" | "push" | "pop" | "set" | "unitconvert" | "deformation" | "defmodel" | "tinshift" | "affine" | "noop" => true | _ => false) = true then
    return false
  return (((Gen.engine.Params.flag (α := α) params "towgs84") || (Gen.engine.Params.flag (α := α) params "nadgrids")) || (Gen.engine.Params.flag (α := α) params "geoidgrids")) || ((Gen.engine.legacy.swapped (α := α)) params)

def Gen.engine.legacy.number {α : Type} [Num α] (value : α) : String :=
  Num.fixed 16 value

def Gen.engine.legacy.local_cart {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : String := Id.run do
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

def Gen.engine.legacy.one_by_one {α : Type} [Num α] (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) (step : ((Gen.engine.Coord α) → (Except Gen.engine.TransformError (Gen.engine.Coord α)))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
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

def Gen.engine.legacy.wgs84_earth {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) : Bool :=
  (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) - (6378137.0 : α))) < (1.0e-8 : α))) && (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) - (0.0066943799901413 : α))) < (1.0e-15 : α)))

end ProjModel
