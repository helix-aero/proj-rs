-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.proj.raw

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj_iso.AxisOrder where
  | Normalized
  | Authority
deriving Inhabited, Repr, DecidableEq
def Gen.proj_iso.AxisOrder.toIdx : Gen.proj_iso.AxisOrder → Int
  | .Normalized => 0
  | .Authority => 1

def Gen.proj_iso.DEFERRED_TEXT {α : Type} [Num α] : String :=
  "unavailable until proj_trans is called"

inductive Gen.proj_iso.Lead where
  | LatOrNorthing
  | LonOrEasting
deriving Inhabited, Repr, DecidableEq
def Gen.proj_iso.Lead.toIdx : Gen.proj_iso.Lead → Int
  | .LatOrNorthing => 0
  | .LonOrEasting => 1

structure Gen.proj_iso.Reported (α : Type) where
  operation : (Gen.iso19111.model.CoordinateOperation α)
  definition : String
deriving Inhabited

structure Gen.proj_iso.Side where
  lead : Gen.proj_iso.Lead
  geographic : Bool
deriving Inhabited, Repr, DecidableEq

def Gen.proj_iso.Side.VERTICAL {α : Type} [Num α] : Gen.proj_iso.Side :=
  ({ lead := Gen.proj_iso.Lead.LonOrEasting, geographic := false } : Gen.proj_iso.Side)

def Gen.proj_iso.Side.in_pipeline_order {α : Type} [Num α] (self : Gen.proj_iso.Side) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  match self.lead with | Gen.proj_iso.Lead.LatOrNorthing => ({ x := coord.y, y := coord.x, z := coord.z, t := coord.t } : (Gen.engine.Coord α)) | Gen.proj_iso.Lead.LonOrEasting => coord

def Gen.proj_iso.is_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) => true | _ => false

def Gen.proj_iso.Side.of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Gen.proj_iso.Side :=
  (let lead := if ((Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) crs) = true then Gen.proj_iso.Lead.LatOrNorthing else Gen.proj_iso.Lead.LonOrEasting; ({ lead := lead, geographic := (Gen.proj_iso.is_geographic (α := α)) crs } : Gen.proj_iso.Side))

structure Gen.proj_iso.Times (α : Type) where
  point : (Option α)
  normalized : ((Option α) × (Option α))
deriving Inhabited

def Gen.proj_iso.bare_tokens {α : Type} [Num α] (definition : String) : (Array String) :=
  (Rs.words definition).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)

def Gen.proj_iso.drop_trailing_swap {α : Type} [Num α] (tokens : (Array String)) : (Array String) := Id.run do
  let mut tokens := tokens
  let len := Int.ofNat tokens.size
  if (((len ≥ (3 : Int)) ∧ ((Rs.idx tokens (len - (3 : Int))) = "step")) ∧ ((Rs.idx tokens (len - (2 : Int))) = "proj=axisswap")) ∧ ((Rs.idx tokens (len - (1 : Int))) = "order=2,1") then
    tokens := Rs.slice tokens 0 (len - (3 : Int))
  return tokens

def Gen.proj_iso.engineering_axes {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Array (Gen.iso19111.model.Axis α))) :=
  match crs with | Gen.iso19111.model.Crs.Engineering engineering => (match Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) engineering with | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian => some (Gen.iso19111.model.CartesianCS.axes' (α := α) cartesian) | _ => none) | _ => none

def Gen.proj_iso.format_year {α : Type} [Num α] (year : α) : String :=
  if ((Num.isFinite year) = true) ∧ (Num.eq (year - Num.trunc year) (0.0 : α)) then (Num.fixed 0 year) else (Num.disp year)

partial def Gen.proj_iso.horizontal_part {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Compound compound => (let t'1 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound; (let part__2 := t'1; if ((part__2.size = 2)) then (let horizontal := Rs.idx part__2 0; let u_vertical := Rs.idx part__2 1; (Gen.proj_iso.horizontal_part (α := α)) horizontal) else (match t'1 with | _ => none))) | Gen.iso19111.model.Crs.Bound bound => (Gen.proj_iso.horizontal_part (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | other => some other

def Gen.proj_iso.is_horizontal {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  (((Gen.proj_iso.is_geographic (α := α)) crs) || (match crs with | Gen.iso19111.model.Crs.Projected _ | Gen.iso19111.model.Crs.DerivedProjected _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false)) || ((Gen.proj_iso.engineering_axes (α := α)) crs).isSome

def Gen.proj_iso.is_step_list {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated list => (if (¬ ((Gen.iso19111.model.ConcatenatedOperation.is_proj_based (α := α) list) = true)) then true else (match operation with | _ => false)) | _ => (match operation with | _ => false)

def Gen.proj_iso.is_switched {α : Type} [Num α] (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : Bool :=
  #[source, target].any (fun (side : Gen.proj_iso.Side) => decide (side.lead = Gen.proj_iso.Lead.LatOrNorthing))

def Gen.proj_iso.reported_candidate {α : Type} [Num α] (items : (Array (Gen.iso19111.alternatives.Item α))) : (Option (Gen.proj_iso.Reported α)) := do
  let mut t'1 : (Gen.iso19111.alternatives.Item α) := default
  let t'2 := items
  let part__3 := t'2
  if ((part__3.size = 1)) then
    let only := Rs.idx part__3 0
    t'1 := only
  else
    match t'2 with
    | _ =>
      let mut instantiable := items.filter (fun (item : (Gen.iso19111.alternatives.Item α)) => item.instantiable)
      let t'4 := Rs.getO instantiable 0
      instantiable := Rs.slice instantiable 1 (Int.ofNat instantiable.size)
      let t'5 := Rs.getO instantiable 0
      instantiable := Rs.slice instantiable 1 (Int.ofNat instantiable.size)
      match (t'4, t'5) with
      | (.some item, .none) =>
        t'1 := item
      | _ =>
        return (← none)
  let item := t'1
  let t'6 ← item.definition
  some ({ operation := item.iso, definition := t'6 } : (Gen.proj_iso.Reported α))

def Gen.proj_iso.sides {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.proj_iso.Side × Gen.proj_iso.Side)) := do
  let side := fun (crs : (Gen.iso19111.model.Crs α)) => Option.map (Gen.proj_iso.Side.of (α := α)) (((Gen.proj_iso.horizontal_part (α := α)) crs).filter (fun (crs'1 : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) crs'1))
  match (source, target) with
  | (Gen.iso19111.model.Crs.Vertical _, Gen.iso19111.model.Crs.Vertical _) =>
    some ((Gen.proj_iso.Side.VERTICAL (α := α) : Gen.proj_iso.Side), (Gen.proj_iso.Side.VERTICAL (α := α) : Gen.proj_iso.Side))
  | (Gen.iso19111.model.Crs.Vertical _, _) =>
    Option.map (fun (side'2 : Gen.proj_iso.Side) => (side'2, side'2)) (side target)
  | (_, Gen.iso19111.model.Crs.Vertical _) =>
    Option.map (fun (side'3 : Gen.proj_iso.Side) => (side'3, side'3)) (side source)
  | _ =>
    let t'4 ← side source
    let t'5 ← side target
    some (t'4, t'5)

def Gen.proj_iso.step_error {α : Type} [Num α] (error : Gen.proj.raw.PairError) : Gen.engine.TransformError :=
  match error with | Gen.proj.raw.PairError.Step error'1 => error'1 | Gen.proj.raw.PairError.NoOperation => Gen.engine.TransformError.OutsideGrid

def Gen.proj_iso.swaps_for_visualization {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  (Option.map (Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) (((Gen.proj_iso.horizontal_part (α := α)) crs).filter (fun (part : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) part))).getD false

def Gen.proj_iso.with_authority_swaps {α : Type} [Num α] (visualized : String) (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : String := Id.run do
  let tokens := (Gen.proj_iso.bare_tokens (α := α)) visualized
  if (Option.map (fun (x__ : String) => x__) (Rs.getO tokens 0)) ≠ (some "proj=pipeline") then
    return visualized
  let swap := #["step", "proj=axisswap", "order=2,1"]
  let mut out := #["proj=pipeline"]
  if source.lead = Gen.proj_iso.Lead.LatOrNorthing then
    out := out ++ (swap.map (fun (x__ : String) => x__))
  out := out ++ (Rs.slice tokens (1 : Int) (Int.ofNat tokens.size))
  if target.lead = Gen.proj_iso.Lead.LatOrNorthing then
    out := out ++ (swap.map (fun (x__ : String) => x__))
  return Rs.join out " "

def Gen.proj_iso.with_epoch_steps {α : Type} [Num α] (definition : String) (p'1 : (String × String)) : String := Id.run do
  let (year, last) := p'1
  let plus := (Rs.words definition).any (fun (token : String) => Rs.startsWith token (Rs.pChar '+'))
  let mark := fun (token : String) => if plus = true then ("+" ++ token) else token
  let tokens := (Rs.words definition).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)
  let set := #["step", "proj=set", "v_4=" ++ year]
  let mut out : (Array String) := #[]
  if (Option.map (fun (x__ : String) => x__) (Rs.getO tokens 0)) = (some "proj=noop") then
    out := out.push (mark "proj=pipeline")
    for token in set do
      out := out.push (mark token)
  else
    if (Option.map (fun (x__ : String) => x__) (Rs.getO tokens 0)) = (some "proj=pipeline") then
      out := out.push (mark "proj=pipeline")
      for token in set do
        out := out.push (mark token)
      for token in Rs.slice tokens (1 : Int) (Int.ofNat tokens.size) do
        out := out.push (mark token)
    else
      out := out.push (mark "proj=pipeline")
      for token in set do
        out := out.push (mark token)
      out := out.push (mark "step")
      for token in tokens do
        out := out.push (mark token)
  let closing := #["step", "proj=set", "v_4=" ++ last]
  for token in closing do
    out := out.push (mark token)
  return Rs.join out " "

def Gen.proj_iso.without_epoch_steps {α : Type} [Num α] (definition : String) : (String × (Option (String × String))) := Id.run do
  let tokens := (Gen.proj_iso.bare_tokens (α := α)) definition
  let tokens'1 := tokens.map (fun (x__ : String) => x__)
  let t'2 := tokens'1
  let part__3 := t'2
  if ((7 ≤ part__3.size) ∧ ((Rs.idx part__3 0) = "proj=pipeline") ∧ ((Rs.idx part__3 1) = "step") ∧ ((Rs.idx part__3 2) = "proj=set") ∧ ((Rs.idx part__3 (Int.ofNat part__3.size - 3)) = "step") ∧ ((Rs.idx part__3 (Int.ofNat part__3.size - 2)) = "proj=set")) then
    let first := Rs.idx part__3 3
    let body := Rs.slice part__3 4 (Int.ofNat part__3.size - 3)
    let last := Rs.idx part__3 (Int.ofNat part__3.size - 1)
    match (Rs.stripPrefix first (Rs.pStr "v_4="), Rs.stripPrefix last (Rs.pStr "v_4=")) with
    | (.some first'4, .some last'5) =>
      let undated := if body.isEmpty = true then "proj=noop" else ("proj=pipeline " ++ (Rs.join body " "))
      return (undated, some (first'4, last'5))
    | _ =>
      pure ()
  else
    match t'2 with
    | _ =>
      pure ()
  return (definition, none)

end ProjModel
