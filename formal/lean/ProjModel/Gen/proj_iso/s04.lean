-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.gpu.program
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.normalize.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj_info.s02
import ProjModel.Gen.proj_iso.s00
import ProjModel.Gen.proj_iso.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj_iso.Route (α : Type) where
  | Single (f0 : (Gen.engine.Operation α))
  | Alternatives (f0 : (Gen.iso19111.alternatives.Alternatives α))
deriving Inhabited

structure Gen.proj_iso.IsoPipeline (α : Type) where
  route : (Gen.proj_iso.Route α)
  source : Gen.proj_iso.Side
  target : Gen.proj_iso.Side
  chosen : (Gen.iso19111.model.CoordinateOperation α)
  reported : (Option (Gen.proj_iso.Reported α))
  times : (Option (Gen.proj_iso.Times α))
deriving Inhabited

@[nospecialize] def Gen.proj_iso.reported_candidate {α : Type} [Num α] (items : (Array (Gen.iso19111.alternatives.Item α))) : (Option (Gen.proj_iso.Reported α)) := do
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
      let t'5 := Rs.getO instantiable 0
      instantiable := Rs.slice instantiable 1 (Int.ofNat instantiable.size)
      let t'6 := Rs.getO instantiable 0
      instantiable := Rs.slice instantiable 1 (Int.ofNat instantiable.size)
      match (t'5, t'6) with
      | (some item, none) =>
        t'1 := item
      | _ =>
        return (← none)
  let item := t'1
  let t'7 ← item.definition
  some ({ operation := item.iso, definition := t'7 } : (Gen.proj_iso.Reported α))

@[nospecialize] def Gen.proj_iso.IsoPipeline.at_epoch {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  match self.times.bind (fun (times : (Gen.proj_iso.Times α)) => times.point) with | some t => ({ coord with t := t } : (Gen.engine.Coord α)) | none => coord

@[nospecialize] def Gen.proj_iso.IsoPipeline.current_item {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Option (Gen.iso19111.alternatives.Item α)) :=
  match self.route with | Gen.proj_iso.Route.Alternatives alternatives => Gen.iso19111.alternatives.Alternatives.current_item (α := α) alternatives | Gen.proj_iso.Route.Single _ => none

@[nospecialize] def Gen.proj_iso.IsoPipeline.normalized_time {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (way : Gen.proj.Direction) : (Option α) := do
  let t'1 ← self.times
  let (source, target) := t'1.normalized
  let t'2 ← match way with | Gen.proj.Direction.Forward => target | Gen.proj.Direction.Inverse => source
  let year := t'2
  let mut t'3 : String := default
  match Gen.proj_iso.IsoPipeline.current_item (α := α) self with
  | some item =>
    let t'5 ← item.definition
    t'3 := t'5
  | none =>
    let t'7 ← self.reported
    t'3 := t'7.definition
  let definition := t'3
  if ((Gen.proj_iso.without_epoch_steps (α := α)) definition).2.isNone then some year else none

@[nospecialize] def Gen.proj_iso.IsoPipeline.lower_gpu {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (way : Gen.proj.Direction) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  let Gen.proj_iso.Route.Single operation := self.route
    | return (false, program)
  let (from', to) := match way with | Gen.proj.Direction.Forward => (self.source, self.target) | Gen.proj.Direction.Inverse => (self.target, self.source)
  let swap := fun (side : Gen.proj_iso.Side) => if (decide (side.lead = Gen.proj_iso.Lead.LatOrNorthing)) then some ((Gen.gpu.program.GpuOp.affine (α := α)) Gen.gpu.program.Swap.Yes (1.0 : α) (1.0 : α)) else none
  match swap from' with
  | some op =>
    let t'3 := Gen.gpu.program.GpuProgram.push (α := α) program op
    program := t'3
  | _ =>
    pure ()
  let (t'4, t'5) := Gen.engine.Operation.lower_gpu (α := α) operation way program
  program := t'5
  if ¬ (t'4 = true) then
    return (false, program)
  match swap to with
  | some op =>
    let t'7 := Gen.gpu.program.GpuProgram.push (α := α) program op
    program := t'7
  | _ =>
    pure ()
  return (true, program)

@[nospecialize] def Gen.proj_iso.IsoPipeline.alternative_count {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : Int :=
  match self.route with | Gen.proj_iso.Route.Alternatives alternatives => Gen.iso19111.alternatives.Alternatives.len (α := α) alternatives | Gen.proj_iso.Route.Single _ => (0 : Int)

@[nospecialize] def Gen.proj_iso.IsoPipeline.chosen' {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  self.chosen

@[nospecialize] def Gen.proj_iso.IsoPipeline.degree_output {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (way : Gen.proj.Direction) : Bool :=
  match way with | Gen.proj.Direction.Forward => self.target.geographic | Gen.proj.Direction.Inverse => self.source.geographic

@[nospecialize] def Gen.proj_iso.IsoPipeline.added_years {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Option (String × String)) := do
  let t'1 ← self.times
  let (source, target) := t'1.normalized
  let t'2 ← source
  let t'3 ← target
  some ((Gen.proj_iso.format_year (α := α)) t'2, (Gen.proj_iso.format_year (α := α)) t'3)

@[nospecialize] def Gen.proj_iso.IsoPipeline.is_switched {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : Bool :=
  (Gen.proj_iso.is_switched (α := α)) self.source self.target

@[nospecialize] def Gen.proj_iso.IsoPipeline.definition_text {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (order : Gen.proj_iso.AxisOrder) : (Except Gen.proj.ProjError String) := do
  let mut t'1 : (String × (Gen.iso19111.model.CoordinateOperation α)) := default
  match (Gen.proj_iso.IsoPipeline.current_item (α := α) self, self.reported) with
  | (some item, _) =>
    let t'2 ← Rs.okOr item.definition Gen.proj.ProjError.Definition
    let definition := t'2
    t'1 := (definition, item.iso)
  | (none, some reported) =>
    t'1 := (reported.definition, reported.operation)
  | (none, none) =>
    return (Gen.proj_iso.DEFERRED_TEXT (α := α) : String)
  let (reported, operation) := t'1
  let (undated, years) := (Gen.proj_iso.without_epoch_steps (α := α)) reported
  let visualized := (Gen.proj_iso.visualization_definition (α := α)) undated self.source self.target
  let authority := fun (_ : Unit) => (Gen.proj_iso.with_authority_swaps (α := α)) visualized self.source self.target
  let finish := fun (text : String) => Except.mapError (fun (_ : Gen.proj.ProjError) => Gen.proj.ProjError.Definition) ((Gen.proj_info.parameters_of_operation (α := α)) text)
  let dated := fun (text : String) (years'3 : (Option (String × String))) => match years'3 with | some (first, last) => (Gen.proj_iso.with_epoch_steps (α := α)) text (first, last) | none => text
  let heights := fun (text : String) => (Gen.proj_iso.with_height_axes (α := α)) text self.source self.target
  if order = Gen.proj_iso.AxisOrder.Authority then
    let t'4 ← finish (authority ())
    return heights (dated t'4 years)
  if ((years.isSome = true) ∧ ((Gen.proj_iso.IsoPipeline.is_switched (α := α) self) = true)) ∧ (¬ (((Gen.proj_iso.is_step_list (α := α)) operation) = true)) then
    let t'5 ← finish (authority ())
    let inner := dated t'5 years
    return heights (dated ((Gen.proj_iso.with_authority_swaps (α := α)) inner self.source self.target) years)
  let t'6 ← finish visualized
  return heights (dated t'6 (years.or (Gen.proj_iso.IsoPipeline.added_years (α := α) self)))

@[nospecialize] def Gen.proj_iso.IsoPipeline.reported_definition {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Except Gen.proj.ProjError String) :=
  Gen.proj_iso.IsoPipeline.definition_text (α := α) self Gen.proj_iso.AxisOrder.Normalized

@[nospecialize] def Gen.proj_iso.IsoPipeline.authority_definition {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Except Gen.proj.ProjError String) :=
  Gen.proj_iso.IsoPipeline.definition_text (α := α) self Gen.proj_iso.AxisOrder.Authority

@[nospecialize] def Gen.proj_iso.IsoPipeline.description {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : String := Id.run do
  match Gen.proj_iso.IsoPipeline.current_item (α := α) self with
  | some item =>
    return item.name
  | _ =>
    pure ()
  match (self.route, self.reported) with
  | (Gen.proj_iso.Route.Single _, _) =>
    return Gen.iso19111.model.CoordinateOperation.name (α := α) self.chosen
  | (Gen.proj_iso.Route.Alternatives _, some reported) =>
    return Gen.iso19111.model.CoordinateOperation.name (α := α) reported.operation
  | (Gen.proj_iso.Route.Alternatives _, none) =>
    return (Gen.proj_iso.DEFERRED_TEXT (α := α) : String)

@[nospecialize] def Gen.proj_iso.IsoPipeline.is_equivalent_to {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) (other : (Gen.proj_iso.IsoPipeline α)) : Bool :=
  match (self.route, other.route) with | (Gen.proj_iso.Route.Alternatives a, Gen.proj_iso.Route.Alternatives b) => Gen.iso19111.alternatives.Alternatives.is_equivalent_to (α := α) a b | (Gen.proj_iso.Route.Single _, Gen.proj_iso.Route.Single _) => (let text := fun (pair : (Gen.proj_iso.IsoPipeline α)) => Option.map (fun (it : (Gen.proj_iso.Reported α)) => it.definition) pair.reported; decide ((text self) = (text other))) | _ => false

@[nospecialize] def Gen.proj_iso.IsoPipeline.is_alternatives {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : Bool :=
  match self.route with | Gen.proj_iso.Route.Alternatives _ => true | _ => false

@[nospecialize] def Gen.proj_iso.IsoPipeline.operation_name {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Option String) :=
  match self.route with | Gen.proj_iso.Route.Single _ => some (Gen.iso19111.model.CoordinateOperation.name (α := α) self.chosen) | Gen.proj_iso.Route.Alternatives _ => none

@[nospecialize] def Gen.proj_iso.IsoPipeline.normalized_description {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : String :=
  (let description := Gen.proj_iso.IsoPipeline.description (α := α) self; if ((Gen.proj_iso.IsoPipeline.is_switched (α := α) self) = true) ∧ (description ≠ (Gen.proj_iso.DEFERRED_TEXT (α := α) : String)) then (description ++ (Gen.iso19111.normalize.NORMALIZED_SUFFIX (α := α) : String)) else description)

@[nospecialize] def Gen.proj_iso.IsoPipeline.axis_swaps {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Bool × Bool) :=
  (decide (self.source.lead = Gen.proj_iso.Lead.LatOrNorthing), decide (self.target.lead = Gen.proj_iso.Lead.LatOrNorthing))

@[nospecialize] def Gen.proj_iso.IsoPipeline.single_operation {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  match self.route with | Gen.proj_iso.Route.Single _ => some self.chosen | Gen.proj_iso.Route.Alternatives _ => none

@[nospecialize] def Gen.proj_iso.IsoPipeline.source_crs {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.model.CoordinateOperation.source_crs (α := α) self.chosen

@[nospecialize] def Gen.proj_iso.IsoPipeline.target_crs {α : Type} [Num α] (self : (Gen.proj_iso.IsoPipeline α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.model.CoordinateOperation.target_crs (α := α) self.chosen

end ProjModel
