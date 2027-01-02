-- Written by formal/extract from src/iso19111/pipeline.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.pipeline.g15 {α : Type} [Num α] (value : α) : String :=
  (let text := (Gen.iso19111.wkt.format_g (α := α)) value (15 : Int); if (Rs.contains text (Rs.pStr "9999999999")) = true then ((Gen.iso19111.wkt.format_g (α := α)) value (14 : Int)) else text)

@[nospecialize] def Gen.iso19111.pipeline.adjacent_rule {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : ((Option Int) × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let prev := cur - (1 : Int)
  let len := Int.ofNat steps.size
  let is_last := decide ((cur + (1 : Int)) = len)
  if (((¬ (is_last = true)) ∧ ((Rs.idx steps cur).name = "longlat")) ∧ ((Int.ofNat (Rs.idx steps cur).params.size) = (1 : Int))) ∧ ((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx (Rs.idx steps cur).params (0 : Int)) "ellps") = true) then
    let t'1 := cur
    let t'2 := Rs.idx steps t'1
    steps := steps.eraseIdxIfInBounds t'1.toNat
    return (some cur, steps)
  let (t'3, t'4) := Gen.iso19111.pipeline.unitconvert_rewrite (α := α) steps cur
  steps := t'4
  match t'3 with
  | some next =>
    return (some next, steps)
  | _ =>
    pure ()
  let (p, c) := (Rs.idx steps prev, Rs.idx steps cur)
  let plain := (!p.inverted) && (!c.inverted)
  if (((c.name = "pop") ∧ (p.name = "push")) ∧ (plain = true)) ∧ (((Gen.iso19111.pipeline.one_param_same_key (α := α)) p c) = true) then
    let (t'5, t'6) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'6
    return (some t'5, steps)
  if (((c.name = "push") ∧ (p.name = "pop")) ∧ (plain = true)) ∧ (((Gen.iso19111.pipeline.one_param_same_key (α := α)) p c) = true) then
    let (t'7, t'8) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'8
    return (some t'7, steps)
  if ((((¬ (is_last = true)) ∧ (p.name = "unitconvert")) ∧ (c.name = "axisswap")) ∧ (((Gen.iso19111.pipeline.is_order (α := α)) c "2,1") = true)) ∧ ((Rs.idx steps (cur + (1 : Int))).name = "unitconvert") then
    steps := Rs.setIdx (Rs.setIdx steps prev (Rs.idx steps cur)) cur (Rs.idx steps prev)
    return (some (cur + (1 : Int)), steps)
  if (((c.name = "axisswap") ∧ (p.name = "axisswap")) ∧ ((Int.ofNat c.params.size) = (1 : Int))) ∧ ((Int.ofNat p.params.size) = (1 : Int)) then
    let (pp, cp) := (Rs.idx p.params (0 : Int), Rs.idx c.params (0 : Int))
    if ((Gen.iso19111.pipeline.Param.is (α := α) pp "order" "2,1") = true) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) cp "order" "2,1") = true) then
      let (t'9, t'10) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
      steps := t'10
      return (some t'9, steps)
    if (((¬ (p.inverted = true)) ∧ (¬ (c.inverted = true))) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) pp "order" "2,-1") = true)) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) cp "order" "-2,1") = true) then
      let (t'11, t'12) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
      steps := t'12
      return (some t'11, steps)
    if (((¬ (p.inverted = true)) ∧ (¬ (c.inverted = true))) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) pp "order" "2,-1") = true)) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) cp "order" "1,-2") = true) then
      steps := Rs.setIdx steps prev ({ (Rs.idx steps prev) with inverted := false } : Gen.iso19111.pipeline.Step)
      steps := Rs.setIdx steps prev ({ (Rs.idx steps prev) with params := Rs.setIdx (Rs.idx steps prev).params (0 : Int) ({ (Rs.idx (Rs.idx steps prev).params (0 : Int)) with value := "2,1" } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
      let t'13 := cur
      let t'14 := Rs.idx steps t'13
      steps := steps.eraseIdxIfInBounds t'13.toNat
      return (some cur, steps)
    let fold_to_1_minus_2 := (((Gen.iso19111.pipeline.Param.is (α := α) pp "order" "2,1") && (!c.inverted)) && (Gen.iso19111.pipeline.Param.is (α := α) cp "order" "2,-1")) || (((Gen.iso19111.pipeline.Param.is (α := α) pp "order" "-2,1") && (!p.inverted)) && (Gen.iso19111.pipeline.Param.is (α := α) cp "order" "2,1"))
    if fold_to_1_minus_2 = true then
      steps := Rs.setIdx steps prev ({ (Rs.idx steps prev) with inverted := false } : Gen.iso19111.pipeline.Step)
      steps := Rs.setIdx steps prev ({ (Rs.idx steps prev) with params := Rs.setIdx (Rs.idx steps prev).params (0 : Int) ({ (Rs.idx (Rs.idx steps prev).params (0 : Int)) with value := "1,-2" } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
      let t'15 := cur
      let t'16 := Rs.idx steps t'15
      steps := steps.eraseIdxIfInBounds t'15.toNat
      return (some cur, steps)
  if (((((((¬ (is_last = true)) ∧ (p.name = "axisswap")) ∧ ((Int.ofNat p.params.size) = (1 : Int))) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx p.params (0 : Int)) "order" "2,1") = true)) ∧ (c.name = "unitconvert")) ∧ ((Rs.idx steps (cur + (1 : Int))).name = "axisswap")) ∧ ((Int.ofNat (Rs.idx steps (cur + (1 : Int))).params.size) = (1 : Int))) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx (Rs.idx steps (cur + (1 : Int))).params (0 : Int)) "order" "2,1") = true) then
    let t'17 := cur + (1 : Int)
    let t'18 := Rs.idx steps t'17
    steps := steps.eraseIdxIfInBounds t'17.toNat
    let t'19 := prev
    let t'20 := Rs.idx steps t'19
    steps := steps.eraseIdxIfInBounds t'19.toNat
    return (some ((Gen.iso19111.pipeline.back_up (α := α)) prev), steps)
  if (((plain = true) ∧ (p.name = "set")) ∧ (c.name = "set")) ∧ (((Gen.iso19111.pipeline.epoch_then_omit_fwd (α := α)) p c) = true) then
    let t'21 := cur
    let t'22 := Rs.idx steps t'21
    steps := steps.eraseIdxIfInBounds t'21.toNat
    return (some cur, steps)
  if (((plain = true) ∧ (p.name = "set")) ∧ (c.name = "set")) ∧ (((Gen.iso19111.pipeline.omit_inv_then_epoch (α := α)) p c) = true) then
    let t'23 := prev
    let t'24 := Rs.idx steps t'23
    steps := steps.eraseIdxIfInBounds t'23.toNat
    return (some (Rs.imax prev (1 : Int)), steps)
  if (((((p.name = "cart") ∧ (c.name = "cart")) ∧ (c.inverted ≠ p.inverted)) ∧ (((Gen.iso19111.pipeline.one_param_only (α := α)) p) = true)) ∧ (((Gen.iso19111.pipeline.one_param_only (α := α)) c) = true)) ∧ ((((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx c.params (0 : Int)) "ellps" "WGS84") = true) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx p.params (0 : Int)) "ellps" "GRS80") = true)) ∨ (((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx c.params (0 : Int)) "ellps" "GRS80") = true) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx p.params (0 : Int)) "ellps" "WGS84") = true))) then
    let (t'25, t'26) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'26
    return (some t'25, steps)
  if (((p.name = "helmert") ∧ (c.name = "helmert")) ∧ ((Int.ofNat p.params.size) = (3 : Int))) ∧ ((Int.ofNat c.params.size) = (3 : Int)) then
    match (Gen.iso19111.pipeline.helmert_sum (α := α)) p c with
    | some sum =>
      if (sum.size == #[(0.0 : α), (0.0 : α), (0.0 : α)].size && (sum.zip #[(0.0 : α), (0.0 : α), (0.0 : α)]).all fun x => (decide (Num.eq x.1 x.2))) = true then
        let (t'27, t'28) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
        steps := t'28
        return (some t'27, steps)
      let t'31 := prev
      let values := sum
      steps := Rs.setIdx steps t'31 ({ (Rs.idx steps t'31) with inverted := false } : Gen.iso19111.pipeline.Step)
      for (index, (key, value)) in #[("x", Rs.idx values (0 : Int)), ("y", Rs.idx values (1 : Int)), ("z", Rs.idx values (2 : Int))].mapIdx fun k x => ((k : Int), x) do
        steps := Rs.setIdx steps t'31 ({ (Rs.idx steps t'31) with params := Rs.setIdx (Rs.idx steps t'31).params index ({ key := key, value := (Gen.iso19111.pipeline.g15 (α := α)) value } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
      let t'32 := cur
      let t'33 := Rs.idx steps t'32
      steps := steps.eraseIdxIfInBounds t'32.toNat
      return (some cur, steps)
    | _ =>
      pure ()
  if ((((p.name = "helmert") ∧ (c.name = "helmert")) ∧ (c.inverted = p.inverted)) ∧ (((Gen.iso19111.pipeline.same_keys (α := α)) p c) = true)) ∧ (((Gen.iso19111.pipeline.rotations_cancel_same_direction (α := α)) p c) = true) then
    let (t'34, t'35) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'35
    return (some t'34, steps)
  if ((((p.name = "helmert") ∧ (c.name = "helmert")) ∧ (c.inverted ≠ p.inverted)) ∧ (((Gen.iso19111.pipeline.same_keys (α := α)) p c) = true)) ∧ (((Gen.iso19111.pipeline.rotations_cancel_opposite_direction (α := α)) p c) = true) then
    let (t'36, t'37) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'37
    return (some t'36, steps)
  if ((p.name = c.name) ∧ (c.inverted ≠ p.inverted)) ∧ (((Gen.iso19111.pipeline.same_params (α := α)) p c) = true) then
    let (t'38, t'39) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'39
    return (some t'38, steps)
  return (none, steps)

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.merge_adjacent {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let mut cur := (1 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (cur < (Int.ofNat self.steps.size)) then break
    let mut t'1 : Int := default
    let (t'2, t'3) := Gen.iso19111.pipeline.adjacent_rule (α := α) self.steps cur
    self := ({ self with steps := t'3 } : Gen.iso19111.pipeline.PipelineFormatter)
    match t'2 with
    | some next =>
      t'1 := next
    | none =>
      t'1 := cur + (1 : Int)
    cur := t'1
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.render {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (layout : Gen.iso19111.pipeline.ProjStringLayout) : String := Id.run do
  let (multi, indentation, max_line_length) := match layout with | Gen.iso19111.pipeline.ProjStringLayout.Single => (false, (0 : Int), ((2 ^ 64 - 1) : Int)) | Gen.iso19111.pipeline.ProjStringLayout.Multi indentation_width max_line_length => (true, Rs.imin indentation_width (Gen.iso19111.wkt.MAX_INDENTATION (α := α) : Int), max_line_length)
  let mut result : String := ""
  let mut indent := (0 : Int)
  if (((Int.ofNat self.steps.size) > (1 : Int)) ∨ (((Option.map (Gen.iso19111.pipeline.needs_pipeline (α := α)) (Rs.getO self.steps 0)).getD false) = true)) ∨ (¬ (self.globals.isEmpty = true)) then
    result := result ++ "+proj=pipeline"
    for param in self.globals do
      result := result ++ " +"
      result := result ++ param.key
      if ¬ (param.value.isEmpty = true) then
        result := result.push '='
        result := result ++ param.value
    if multi = true then
      indent := indentation
  for step in self.steps do
    let mut line := if result.isEmpty = true then "" else (if multi = true then ((Rs.repeatS " " indent) ++ "+step") else " +step")
    if step.inverted = true then
      line := line ++ " +inv"
    if ¬ (step.name.isEmpty = true) then
      if ¬ (line.isEmpty = true) then
        line := line.push ' '
      line := line ++ "+proj="
      line := line ++ step.name
    for param in step.params do
      let mut kv := "+" ++ param.key
      if ¬ (param.value.isEmpty = true) then
        kv := kv.push '='
        kv := kv ++ param.value
      if (multi = true) ∧ (((Rs.slen line) + (Rs.slen kv)) > max_line_length) then
        if ¬ (result.isEmpty = true) then
          result := result.push '\n'
        result := result ++ line
        line := Rs.repeatS " " (indent + (Rs.slen "+step "))
      else
        if ¬ (line.isEmpty = true) then
          line := line.push ' '
      line := line ++ kv
    if (multi = true) ∧ (¬ (result.isEmpty = true)) then
      result := result.push '\n'
    result := result ++ line
  if result.isEmpty = true then
    return "+proj=noop"
  else
    return result

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.finish_layout {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (layout : Gen.iso19111.pipeline.ProjStringLayout) : String := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.drop_noops (α := α) self
  self := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.normalize_inverses (α := α) self
  self := t'4
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.merge_adjacent (α := α) self
  self := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.rewrite_patterns (α := α) self
  self := t'8
  return Gen.iso19111.pipeline.PipelineFormatter.render (α := α) self layout

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.finish {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (lines : Gen.iso19111.pipeline.ProjLines) : String :=
  Gen.iso19111.pipeline.PipelineFormatter.finish_layout (α := α) self (Gen.iso19111.pipeline.ProjStringLayout.from_ProjLines (α := α) lines)

@[nospecialize] def Gen.iso19111.pipeline.inverted_string {α : Type} [Num α] (text : String) : String := Id.run do
  let mut formatter := (Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[]
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter text
  formatter := t'4
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'6
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single

@[nospecialize] def Gen.iso19111.pipeline.proj_number {α : Type} [Num α] (value : α) : String := Id.run do
  if Num.eq value (0.0 : α) then
    return "0"
  let scaled := value * (10.0 : α)
  let nearest := Num.round scaled
  let value'1 := if (Num.abs (scaled - nearest)) < (1.0e-8 : α) then (nearest / (10.0 : α)) else value
  return (Gen.iso19111.pipeline.g15 (α := α)) value'1

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.add_number {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (key : String) (value : α) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.push_param (α := α) self key ((Gen.iso19111.pipeline.proj_number (α := α)) value)
  self := t'2
  return self

@[nospecialize] def Gen.iso19111.pipeline.Pipeline.render {α : Type} [Num α] (self : Gen.iso19111.pipeline.Pipeline) (layout : Gen.iso19111.pipeline.ProjStringLayout) : String :=
  Gen.iso19111.pipeline.PipelineFormatter.finish_layout (α := α) ({ (default : Gen.iso19111.pipeline.PipelineFormatter) with steps := self.steps } : Gen.iso19111.pipeline.PipelineFormatter) layout

end ProjModel
