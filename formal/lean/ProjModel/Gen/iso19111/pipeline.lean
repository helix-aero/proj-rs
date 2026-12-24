-- Written by formal/extract from src/iso19111/pipeline.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.pipeline

structure Param where
  key : String
  value : String
deriving Inhabited, Repr, DecidableEq

def Param.is {α : Type} [Num α] (self : Gen.iso19111.pipeline.Param) (key : String) (value : String) : Bool :=
  (decide (self.key = key)) && (decide (self.value = value))

def Param.keyed {α : Type} [Num α] (self : Gen.iso19111.pipeline.Param) (key : String) : Bool :=
  decide (self.key = key)

structure Step where
  name : String
  inverted : Bool
  params : (Array Gen.iso19111.pipeline.Param)
deriving Inhabited, Repr, DecidableEq

structure Pipeline where
  steps : (Array Gen.iso19111.pipeline.Step)
deriving Inhabited, Repr, DecidableEq

inductive TmercExport where
  | Exact
  | Approximate
deriving Inhabited, Repr, DecidableEq
def TmercExport.toIdx : TmercExport → Int
  | .Exact => 0
  | .Approximate => 1

structure PipelineFormatter where
  steps : (Array Gen.iso19111.pipeline.Step)
  globals : (Array Gen.iso19111.pipeline.Param)
  inversions : (Array Int)
  optimize_units : Bool
  grid_names : (Array (String × String × Bool))
  grid_steps : Bool
  omit_z_unit_depth : Int
  omit_horizontal_depth : Int
  tmerc : Gen.iso19111.pipeline.TmercExport
deriving Inhabited, Repr, DecidableEq

def PipelineFormatter.add_step {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (name : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with steps := self.steps.push ({ name := name, inverted := false, params := #[] } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.push_param {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (key : String) (value : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  if self.steps.isEmpty = true then
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) self ""
    self := t'2
  let t'4 := Int.ofNat self.steps.size - 1
  if 0 ≤ t'4 ∧ t'4 < Int.ofNat self.steps.size then
    let t'7 := t'4
    self := ({ self with steps := Rs.setIdx self.steps t'7 ({ (Rs.idx self.steps t'7) with params := (Rs.idx self.steps t'7).params.push ({ key := key, value := value } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.add_flag {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (key : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.push_param (α := α) self key ""
  self := t'2
  return self

def PipelineFormatter.add_param {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (key : String) (value : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.push_param (α := α) self key value
  self := t'2
  return self

def identity_unitconvert {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) : Bool :=
  ((((decide (step.name = "unitconvert")) && (decide ((Int.ofNat step.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (0 : Int)) "xy_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (1 : Int)) "xy_out")) && (decide ((Rs.idx step.params (0 : Int)).value = (Rs.idx step.params (1 : Int)).value))

def zero_helmert {α : Type} [Num α] (params : (Array Gen.iso19111.pipeline.Param)) : Bool := Id.run do
  let count := Int.ofNat params.size
  if (count ≠ (3 : Int)) ∧ (count ≠ (8 : Int)) then
    return false
  return (((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (0 : Int)) "x" "0") && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (1 : Int)) "y" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (2 : Int)) "z" "0")) && ((decide (count = (3 : Int))) || (((((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (3 : Int)) "rx" "0") && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (4 : Int)) "ry" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (5 : Int)) "rz" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (6 : Int)) "s" "0")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (7 : Int)) "convention")))

def PipelineFormatter.drop_noops {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat self.steps.size)) then break
    let len := Int.ofNat self.steps.size
    let step := Rs.idx self.steps index
    let remove := (((decide (step.name = "helmert")) && ((Gen.iso19111.pipeline.zero_helmert (α := α)) step.params)) || (self.optimize_units && ((Gen.iso19111.pipeline.identity_unitconvert (α := α)) step))) || ((decide (step.name = "noop")) && (decide (len > (1 : Int))))
    if remove = true then
      let t'1 := index
      let t'2 := Rs.idx self.steps t'1
      self := ({ self with steps := self.steps.eraseIdxIfInBounds t'1.toNat } : Gen.iso19111.pipeline.PipelineFormatter)
      continue
    let t'5 := index
    if ((Rs.idx self.steps t'5).inverted = true) ∧ ((Rs.idx self.steps t'5).name = "push") then
      self := ({ self with steps := Rs.setIdx self.steps t'5 ({ (Rs.idx self.steps t'5) with name := "pop" } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
      self := ({ self with steps := Rs.setIdx self.steps t'5 ({ (Rs.idx self.steps t'5) with inverted := false } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
    else
      if ((Rs.idx self.steps t'5).inverted = true) ∧ ((Rs.idx self.steps t'5).name = "pop") then
        self := ({ self with steps := Rs.setIdx self.steps t'5 ({ (Rs.idx self.steps t'5) with name := "push" } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
        self := ({ self with steps := Rs.setIdx self.steps t'5 ({ (Rs.idx self.steps t'5) with inverted := false } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
    index := index + (1 : Int)
  return self

def PipelineFormatter.grid_is_inverse {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (name : String) : Bool :=
  self.grid_names.any (fun ((original, _, inverse) : (String × String × Bool)) => (decide (original = name)) && inverse)

def PipelineFormatter.grid_name {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (name : String) : String :=
  (Option.map (fun ((_, proj, _) : (String × String × Bool)) => proj) (self.grid_names.find? (fun ((original, _, _) : (String × String × Bool)) => decide (original = name)))).getD name

def PipelineFormatter.grid_steps' {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Bool :=
  self.grid_steps

def PipelineFormatter.invert_last_step {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'2 := Int.ofNat self.steps.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.steps.size then
    let t'5 := t'2
    self := ({ self with steps := Rs.setIdx self.steps t'5 ({ (Rs.idx self.steps t'5) with inverted := true } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.mark_approx {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (step : Gen.iso19111.pipeline.Step) : Gen.iso19111.pipeline.Step := Id.run do
  let mut step := step
  let is_tmerc := match step.name with | "tmerc" | "utm" => true | _ => false
  if (is_tmerc = true) ∧ (¬ ((step.params.any (fun (param : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) param "approx")) = true)) then
    step := ({ step with params := Rs.slice step.params 0 (0 : Int) ++ #[({ key := "approx", value := "" } : Gen.iso19111.pipeline.Param)] ++ Rs.slice step.params (0 : Int) (Int.ofNat step.params.size) } : Gen.iso19111.pipeline.Step)
  return step

def PipelineFormatter.omits_horizontal_in_vertical {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Bool :=
  decide (self.omit_horizontal_depth > (0 : Int))

def PipelineFormatter.omits_z_unit_conversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Bool :=
  decide (self.omit_z_unit_depth > (0 : Int))

def PipelineFormatter.pop_omit_horizontal_in_vertical {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_horizontal_depth := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.omit_horizontal_depth - (1 : Int))) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.pop_omit_z_unit_conversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_z_unit_depth := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.omit_z_unit_depth - (1 : Int))) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.push_omit_horizontal_in_vertical {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_horizontal_depth := self.omit_horizontal_depth + (1 : Int) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.push_omit_z_unit_conversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_z_unit_depth := self.omit_z_unit_depth + (1 : Int) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

inductive ProjStringLayout where
  | Single
  | Multi (indentation_width : Int) (max_line_length : Int)
deriving Inhabited, Repr, DecidableEq

def PipelineFormatter.render {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (layout : Gen.iso19111.pipeline.ProjStringLayout) : String := Id.run do
  let (multi, indentation, max_line_length) := match layout with | Gen.iso19111.pipeline.ProjStringLayout.Single => (false, (0 : Int), ((2 ^ 64 - 1) : Int)) | Gen.iso19111.pipeline.ProjStringLayout.Multi indentation_width max_line_length => (true, indentation_width, max_line_length)
  let mut result : String := ""
  let mut indent := (0 : Int)
  if (((Int.ofNat self.steps.size) > (1 : Int)) ∨ (((Option.map (fun (step : Gen.iso19111.pipeline.Step) => step.inverted) (Rs.getO self.steps 0)).getD false) = true)) ∨ (¬ (self.globals.isEmpty = true)) then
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

def PipelineFormatter.set_optimize_units {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with optimize_units := true } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.start_inversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with inversions := self.inversions.push (Int.ofNat self.steps.size) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.with_grid_names {α : Type} [Num α] (grid_names : (Array (String × String × Bool))) : Gen.iso19111.pipeline.PipelineFormatter :=
  ({ (default : Gen.iso19111.pipeline.PipelineFormatter) with grid_names := grid_names } : Gen.iso19111.pipeline.PipelineFormatter)

def PipelineFormatter.with_grid_steps {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with grid_steps := true } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.with_tmerc {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (tmerc : Gen.iso19111.pipeline.TmercExport) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with tmerc := tmerc } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

inductive ProjLines where
  | Multi
  | Single
deriving Inhabited, Repr, DecidableEq
def ProjLines.toIdx : ProjLines → Int
  | .Multi => 0
  | .Single => 1

def ProjStringLayout.from_ProjLines {α : Type} [Num α] (lines : Gen.iso19111.pipeline.ProjLines) : Gen.iso19111.pipeline.ProjStringLayout :=
  match lines with | Gen.iso19111.pipeline.ProjLines.Single => Gen.iso19111.pipeline.ProjStringLayout.Single | Gen.iso19111.pipeline.ProjLines.Multi => Gen.iso19111.pipeline.ProjStringLayout.Multi (2 : Int) (80 : Int)

def back_up {α : Type} [Num α] (position : Int) : Int :=
  Rs.imax (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (position - (1 : Int)))) (1 : Int)

def epoch_then_omit_fwd {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((decide ((Int.ofNat p.params.size) = (1 : Int))) && (decide ((Int.ofNat c.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx c.params (1 : Int)) "omit_fwd" "")) && (decide ((Rs.idx p.params (0 : Int)).value = (Rs.idx c.params (0 : Int)).value))

def flag {α : Type} [Num α] (key : String) : Gen.iso19111.pipeline.Param :=
  ({ key := key, value := "" } : Gen.iso19111.pipeline.Param)

def value_of {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) (key : String) : (Option α) :=
  (step.params.find? (fun (param : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) param key)).bind (fun (param : Gen.iso19111.pipeline.Param) => (Rs.parseF param.value : Except Unit α).toOption)

def helmert_sum {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : (Option (Array α)) := do
  let sign_p := if p.inverted = true then (-1.0 : α) else (1.0 : α)
  let sign_c := if c.inverted = true then (-1.0 : α) else (1.0 : α)
  let mut sum := Array.replicate (Int.toNat (3 : Int)) (0.0 : α)
  for (slot, key) in #["x", "y", "z"].mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.iso19111.pipeline.value_of (α := α)) p key
    let left := t'1
    let t'2 ← (Gen.iso19111.pipeline.value_of (α := α)) c key
    let right := t'2
    sum := Rs.setIdx sum slot ((sign_p * left) + (sign_c * right))
  some sum

def is_order {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) (order : String) : Bool :=
  ((decide (step.name = "axisswap")) && (decide ((Int.ofNat step.params.size) = (1 : Int)))) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx step.params (0 : Int)) "order" order)

def merge_into_cur {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (prev : Int) (merged : (Array Gen.iso19111.pipeline.Param)) : (Int × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  steps := Rs.setIdx steps (prev + (1 : Int)) ({ (Rs.idx steps (prev + (1 : Int))) with params := merged } : Gen.iso19111.pipeline.Step)
  let t'1 := prev
  let t'2 := Rs.idx steps t'1
  steps := steps.eraseIdxIfInBounds t'1.toNat
  return ((Gen.iso19111.pipeline.back_up (α := α)) prev, steps)

def new_step {α : Type} [Num α] (name : String) : Gen.iso19111.pipeline.Step :=
  ({ name := name, inverted := false, params := #[] } : Gen.iso19111.pipeline.Step)

def omit_inv_then_epoch {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((decide ((Int.ofNat p.params.size) = (2 : Int))) && (decide ((Int.ofNat c.params.size) = (1 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx p.params (1 : Int)) "omit_inv" "")) && (decide ((Rs.idx p.params (0 : Int)).value = (Rs.idx c.params (0 : Int)).value))

def one_param_only {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) : Bool :=
  decide ((Int.ofNat step.params.size) = (1 : Int))

def one_param_same_key {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  ((decide ((Int.ofNat p.params.size) = (1 : Int))) && (decide ((Int.ofNat c.params.size) = (1 : Int)))) && (decide ((Rs.idx p.params (0 : Int)).key = (Rs.idx c.params (0 : Int)).key))

def pattern_step {α : Type} [Num α] (name : String) (flags : (Array String)) : Gen.iso19111.pipeline.Step :=
  ({ name := name, inverted := false, params := flags.map (fun (key : String) => (Gen.iso19111.pipeline.flag (α := α)) key) } : Gen.iso19111.pipeline.Step)

def split_param {α : Type} [Num α] (token : String) : Gen.iso19111.pipeline.Param :=
  (let (key, value) := (Rs.splitOnce token (Rs.pChar '=')).getD (token, ""); ({ key := key, value := value } : Gen.iso19111.pipeline.Param))

def push_param {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (token : String) : (Array Gen.iso19111.pipeline.Step) := Id.run do
  let mut steps := steps
  let t'2 := Int.ofNat steps.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat steps.size then
    let t'5 := t'2
    steps := Rs.setIdx steps t'5 ({ (Rs.idx steps t'5) with params := (Rs.idx steps t'5).params.push ((Gen.iso19111.pipeline.split_param (α := α)) token) } : Gen.iso19111.pipeline.Step)
  return steps

def rewrite_grid_push_pop {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : (Bool × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let (.some prev, .some next) := (Rs.checkedI 0 (2 ^ 64 - 1) (cur - (1 : Int)), Rs.getO steps (cur + (1 : Int)))
    | return (false, steps)
  let p := Rs.idx steps prev
  if ((((((p.name ≠ "hgridshift") ∨ ((Int.ofNat p.params.size) ≠ (1 : Int))) ∨ ((Rs.idx steps cur).name ≠ "vgridshift")) ∨ (next.name ≠ "hgridshift")) ∨ (next.inverted = p.inverted)) ∨ ((Int.ofNat next.params.size) ≠ (1 : Int))) ∨ ((Rs.idx next.params (0 : Int)) ≠ (Rs.idx p.params (0 : Int))) then
    return (false, steps)
  let next := cur + (1 : Int)
  steps := Rs.setIdx steps prev ({ (Rs.idx steps prev) with params := (Rs.idx steps prev).params.push ((Gen.iso19111.pipeline.flag (α := α)) "omit_inv") } : Gen.iso19111.pipeline.Step)
  steps := Rs.setIdx steps next ({ (Rs.idx steps next) with params := (Rs.idx steps next).params.push ((Gen.iso19111.pipeline.flag (α := α)) "omit_fwd") } : Gen.iso19111.pipeline.Step)
  steps := Rs.slice steps 0 (next + (1 : Int)) ++ #[((Gen.iso19111.pipeline.pattern_step (α := α)) "pop" #["v_1", "v_2"])] ++ Rs.slice steps (next + (1 : Int)) (Int.ofNat steps.size)
  steps := Rs.slice steps 0 prev ++ #[((Gen.iso19111.pipeline.pattern_step (α := α)) "push" #["v_1", "v_2"])] ++ Rs.slice steps prev (Int.ofNat steps.size)
  return (true, steps)

def rewrite_krovak_swu {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : (Bool × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let prev := cur - (1 : Int)
  let (p, c) := (Rs.idx steps prev, Rs.idx steps cur)
  if (p.inverted = c.inverted) ∨ (p.name ≠ c.name) then
    return (false, steps)
  let mut t'1 : (Gen.iso19111.pipeline.Step × Gen.iso19111.pipeline.Step) := default
  if (Int.ofNat p.params.size) = ((Int.ofNat c.params.size) + (1 : Int)) then
    t'1 := (p, c)
  else
    if (Int.ofNat c.params.size) = ((Int.ofNat p.params.size) + (1 : Int)) then
      t'1 := (c, p)
    else
      return (false, steps)
  let (sw, en) := t'1
  let leading_swu := (Option.map (fun (param : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.is (α := α) param "axis" "swu") (Rs.getO sw.params 0)).getD false
  if (¬ (leading_swu = true)) ∨ (((en.params.zip (Rs.slice sw.params (1 : Int) (Int.ofNat sw.params.size))).any (fun ((a, b) : (Gen.iso19111.pipeline.Param × Gen.iso19111.pipeline.Param)) => decide (a ≠ b))) = true) then
    return (false, steps)
  steps := Rs.setIdx steps cur ({ name := "axisswap", inverted := false, params := #[({ key := "order", value := "-2,-1" } : Gen.iso19111.pipeline.Param)] } : Gen.iso19111.pipeline.Step)
  let t'2 := prev
  let t'3 := Rs.idx steps t'2
  steps := steps.eraseIdxIfInBounds t'2.toNat
  return (true, steps)

def rotations_cancel_opposite_direction {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  p.params.all (fun (param : Gen.iso19111.pipeline.Param) => (let other := (Option.map (fun (other : Gen.iso19111.pipeline.Param) => other.value) (c.params.find? (fun (other : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) other param.key))).getD ""; match param.key with | "convention" => decide (param.value ≠ other) | "rx" | "ry" | "rz" | "drx" | "dry" | "drz" => decide ((match (Rs.parseF param.value : Except Unit α).toOption, (Option.map (fun (v : α) => -v) (Rs.parseF other : Except Unit α).toOption) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true) | _ => decide (param.value = other)))

def rotations_cancel_same_direction {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  p.params.all (fun (param : Gen.iso19111.pipeline.Param) => (let other := (Option.map (fun (other : Gen.iso19111.pipeline.Param) => other.value) (c.params.find? (fun (other : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) other param.key))).getD ""; if (match param.key with | "convention" | "t_epoch" | "t_obs" => true | _ => false) = true then (decide (param.value = other)) else (decide ((match (Rs.parseF param.value : Except Unit α).toOption, (Option.map (fun (v : α) => -v) (Rs.parseF other : Except Unit α).toOption) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true))))

def same_keys {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (decide ((Int.ofNat p.params.size) = (Int.ofNat c.params.size))) && (p.params.all (fun (param : Gen.iso19111.pipeline.Param) => c.params.any (fun (other : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) other param.key)))

def same_params {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (decide ((Int.ofNat p.params.size) = (Int.ofNat c.params.size))) && ((p.params.zip c.params).all (fun ((left, right) : (Gen.iso19111.pipeline.Param × Gen.iso19111.pipeline.Param)) => decide (left = right)))

def unitconvert_xyz_keys {α : Type} [Num α] (params : (Array Gen.iso19111.pipeline.Param)) : Bool :=
  (((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (0 : Int)) "xy_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (1 : Int)) "z_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (2 : Int)) "xy_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (3 : Int)) "z_out")

def xy_pair_cancels {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) (in_key : String) (out_key : String) : Bool :=
  (((((((decide ((Int.ofNat p.params.size) = (2 : Int))) && (decide ((Int.ofNat c.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) in_key)) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) in_key)) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (1 : Int)) out_key)) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (1 : Int)) out_key)) && (decide ((Rs.idx c.params (0 : Int)).value = (Rs.idx p.params (1 : Int)).value))) && (decide ((Rs.idx c.params (1 : Int)).value = (Rs.idx p.params (0 : Int)).value))

def xyz_pair_cancels {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((((((((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "xy_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "xy_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (1 : Int)) "z_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (1 : Int)) "z_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (2 : Int)) "xy_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (2 : Int)) "xy_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (3 : Int)) "z_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (3 : Int)) "z_out")) && (decide ((Rs.idx c.params (0 : Int)).value = (Rs.idx p.params (2 : Int)).value))) && (decide ((Rs.idx c.params (1 : Int)).value = (Rs.idx p.params (3 : Int)).value))) && (decide ((Rs.idx c.params (2 : Int)).value = (Rs.idx p.params (0 : Int)).value))) && (decide ((Rs.idx c.params (3 : Int)).value = (Rs.idx p.params (1 : Int)).value))

end Gen.iso19111.pipeline

end ProjModel
