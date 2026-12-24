-- Written by formal/extract from src/iso19111/pipeline.rs. Do not edit.
import ProjModel.Base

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

def PipelineFormatter.grid_is_inverse {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (name : String) : Bool :=
  self.grid_names.any (fun ((original, _, inverse) : (String × String × Bool)) => (decide (original = name)) && inverse)

def PipelineFormatter.grid_steps' {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Bool :=
  self.grid_steps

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

def PipelineFormatter.set_optimize_units {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with optimize_units := true } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

def PipelineFormatter.start_inversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with inversions := self.inversions.push (Int.ofNat self.steps.size) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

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

inductive ProjStringLayout where
  | Single
  | Multi (indentation_width : Int) (max_line_length : Int)
deriving Inhabited, Repr, DecidableEq

def ProjStringLayout.from_ProjLines {α : Type} [Num α] (lines : Gen.iso19111.pipeline.ProjLines) : Gen.iso19111.pipeline.ProjStringLayout :=
  match lines with | Gen.iso19111.pipeline.ProjLines.Single => Gen.iso19111.pipeline.ProjStringLayout.Single | Gen.iso19111.pipeline.ProjLines.Multi => Gen.iso19111.pipeline.ProjStringLayout.Multi (2 : Int) (80 : Int)

def back_up {α : Type} [Num α] (position : Int) : Int :=
  Rs.imax (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (position - (1 : Int)))) (1 : Int)

def epoch_then_omit_fwd {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((decide ((Int.ofNat p.params.size) = (1 : Int))) && (decide ((Int.ofNat c.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx c.params (1 : Int)) "omit_fwd" "")) && (decide ((Rs.idx p.params (0 : Int)).value = (Rs.idx c.params (0 : Int)).value))

def identity_unitconvert {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) : Bool :=
  ((((decide (step.name = "unitconvert")) && (decide ((Int.ofNat step.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (0 : Int)) "xy_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (1 : Int)) "xy_out")) && (decide ((Rs.idx step.params (0 : Int)).value = (Rs.idx step.params (1 : Int)).value))

def is_order {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) (order : String) : Bool :=
  ((decide (step.name = "axisswap")) && (decide ((Int.ofNat step.params.size) = (1 : Int)))) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx step.params (0 : Int)) "order" order)

def new_step {α : Type} [Num α] (name : String) : Gen.iso19111.pipeline.Step :=
  ({ name := name, inverted := false, params := #[] } : Gen.iso19111.pipeline.Step)

def omit_inv_then_epoch {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((decide ((Int.ofNat p.params.size) = (2 : Int))) && (decide ((Int.ofNat c.params.size) = (1 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx p.params (1 : Int)) "omit_inv" "")) && (decide ((Rs.idx p.params (0 : Int)).value = (Rs.idx c.params (0 : Int)).value))

def one_param_only {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) : Bool :=
  decide ((Int.ofNat step.params.size) = (1 : Int))

def one_param_same_key {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  ((decide ((Int.ofNat p.params.size) = (1 : Int))) && (decide ((Int.ofNat c.params.size) = (1 : Int)))) && (decide ((Rs.idx p.params (0 : Int)).key = (Rs.idx c.params (0 : Int)).key))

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

def zero_helmert {α : Type} [Num α] (params : (Array Gen.iso19111.pipeline.Param)) : Bool := Id.run do
  let count := Int.ofNat params.size
  if (count ≠ (3 : Int)) ∧ (count ≠ (8 : Int)) then
    return false
  return (((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (0 : Int)) "x" "0") && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (1 : Int)) "y" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (2 : Int)) "z" "0")) && ((decide (count = (3 : Int))) || (((((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (3 : Int)) "rx" "0") && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (4 : Int)) "ry" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (5 : Int)) "rz" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (6 : Int)) "s" "0")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (7 : Int)) "convention")))

end Gen.iso19111.pipeline

end ProjModel
