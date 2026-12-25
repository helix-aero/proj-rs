-- Written by formal/extract from src/iso19111/pipeline.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.pipeline.Param where
  key : String
  value : String
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.pipeline.Step where
  name : String
  inverted : Bool
  params : (Array Gen.iso19111.pipeline.Param)
deriving Inhabited, Repr, DecidableEq

inductive Gen.iso19111.pipeline.TmercExport where
  | Exact
  | Approximate
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.pipeline.TmercExport.toIdx : Gen.iso19111.pipeline.TmercExport → Int
  | .Exact => 0
  | .Approximate => 1

structure Gen.iso19111.pipeline.PipelineFormatter where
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

@[nospecialize] def Gen.iso19111.pipeline.Param.keyed {α : Type} [Num α] (self : Gen.iso19111.pipeline.Param) (key : String) : Bool :=
  decide (self.key = key)

@[nospecialize] def Gen.iso19111.pipeline.identity_unitconvert {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) : Bool :=
  ((((decide (step.name = "unitconvert")) && (decide ((Int.ofNat step.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (0 : Int)) "xy_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (1 : Int)) "xy_out")) && (decide ((Rs.idx step.params (0 : Int)).value = (Rs.idx step.params (1 : Int)).value))

@[nospecialize] def Gen.iso19111.pipeline.Param.is {α : Type} [Num α] (self : Gen.iso19111.pipeline.Param) (key : String) (value : String) : Bool :=
  (decide (self.key = key)) && (decide (self.value = value))

@[nospecialize] def Gen.iso19111.pipeline.zero_helmert {α : Type} [Num α] (params : (Array Gen.iso19111.pipeline.Param)) : Bool := Id.run do
  let count := Int.ofNat params.size
  if (count ≠ (3 : Int)) ∧ (count ≠ (8 : Int)) then
    return false
  return (((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (0 : Int)) "x" "0") && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (1 : Int)) "y" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (2 : Int)) "z" "0")) && ((decide (count = (3 : Int))) || (((((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (3 : Int)) "rx" "0") && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (4 : Int)) "ry" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (5 : Int)) "rz" "0")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx params (6 : Int)) "s" "0")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (7 : Int)) "convention")))

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.drop_noops {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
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

@[nospecialize] def Gen.iso19111.pipeline.back_up {α : Type} [Num α] (position : Int) : Int :=
  Rs.imax (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (position - (1 : Int)))) (1 : Int)

@[nospecialize] def Gen.iso19111.pipeline.delete_pair {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (prev : Int) : (Int × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let t'1 := Rs.slice steps prev ((prev + (1 : Int)) + 1)
  steps := Rs.slice steps 0 prev ++ Rs.slice steps ((prev + (1 : Int)) + 1) (Int.ofNat steps.size)
  return ((Gen.iso19111.pipeline.back_up (α := α)) prev, steps)

@[nospecialize] def Gen.iso19111.pipeline.epoch_then_omit_fwd {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((decide ((Int.ofNat p.params.size) = (1 : Int))) && (decide ((Int.ofNat c.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx c.params (1 : Int)) "omit_fwd" "")) && (decide ((Rs.idx p.params (0 : Int)).value = (Rs.idx c.params (0 : Int)).value))

@[nospecialize] def Gen.iso19111.pipeline.value_of {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) (key : String) : (Option α) :=
  (step.params.find? (fun (param : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) param key)).bind (fun (param : Gen.iso19111.pipeline.Param) => (Rs.parseF param.value : Except Unit α).toOption)

@[nospecialize] def Gen.iso19111.pipeline.helmert_sum {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : (Option (Array α)) := do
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

@[nospecialize] def Gen.iso19111.pipeline.is_order {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) (order : String) : Bool :=
  ((decide (step.name = "axisswap")) && (decide ((Int.ofNat step.params.size) = (1 : Int)))) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx step.params (0 : Int)) "order" order)

@[nospecialize] def Gen.iso19111.pipeline.omit_inv_then_epoch {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((decide ((Int.ofNat p.params.size) = (2 : Int))) && (decide ((Int.ofNat c.params.size) = (1 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "v_4")) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx p.params (1 : Int)) "omit_inv" "")) && (decide ((Rs.idx p.params (0 : Int)).value = (Rs.idx c.params (0 : Int)).value))

@[nospecialize] def Gen.iso19111.pipeline.one_param_only {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) : Bool :=
  decide ((Int.ofNat step.params.size) = (1 : Int))

@[nospecialize] def Gen.iso19111.pipeline.one_param_same_key {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  ((decide ((Int.ofNat p.params.size) = (1 : Int))) && (decide ((Int.ofNat c.params.size) = (1 : Int)))) && (decide ((Rs.idx p.params (0 : Int)).key = (Rs.idx c.params (0 : Int)).key))

@[nospecialize] def Gen.iso19111.pipeline.rotations_cancel_opposite_direction {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  p.params.all (fun (param : Gen.iso19111.pipeline.Param) => (let other := (Option.map (fun (other : Gen.iso19111.pipeline.Param) => other.value) (c.params.find? (fun (other : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) other param.key))).getD ""; match param.key with | "convention" => decide (param.value ≠ other) | "rx" | "ry" | "rz" | "drx" | "dry" | "drz" => decide ((match (Rs.parseF param.value : Except Unit α).toOption, (Option.map (fun (v : α) => -v) (Rs.parseF other : Except Unit α).toOption) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true) | _ => decide (param.value = other)))

@[nospecialize] def Gen.iso19111.pipeline.rotations_cancel_same_direction {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  p.params.all (fun (param : Gen.iso19111.pipeline.Param) => (let other := (Option.map (fun (other : Gen.iso19111.pipeline.Param) => other.value) (c.params.find? (fun (other : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) other param.key))).getD ""; if (match param.key with | "convention" | "t_epoch" | "t_obs" => true | _ => false) = true then (decide (param.value = other)) else (decide ((match (Rs.parseF param.value : Except Unit α).toOption, (Option.map (fun (v : α) => -v) (Rs.parseF other : Except Unit α).toOption) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true))))

@[nospecialize] def Gen.iso19111.pipeline.same_keys {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (decide ((Int.ofNat p.params.size) = (Int.ofNat c.params.size))) && (p.params.all (fun (param : Gen.iso19111.pipeline.Param) => c.params.any (fun (other : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) other param.key)))

@[nospecialize] def Gen.iso19111.pipeline.same_params {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (decide ((Int.ofNat p.params.size) = (Int.ofNat c.params.size))) && ((p.params.zip c.params).all (fun ((left, right) : (Gen.iso19111.pipeline.Param × Gen.iso19111.pipeline.Param)) => decide (left = right)))

@[nospecialize] def Gen.iso19111.pipeline.merge_into_cur {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (prev : Int) (merged : (Array Gen.iso19111.pipeline.Param)) : (Int × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  steps := Rs.setIdx steps (prev + (1 : Int)) ({ (Rs.idx steps (prev + (1 : Int))) with params := merged } : Gen.iso19111.pipeline.Step)
  let t'1 := prev
  let t'2 := Rs.idx steps t'1
  steps := steps.eraseIdxIfInBounds t'1.toNat
  return ((Gen.iso19111.pipeline.back_up (α := α)) prev, steps)

@[nospecialize] def Gen.iso19111.pipeline.keep_z_only {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (prev : Int) (z_in : String) (z_out : String) : (Int × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  if z_in = z_out then
    let (t'1, t'2) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'2
    return (t'1, steps)
  let merged := #[({ key := "z_in", value := z_in } : Gen.iso19111.pipeline.Param), ({ key := "z_out", value := z_out } : Gen.iso19111.pipeline.Param)]
  let (t'3, t'4) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
  steps := t'4
  return (t'3, steps)

@[nospecialize] def Gen.iso19111.pipeline.unitconvert_xyz_keys {α : Type} [Num α] (params : (Array Gen.iso19111.pipeline.Param)) : Bool :=
  (((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (0 : Int)) "xy_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (1 : Int)) "z_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (2 : Int)) "xy_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx params (3 : Int)) "z_out")

@[nospecialize] def Gen.iso19111.pipeline.unitconvert_merge {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : ((Option Int) × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let prev := cur - (1 : Int)
  let (p, c) := (Rs.idx steps prev, Rs.idx steps cur)
  let is_xy := fun (s : Gen.iso19111.pipeline.Step) => ((decide ((Int.ofNat s.params.size) = (2 : Int))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (0 : Int)) "xy_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (1 : Int)) "xy_out")
  let is_z := fun (s : Gen.iso19111.pipeline.Step) => ((decide ((Int.ofNat s.params.size) = (2 : Int))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (0 : Int)) "z_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (1 : Int)) "z_out")
  let is_xyz := fun (s : Gen.iso19111.pipeline.Step) => (decide ((Int.ofNat s.params.size) = (4 : Int))) && ((Gen.iso19111.pipeline.unitconvert_xyz_keys (α := α)) s.params)
  let value := fun (s : Gen.iso19111.pipeline.Step) (index : Int) => (Rs.idx s.params index).value
  let pair := fun (key : String) (value'1 : String) => ({ key := key, value := value'1 } : Gen.iso19111.pipeline.Param)
  if ((is_z c) = true) ∧ ((is_xy p) = true) then
    let merged := #[pair "xy_in" (value p (0 : Int)), pair "z_in" (value c (0 : Int)), pair "xy_out" (value p (1 : Int)), pair "z_out" (value c (1 : Int))]
    let (t'2, t'3) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
    steps := t'3
    return (some t'2, steps)
  if ((is_z p) = true) ∧ ((is_xy c) = true) then
    let merged := #[pair "xy_in" (value c (0 : Int)), pair "z_in" (value p (0 : Int)), pair "xy_out" (value c (1 : Int)), pair "z_out" (value p (1 : Int))]
    let (t'4, t'5) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
    steps := t'5
    return (some t'4, steps)
  if ((((is_xyz c) = true) ∧ ((is_xy p) = true)) ∧ ((value c (0 : Int)) = (value p (1 : Int)))) ∧ ((value c (2 : Int)) = (value p (0 : Int))) then
    let (t'6, t'7) := Gen.iso19111.pipeline.keep_z_only (α := α) steps prev (value c (1 : Int)) (value c (3 : Int))
    steps := t'7
    return (some t'6, steps)
  if ((((is_xyz p) = true) ∧ ((is_xy c) = true)) ∧ ((value p (0 : Int)) = (value c (1 : Int)))) ∧ ((value p (2 : Int)) = (value c (0 : Int))) then
    let (t'8, t'9) := Gen.iso19111.pipeline.keep_z_only (α := α) steps prev (value p (1 : Int)) (value p (3 : Int))
    steps := t'9
    return (some t'8, steps)
  if (((is_xyz p) = true) ∧ ((is_z c) = true)) ∧ ((value p (3 : Int)) = (value c (0 : Int))) then
    let merged := #[pair "xy_in" (value p (0 : Int)), pair "z_in" (value p (1 : Int)), pair "xy_out" (value p (2 : Int)), pair "z_out" (value c (1 : Int))]
    let (t'10, t'11) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
    steps := t'11
    return (some t'10, steps)
  if (((is_z p) = true) ∧ ((is_xyz c) = true)) ∧ ((value p (1 : Int)) = (value c (1 : Int))) then
    let merged := #[pair "xy_in" (value c (0 : Int)), pair "z_in" (value p (0 : Int)), pair "xy_out" (value c (2 : Int)), pair "z_out" (value c (3 : Int))]
    let (t'12, t'13) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
    steps := t'13
    return (some t'12, steps)
  if (((is_xyz p) = true) ∧ ((is_xy c) = true)) ∧ ((value p (2 : Int)) = (value c (0 : Int))) then
    let merged := #[pair "xy_in" (value p (0 : Int)), pair "z_in" (value p (1 : Int)), pair "xy_out" (value c (1 : Int)), pair "z_out" (value p (3 : Int))]
    let (t'14, t'15) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
    steps := t'15
    return (some t'14, steps)
  if ((((is_xyz p) = true) ∧ ((is_xyz c) = true)) ∧ ((value p (2 : Int)) = (value c (0 : Int)))) ∧ ((value c (1 : Int)) = (value c (3 : Int))) then
    let merged := #[pair "xy_in" (value p (0 : Int)), pair "z_in" (value p (1 : Int)), pair "xy_out" (value c (2 : Int)), pair "z_out" (value p (3 : Int))]
    let (t'16, t'17) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
    steps := t'17
    return (some t'16, steps)
  if ((((is_xyz p) = true) ∧ ((is_xyz c) = true)) ∧ ((value p (1 : Int)) = (value p (3 : Int)))) ∧ ((value c (0 : Int)) = (value p (2 : Int))) then
    let merged := #[pair "xy_in" (value p (0 : Int)), pair "z_in" (value c (1 : Int)), pair "xy_out" (value c (2 : Int)), pair "z_out" (value c (3 : Int))]
    let (t'18, t'19) := Gen.iso19111.pipeline.merge_into_cur (α := α) steps prev merged
    steps := t'19
    return (some t'18, steps)
  return (none, steps)

@[nospecialize] def Gen.iso19111.pipeline.xy_pair_cancels {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) (in_key : String) (out_key : String) : Bool :=
  (((((((decide ((Int.ofNat p.params.size) = (2 : Int))) && (decide ((Int.ofNat c.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) in_key)) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) in_key)) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (1 : Int)) out_key)) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (1 : Int)) out_key)) && (decide ((Rs.idx c.params (0 : Int)).value = (Rs.idx p.params (1 : Int)).value))) && (decide ((Rs.idx c.params (1 : Int)).value = (Rs.idx p.params (0 : Int)).value))

@[nospecialize] def Gen.iso19111.pipeline.xyz_pair_cancels {α : Type} [Num α] (p : Gen.iso19111.pipeline.Step) (c : Gen.iso19111.pipeline.Step) : Bool :=
  (((((((((((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (0 : Int)) "xy_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (0 : Int)) "xy_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (1 : Int)) "z_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (1 : Int)) "z_in")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (2 : Int)) "xy_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (2 : Int)) "xy_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx p.params (3 : Int)) "z_out")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx c.params (3 : Int)) "z_out")) && (decide ((Rs.idx c.params (0 : Int)).value = (Rs.idx p.params (2 : Int)).value))) && (decide ((Rs.idx c.params (1 : Int)).value = (Rs.idx p.params (3 : Int)).value))) && (decide ((Rs.idx c.params (2 : Int)).value = (Rs.idx p.params (0 : Int)).value))) && (decide ((Rs.idx c.params (3 : Int)).value = (Rs.idx p.params (1 : Int)).value))

@[nospecialize] def Gen.iso19111.pipeline.unitconvert_rewrite {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : ((Option Int) × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let prev := cur - (1 : Int)
  let (p, c) := (Rs.idx steps prev, Rs.idx steps cur)
  if (((p.name ≠ "unitconvert") ∨ (c.name ≠ "unitconvert")) ∨ (p.inverted = true)) ∨ (c.inverted = true) then
    return (none, steps)
  if (((Gen.iso19111.pipeline.xy_pair_cancels (α := α)) p c "xy_in" "xy_out") = true) ∨ (((Gen.iso19111.pipeline.xy_pair_cancels (α := α)) p c "z_in" "z_out") = true) then
    let (t'1, t'2) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'2
    return (some t'1, steps)
  if (((Int.ofNat p.params.size) = (4 : Int)) ∧ ((Int.ofNat c.params.size) = (4 : Int))) ∧ (((Gen.iso19111.pipeline.xyz_pair_cancels (α := α)) p c) = true) then
    let (t'3, t'4) := Gen.iso19111.pipeline.delete_pair (α := α) steps prev
    steps := t'4
    return (some t'3, steps)
  let (t'5, t'6) := Gen.iso19111.pipeline.unitconvert_merge (α := α) steps cur
  steps := t'6
  return (t'5, steps)

@[nospecialize] def Gen.iso19111.pipeline.normalize_inverse {α : Type} [Num α] (step : Gen.iso19111.pipeline.Step) : Gen.iso19111.pipeline.Step := Id.run do
  let mut step := step
  let count := Int.ofNat step.params.size
  let t'1 := step.name
  match t'1 with
  | "axisswap" =>
    if (count = (1 : Int)) then
      let param := Rs.idx step.params (0 : Int)
      if (((Gen.iso19111.pipeline.Param.is (α := α) param "order" "2,1") = true) ∨ ((Gen.iso19111.pipeline.Param.is (α := α) param "order" "1,-2") = true)) ∨ ((Gen.iso19111.pipeline.Param.is (α := α) param "order" "1,2,-3") = true) then
        step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
      else
        if (Gen.iso19111.pipeline.Param.is (α := α) param "order" "2,-1") = true then
          step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
          step := ({ step with params := Rs.setIdx step.params (0 : Int) ({ (Rs.idx step.params (0 : Int)) with value := "-2,1" } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
    else
      match t'1 with
      | "unitconvert" =>
        if (count = (2 : Int)) then
          let swappable := ((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (0 : Int)) "xy_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (1 : Int)) "xy_out")) || ((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (0 : Int)) "z_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (1 : Int)) "z_out"))
          if swappable = true then
            let t'5 := (1 : Int)
            let t'8 := (Rs.idx (Rs.slice step.params (0 : Int) t'5) (0 : Int)).value
            step := ({ step with params := Rs.blit step.params 0 (Rs.setIdx (Rs.slice step.params (0 : Int) t'5) (0 : Int) ({ (Rs.idx (Rs.slice step.params (0 : Int) t'5) (0 : Int)) with value := (Rs.idx (Rs.slice step.params t'5 (Int.ofNat step.params.size)) (0 : Int)).value } : Gen.iso19111.pipeline.Param)) } : Gen.iso19111.pipeline.Step)
            step := ({ step with params := Rs.blit step.params t'5 (Rs.setIdx (Rs.slice step.params t'5 (Int.ofNat step.params.size)) (0 : Int) ({ (Rs.idx (Rs.slice step.params t'5 (Int.ofNat step.params.size)) (0 : Int)) with value := t'8 } : Gen.iso19111.pipeline.Param)) } : Gen.iso19111.pipeline.Step)
            step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
        else
          match t'1 with
          | "unitconvert" =>
            if ((count = (4 : Int)) ∧ (((Gen.iso19111.pipeline.unitconvert_xyz_keys (α := α)) step.params) = true)) then
              let values := step.params.map (fun (p : Gen.iso19111.pipeline.Param) => p.value)
              step := ({ step with params := Rs.setIdx step.params (0 : Int) ({ (Rs.idx step.params (0 : Int)) with value := Rs.idx values (2 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
              step := ({ step with params := Rs.setIdx step.params (2 : Int) ({ (Rs.idx step.params (2 : Int)) with value := Rs.idx values (0 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
              step := ({ step with params := Rs.setIdx step.params (1 : Int) ({ (Rs.idx step.params (1 : Int)) with value := Rs.idx values (3 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
              step := ({ step with params := Rs.setIdx step.params (3 : Int) ({ (Rs.idx step.params (3 : Int)) with value := Rs.idx values (1 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
              step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
            else
              match t'1 with
              | "set" =>
                step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
              | _ =>
                pure ()
          | _ =>
            match t'1 with
            | "set" =>
              step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
            | _ =>
              pure ()
      | _ =>
        match t'1 with
        | "unitconvert" =>
          if ((count = (4 : Int)) ∧ (((Gen.iso19111.pipeline.unitconvert_xyz_keys (α := α)) step.params) = true)) then
            let values := step.params.map (fun (p : Gen.iso19111.pipeline.Param) => p.value)
            step := ({ step with params := Rs.setIdx step.params (0 : Int) ({ (Rs.idx step.params (0 : Int)) with value := Rs.idx values (2 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with params := Rs.setIdx step.params (2 : Int) ({ (Rs.idx step.params (2 : Int)) with value := Rs.idx values (0 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with params := Rs.setIdx step.params (1 : Int) ({ (Rs.idx step.params (1 : Int)) with value := Rs.idx values (3 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with params := Rs.setIdx step.params (3 : Int) ({ (Rs.idx step.params (3 : Int)) with value := Rs.idx values (1 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
          else
            match t'1 with
            | "set" =>
              step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
            | _ =>
              pure ()
        | _ =>
          match t'1 with
          | "set" =>
            step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
          | _ =>
            pure ()
  | _ =>
    match t'1 with
    | "unitconvert" =>
      if (count = (2 : Int)) then
        let swappable := ((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (0 : Int)) "xy_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (1 : Int)) "xy_out")) || ((Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (0 : Int)) "z_in") && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx step.params (1 : Int)) "z_out"))
        if swappable = true then
          let t'21 := (1 : Int)
          let t'24 := (Rs.idx (Rs.slice step.params (0 : Int) t'21) (0 : Int)).value
          step := ({ step with params := Rs.blit step.params 0 (Rs.setIdx (Rs.slice step.params (0 : Int) t'21) (0 : Int) ({ (Rs.idx (Rs.slice step.params (0 : Int) t'21) (0 : Int)) with value := (Rs.idx (Rs.slice step.params t'21 (Int.ofNat step.params.size)) (0 : Int)).value } : Gen.iso19111.pipeline.Param)) } : Gen.iso19111.pipeline.Step)
          step := ({ step with params := Rs.blit step.params t'21 (Rs.setIdx (Rs.slice step.params t'21 (Int.ofNat step.params.size)) (0 : Int) ({ (Rs.idx (Rs.slice step.params t'21 (Int.ofNat step.params.size)) (0 : Int)) with value := t'24 } : Gen.iso19111.pipeline.Param)) } : Gen.iso19111.pipeline.Step)
          step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
      else
        match t'1 with
        | "unitconvert" =>
          if ((count = (4 : Int)) ∧ (((Gen.iso19111.pipeline.unitconvert_xyz_keys (α := α)) step.params) = true)) then
            let values := step.params.map (fun (p : Gen.iso19111.pipeline.Param) => p.value)
            step := ({ step with params := Rs.setIdx step.params (0 : Int) ({ (Rs.idx step.params (0 : Int)) with value := Rs.idx values (2 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with params := Rs.setIdx step.params (2 : Int) ({ (Rs.idx step.params (2 : Int)) with value := Rs.idx values (0 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with params := Rs.setIdx step.params (1 : Int) ({ (Rs.idx step.params (1 : Int)) with value := Rs.idx values (3 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with params := Rs.setIdx step.params (3 : Int) ({ (Rs.idx step.params (3 : Int)) with value := Rs.idx values (1 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
            step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
          else
            match t'1 with
            | "set" =>
              step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
            | _ =>
              pure ()
        | _ =>
          match t'1 with
          | "set" =>
            step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
          | _ =>
            pure ()
    | _ =>
      match t'1 with
      | "unitconvert" =>
        if ((count = (4 : Int)) ∧ (((Gen.iso19111.pipeline.unitconvert_xyz_keys (α := α)) step.params) = true)) then
          let values := step.params.map (fun (p : Gen.iso19111.pipeline.Param) => p.value)
          step := ({ step with params := Rs.setIdx step.params (0 : Int) ({ (Rs.idx step.params (0 : Int)) with value := Rs.idx values (2 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
          step := ({ step with params := Rs.setIdx step.params (2 : Int) ({ (Rs.idx step.params (2 : Int)) with value := Rs.idx values (0 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
          step := ({ step with params := Rs.setIdx step.params (1 : Int) ({ (Rs.idx step.params (1 : Int)) with value := Rs.idx values (3 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
          step := ({ step with params := Rs.setIdx step.params (3 : Int) ({ (Rs.idx step.params (3 : Int)) with value := Rs.idx values (1 : Int) } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)
          step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
        else
          match t'1 with
          | "set" =>
            step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
          | _ =>
            pure ()
      | _ =>
        match t'1 with
        | "set" =>
          step := ({ step with inverted := false } : Gen.iso19111.pipeline.Step)
        | _ =>
          pure ()
  return step

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.normalize_inverses {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.steps.size) do
    let t'5 := t'2
    if ¬ ((let step'6 := Rs.idx self.steps t'5; step'6.inverted) = true) then
      continue
    let t'8 := Gen.iso19111.pipeline.normalize_inverse (α := α) (Rs.idx self.steps t'5)
    self := ({ self with steps := Rs.setIdx self.steps t'5 t'8 } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

inductive Gen.iso19111.pipeline.ProjStringLayout where
  | Single
  | Multi (indentation_width : Int) (max_line_length : Int)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.render {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (layout : Gen.iso19111.pipeline.ProjStringLayout) : String := Id.run do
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

@[nospecialize] def Gen.iso19111.pipeline.flag {α : Type} [Num α] (key : String) : Gen.iso19111.pipeline.Param :=
  ({ key := key, value := "" } : Gen.iso19111.pipeline.Param)

@[nospecialize] def Gen.iso19111.pipeline.pattern_step {α : Type} [Num α] (name : String) (flags : (Array String)) : Gen.iso19111.pipeline.Step :=
  ({ name := name, inverted := false, params := flags.map (fun (key : String) => (Gen.iso19111.pipeline.flag (α := α)) key) } : Gen.iso19111.pipeline.Step)

@[nospecialize] def Gen.iso19111.pipeline.rewrite_grid_push_pop {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : (Bool × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let (some prev, some next) := (Rs.checkedI 0 (2 ^ 64 - 1) (cur - (1 : Int)), Rs.getO steps (cur + (1 : Int)))
    | return (false, steps)
  let p := Rs.idx steps prev
  if ((((((p.name ≠ "hgridshift") ∨ ((Int.ofNat p.params.size) ≠ (1 : Int))) ∨ ((Rs.idx steps cur).name ≠ "vgridshift")) ∨ (next.name ≠ "hgridshift")) ∨ (next.inverted = p.inverted)) ∨ ((Int.ofNat next.params.size) ≠ (1 : Int))) ∨ ((Rs.idx next.params (0 : Int)) ≠ (Rs.idx p.params (0 : Int))) then
    return (false, steps)
  let next'1 := cur + (1 : Int)
  steps := Rs.setIdx steps prev ({ (Rs.idx steps prev) with params := (Rs.idx steps prev).params.push ((Gen.iso19111.pipeline.flag (α := α)) "omit_inv") } : Gen.iso19111.pipeline.Step)
  steps := Rs.setIdx steps next'1 ({ (Rs.idx steps next'1) with params := (Rs.idx steps next'1).params.push ((Gen.iso19111.pipeline.flag (α := α)) "omit_fwd") } : Gen.iso19111.pipeline.Step)
  steps := Rs.slice steps 0 (next'1 + (1 : Int)) ++ #[((Gen.iso19111.pipeline.pattern_step (α := α)) "pop" #["v_1", "v_2"])] ++ Rs.slice steps (next'1 + (1 : Int)) (Int.ofNat steps.size)
  steps := Rs.slice steps 0 prev ++ #[((Gen.iso19111.pipeline.pattern_step (α := α)) "push" #["v_1", "v_2"])] ++ Rs.slice steps prev (Int.ofNat steps.size)
  return (true, steps)

@[nospecialize] def Gen.iso19111.pipeline.rewrite_krovak_swu {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : (Bool × (Array Gen.iso19111.pipeline.Step)) := Id.run do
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

@[nospecialize] def Gen.iso19111.pipeline.rewrite_push_axes_units {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (cur : Int) : (Bool × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  let some prev := Rs.checkedI 0 (2 ^ 64 - 1) (cur - (1 : Int))
    | return (false, steps)
  let at' := fun (index : Int) (name : String) => (Option.map (fun (s : Gen.iso19111.pipeline.Step) => decide (s.name = name)) (Rs.getO steps index)).getD false
  let swap21 := fun (index : Int) => (Option.map (fun (s : Gen.iso19111.pipeline.Step) => ((decide (s.name = "axisswap")) && (decide ((Int.ofNat s.params.size) = (1 : Int)))) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx s.params (0 : Int)) "order" "2,1")) (Rs.getO steps index)).getD false
  let unit := fun (index : Int) (from' : String) (to : String) => (Option.map (fun (s : Gen.iso19111.pipeline.Step) => ((((decide (s.name = "unitconvert")) && (!s.inverted)) && (decide ((Int.ofNat s.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx s.params (0 : Int)) "xy_in" from')) && (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx s.params (1 : Int)) "xy_out" to)) (Rs.getO steps index)).getD false
  let pop_at := fun (index : Int) => (Option.map (fun (s : Gen.iso19111.pipeline.Step) => (((decide (s.name = "pop")) && (decide ((Int.ofNat s.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (0 : Int)) "v_1")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (1 : Int)) "v_2")) (Rs.getO steps index)).getD false
  let push_at := fun (index : Int) => (Option.map (fun (s : Gen.iso19111.pipeline.Step) => (((decide (s.name = "push")) && (decide ((Int.ofNat s.params.size) = (2 : Int)))) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (0 : Int)) "v_1")) && (Gen.iso19111.pipeline.Param.keyed (α := α) (Rs.idx s.params (1 : Int)) "v_2")) (Rs.getO steps index)).getD false
  if ((((((((((((Rs.idx steps prev).name = "unitconvert") ∧ ((Int.ofNat (Rs.idx steps prev).params.size) = (2 : Int))) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx (Rs.idx steps prev).params (0 : Int)) "xy_in" "rad") = true)) ∧ ((Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx (Rs.idx steps prev).params (1 : Int)) "xy_out" "deg") = true)) ∧ ((swap21 cur) = true)) ∧ ((push_at (cur + (1 : Int))) = true)) ∧ ((swap21 (cur + (2 : Int))) = true)) ∧ ((unit (cur + (3 : Int)) "deg" "rad") = true)) ∧ ((at' (cur + (4 : Int)) "vgridshift") = true)) ∧ ((unit (cur + (5 : Int)) "rad" "deg") = true)) ∧ ((swap21 (cur + (6 : Int))) = true)) ∧ ((pop_at (cur + (7 : Int))) = true) then
    let t'1 := cur + (7 : Int)
    let t'2 := Rs.idx steps t'1
    steps := steps.eraseIdxIfInBounds t'1.toNat
    let t'3 := Rs.slice steps prev (cur + (4 : Int))
    steps := Rs.slice steps 0 prev ++ Rs.slice steps (cur + (4 : Int)) (Int.ofNat steps.size)
    return (true, steps)
  if ((((((((swap21 prev) = true) ∧ ((unit cur "deg" "rad") = true)) ∧ ((at' (cur + (1 : Int)) "vgridshift") = true)) ∧ ((unit (cur + (2 : Int)) "rad" "deg") = true)) ∧ ((swap21 (cur + (3 : Int))) = true)) ∧ ((push_at (cur + (4 : Int))) = true)) ∧ ((swap21 (cur + (5 : Int))) = true)) ∧ ((unit (cur + (6 : Int)) "deg" "rad") = true) then
    let vgridshift := Rs.idx steps (cur + (1 : Int))
    let t'4 := Rs.slice steps prev (cur + (4 : Int))
    steps := Rs.slice steps 0 prev ++ Rs.slice steps (cur + (4 : Int)) (Int.ofNat steps.size)
    steps := Rs.slice steps 0 (prev + (3 : Int)) ++ #[vgridshift] ++ Rs.slice steps (prev + (3 : Int)) (Int.ofNat steps.size)
    return (true, steps)
  return (false, steps)

@[nospecialize] def Gen.iso19111.pipeline.rewrite_once {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) : (Bool × (Array Gen.iso19111.pipeline.Step)) := Id.run do
  let mut steps := steps
  for cur in Rs.rangeI (1 : Int) (Int.ofNat steps.size) do
    let (t'1, t'2) := Gen.iso19111.pipeline.rewrite_krovak_swu (α := α) steps cur
    steps := t'2
    if t'1 = true then
      return (true, steps)
    let (t'3, t'4) := Gen.iso19111.pipeline.rewrite_grid_push_pop (α := α) steps cur
    steps := t'4
    if t'3 = true then
      return (true, steps)
    let (t'5, t'6) := Gen.iso19111.pipeline.rewrite_push_axes_units (α := α) steps cur
    steps := t'6
    if t'5 = true then
      return (true, steps)
  return (false, steps)

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.rewrite_patterns {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    let (t'1, t'2) := Gen.iso19111.pipeline.rewrite_once (α := α) self.steps
    self := ({ self with steps := t'2 } : Gen.iso19111.pipeline.PipelineFormatter)
    if ¬ (t'1 = true) then break
    pure ()
  return self

inductive Gen.iso19111.pipeline.ProjLines where
  | Multi
  | Single
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.pipeline.ProjLines.toIdx : Gen.iso19111.pipeline.ProjLines → Int
  | .Multi => 0
  | .Single => 1

@[nospecialize] def Gen.iso19111.pipeline.ProjStringLayout.from_ProjLines {α : Type} [Num α] (lines : Gen.iso19111.pipeline.ProjLines) : Gen.iso19111.pipeline.ProjStringLayout :=
  match lines with | Gen.iso19111.pipeline.ProjLines.Single => Gen.iso19111.pipeline.ProjStringLayout.Single | Gen.iso19111.pipeline.ProjLines.Multi => Gen.iso19111.pipeline.ProjStringLayout.Multi (2 : Int) (80 : Int)

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.mark_approx {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (step : Gen.iso19111.pipeline.Step) : Gen.iso19111.pipeline.Step := Id.run do
  let mut step := step
  let is_tmerc := match step.name with | "tmerc" | "utm" => true | _ => false
  if (is_tmerc = true) ∧ (¬ ((step.params.any (fun (param : Gen.iso19111.pipeline.Param) => Gen.iso19111.pipeline.Param.keyed (α := α) param "approx")) = true)) then
    step := ({ step with params := Rs.slice step.params 0 (0 : Int) ++ #[({ key := "approx", value := "" } : Gen.iso19111.pipeline.Param)] ++ Rs.slice step.params (0 : Int) (Int.ofNat step.params.size) } : Gen.iso19111.pipeline.Step)
  return step

@[nospecialize] def Gen.iso19111.pipeline.new_step {α : Type} [Num α] (name : String) : Gen.iso19111.pipeline.Step :=
  ({ name := name, inverted := false, params := #[] } : Gen.iso19111.pipeline.Step)

@[nospecialize] def Gen.iso19111.pipeline.split_param {α : Type} [Num α] (token : String) : Gen.iso19111.pipeline.Param :=
  (let (key, value) := (Rs.splitOnce token (Rs.pChar '=')).getD (token, ""); ({ key := key, value := value } : Gen.iso19111.pipeline.Param))

@[nospecialize] def Gen.iso19111.pipeline.push_param {α : Type} [Num α] (steps : (Array Gen.iso19111.pipeline.Step)) (token : String) : (Array Gen.iso19111.pipeline.Step) := Id.run do
  let mut steps := steps
  let t'2 := Int.ofNat steps.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat steps.size then
    let t'5 := t'2
    steps := Rs.setIdx steps t'5 ({ (Rs.idx steps t'5) with params := (Rs.idx steps t'5).params.push ((Gen.iso19111.pipeline.split_param (α := α)) token) } : Gen.iso19111.pipeline.Step)
  return steps

@[nospecialize] def Gen.iso19111.pipeline.parse_proj_string {α : Type} [Num α] (text : String) (globals : (Array Gen.iso19111.pipeline.Param)) : ((Array Gen.iso19111.pipeline.Step) × (Array Gen.iso19111.pipeline.Param)) := Id.run do
  let mut globals := globals
  let tokens := (Rs.words text).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)
  let mut steps : (Array Gen.iso19111.pipeline.Step) := #[]
  if (tokens.contains "proj=pipeline") = true then
    let mut in_pipeline := false
    let mut invert_all := false
    for word in tokens do
      if word = "proj=pipeline" then
        in_pipeline := true
      else
        if word = "step" then
          steps := steps.push ((Gen.iso19111.pipeline.new_step (α := α)) "")
        else
          if word = "inv" then
            let t'2 := Int.ofNat steps.size - 1
            if 0 ≤ t'2 ∧ t'2 < Int.ofNat steps.size then
              let t'5 := t'2
              steps := Rs.setIdx steps t'5 ({ (Rs.idx steps t'5) with inverted := true } : Gen.iso19111.pipeline.Step)
            else
              invert_all := true
          else
            match (Rs.stripPrefix word (Rs.pStr "proj=")).filter (fun (_ : String) => in_pipeline) with
            | some name =>
              let t'7 := Int.ofNat steps.size - 1
              if 0 ≤ t'7 ∧ t'7 < Int.ofNat steps.size then
                let t'10 := t'7
                if (Rs.idx steps t'10).name.isEmpty = true then
                  steps := Rs.setIdx steps t'10 ({ (Rs.idx steps t'10) with name := name } : Gen.iso19111.pipeline.Step)
                else
                  let t'12 := Gen.iso19111.pipeline.push_param (α := α) steps word
                  steps := t'12
              else
                let t'14 := Gen.iso19111.pipeline.push_param (α := α) steps word
                steps := t'14
            | _ =>
              if steps.isEmpty = true then
                globals := globals.push ((Gen.iso19111.pipeline.split_param (α := α)) word)
              else
                let t'16 := Gen.iso19111.pipeline.push_param (α := α) steps word
                steps := t'16
    if (invert_all = true) ∧ (¬ (steps.isEmpty = true)) then
      for t'18 in Rs.rangeI 0 (Int.ofNat steps.size) do
        let t'21 := t'18
        steps := Rs.setIdx steps t'21 ({ (Rs.idx steps t'21) with inverted := !(Rs.idx steps t'21).inverted } : Gen.iso19111.pipeline.Step)
      steps := steps.reverse
    return (steps, globals)
  let has_proj := tokens.any (fun (word : String) => Rs.startsWith word (Rs.pStr "proj="))
  if has_proj = true then
    steps := steps.push ((Gen.iso19111.pipeline.new_step (α := α)) "")
  for word in tokens do
    match Rs.stripPrefix word (Rs.pStr "proj=") with
    | some name =>
      let t'23 := Int.ofNat steps.size - 1
      if 0 ≤ t'23 ∧ t'23 < Int.ofNat steps.size then
        let t'26 := t'23
        if (Rs.idx steps t'26).name.isEmpty = true then
          steps := Rs.setIdx steps t'26 ({ (Rs.idx steps t'26) with name := name } : Gen.iso19111.pipeline.Step)
        else
          let t'28 := Gen.iso19111.pipeline.push_param (α := α) steps word
          steps := t'28
      else
        let t'30 := Gen.iso19111.pipeline.push_param (α := α) steps word
        steps := t'30
    | _ =>
      if word = "inv" then
        let t'32 := Int.ofNat steps.size - 1
        if 0 ≤ t'32 ∧ t'32 < Int.ofNat steps.size then
          let t'35 := t'32
          steps := Rs.setIdx steps t'35 ({ (Rs.idx steps t'35) with inverted := true } : Gen.iso19111.pipeline.Step)
      else
        if (word = "step") ∨ ((Rs.startsWith word (Rs.pStr "title=")) = true) then
          continue
        else
          let t'37 := Gen.iso19111.pipeline.push_param (α := α) steps word
          steps := t'37
  return (steps, globals)

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (text : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let (t'1, t'2) := Gen.iso19111.pipeline.parse_proj_string (α := α) text self.globals
  self := ({ self with globals := t'2 } : Gen.iso19111.pipeline.PipelineFormatter)
  let mut steps := t'1
  if self.tmerc = Gen.iso19111.pipeline.TmercExport.Approximate then
    for t'4 in Rs.rangeI 0 (Int.ofNat steps.size) do
      let t'7 := t'4
      let t'9 := Gen.iso19111.pipeline.PipelineFormatter.mark_approx (α := α) self (Rs.idx steps t'7)
      steps := Rs.setIdx steps t'7 t'9
  self := ({ self with steps := self.steps ++ steps } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.start_inversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with inversions := self.inversions.push (Int.ofNat self.steps.size) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.stop_inversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'1 := self.inversions.back?
  self := ({ self with inversions := self.inversions.pop } : Gen.iso19111.pipeline.PipelineFormatter)
  let some start := t'1
    | return self
  for t'4 in Rs.rangeI 0 (Int.ofNat (Rs.slice self.steps start (Int.ofNat self.steps.size)).size) do
    let t'7 := t'4
    self := ({ self with steps := Rs.blit self.steps start (Rs.setIdx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7 ({ (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7) with inverted := !(Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).inverted } : Gen.iso19111.pipeline.Step)) } : Gen.iso19111.pipeline.PipelineFormatter)
    for t'9 in Rs.rangeI 0 (Int.ofNat (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).params.size) do
      let t'11 := t'9
      if (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).params t'11) "omit_fwd" "") = true then
        self := ({ self with steps := Rs.blit self.steps start (Rs.setIdx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7 ({ (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7) with params := Rs.setIdx (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).params t'11 ({ (Rs.idx (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).params t'11) with key := "omit_inv" } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)) } : Gen.iso19111.pipeline.PipelineFormatter)
      else
        if (Gen.iso19111.pipeline.Param.is (α := α) (Rs.idx (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).params t'11) "omit_inv" "") = true then
          self := ({ self with steps := Rs.blit self.steps start (Rs.setIdx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7 ({ (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7) with params := Rs.setIdx (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).params t'11 ({ (Rs.idx (Rs.idx (Rs.slice self.steps start (Int.ofNat self.steps.size)) t'7).params t'11) with key := "omit_fwd" } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step)) } : Gen.iso19111.pipeline.PipelineFormatter)
  self := ({ self with steps := Rs.blit self.steps start (Rs.slice self.steps start (Int.ofNat self.steps.size)).reverse } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.with_grid_names {α : Type} [Num α] (grid_names : (Array (String × String × Bool))) : Gen.iso19111.pipeline.PipelineFormatter :=
  ({ (default : Gen.iso19111.pipeline.PipelineFormatter) with grid_names := grid_names } : Gen.iso19111.pipeline.PipelineFormatter)

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.add_step {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (name : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with steps := self.steps.push ({ name := name, inverted := false, params := #[] } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.push_param {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (key : String) (value : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  if self.steps.isEmpty = true then
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) self ""
    self := t'2
  let t'4 := Int.ofNat self.steps.size - 1
  if 0 ≤ t'4 ∧ t'4 < Int.ofNat self.steps.size then
    let t'7 := t'4
    self := ({ self with steps := Rs.setIdx self.steps t'7 ({ (Rs.idx self.steps t'7) with params := (Rs.idx self.steps t'7).params.push ({ key := key, value := value } : Gen.iso19111.pipeline.Param) } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.add_param {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (key : String) (value : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.push_param (α := α) self key value
  self := t'2
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.omits_z_unit_conversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Bool :=
  decide (self.omit_z_unit_depth > (0 : Int))

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.add_flag {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (key : String) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.push_param (α := α) self key ""
  self := t'2
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.set_optimize_units {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with optimize_units := true } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.grid_name {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (name : String) : String :=
  (Option.map (fun ((_, proj, _) : (String × String × Bool)) => proj) (self.grid_names.find? (fun ((original, _, _) : (String × String × Bool)) => decide (original = name)))).getD ((fun (_ : Unit) => name) ())

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.invert_last_step {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  let t'2 := Int.ofNat self.steps.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.steps.size then
    let t'5 := t'2
    self := ({ self with steps := Rs.setIdx self.steps t'5 ({ (Rs.idx self.steps t'5) with inverted := true } : Gen.iso19111.pipeline.Step) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.grid_steps' {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Bool :=
  self.grid_steps

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.omits_horizontal_in_vertical {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Bool :=
  decide (self.omit_horizontal_depth > (0 : Int))

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.grid_is_inverse {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (name : String) : Bool :=
  self.grid_names.any (fun ((original, _, inverse) : (String × String × Bool)) => (decide (original = name)) && inverse)

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.pop_omit_horizontal_in_vertical {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_horizontal_depth := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.omit_horizontal_depth - (1 : Int))) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.pop_omit_z_unit_conversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_z_unit_depth := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.omit_z_unit_depth - (1 : Int))) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.push_omit_horizontal_in_vertical {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_horizontal_depth := self.omit_horizontal_depth + (1 : Int) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.push_omit_z_unit_conversion {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with omit_z_unit_depth := self.omit_z_unit_depth + (1 : Int) } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.with_grid_steps {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with grid_steps := true } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

@[nospecialize] def Gen.iso19111.pipeline.used_grid_names {α : Type} [Num α] (text : String) : (Array String) := Id.run do
  let mut globals := #[]
  let mut names : (Array String) := #[]
  let (t'1, t'2) := Gen.iso19111.pipeline.parse_proj_string (α := α) text globals
  globals := t'2
  for step in t'1 do
    for param in step.params do
      if (param.key = "grids") ∨ (param.key = "file") then
        names := (((Rs.split param.value (Rs.pChar ',')).filter (fun (name : String) => !name.isEmpty)).map (fun (x__ : String) => x__)).foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) names
  return names

@[nospecialize] def Gen.iso19111.pipeline.PipelineFormatter.with_tmerc {α : Type} [Num α] (self : Gen.iso19111.pipeline.PipelineFormatter) (tmerc : Gen.iso19111.pipeline.TmercExport) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut self := self
  self := ({ self with tmerc := tmerc } : Gen.iso19111.pipeline.PipelineFormatter)
  return self

structure Gen.iso19111.pipeline.Pipeline where
  steps : (Array Gen.iso19111.pipeline.Step)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.pipeline.Pipeline.inverse {α : Type} [Num α] (self : Gen.iso19111.pipeline.Pipeline) : Gen.iso19111.pipeline.Pipeline :=
  (let steps := (self.steps.reverse.map (fun (step : Gen.iso19111.pipeline.Step) => (Id.run do
          let mut inverse := step
          inverse := ({ inverse with inverted := !step.inverted } : Gen.iso19111.pipeline.Step)
          if (inverse.inverted = true) ∧ ((match step.name with | "push" | "pop" => true | _ => false) = true) then
            inverse := ({ inverse with name := if step.name = "push" then "pop" else "push" } : Gen.iso19111.pipeline.Step)
            inverse := ({ inverse with inverted := false } : Gen.iso19111.pipeline.Step)
          return inverse))); ({ steps := steps } : Gen.iso19111.pipeline.Pipeline))

@[nospecialize] def Gen.iso19111.pipeline.Pipeline.parse {α : Type} [Num α] (text : String) : Gen.iso19111.pipeline.Pipeline := Id.run do
  let (t'1, t'2) := Gen.iso19111.pipeline.parse_proj_string (α := α) text #[]
  return ({ steps := t'1 } : Gen.iso19111.pipeline.Pipeline)

end ProjModel
