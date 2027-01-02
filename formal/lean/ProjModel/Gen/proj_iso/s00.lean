-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.height_axis

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj_iso.Lead where
  | LatOrNorthing
  | LonOrEasting
deriving Inhabited, Repr, DecidableEq
def Gen.proj_iso.Lead.toIdx : Gen.proj_iso.Lead → Int
  | .LatOrNorthing => 0
  | .LonOrEasting => 1

structure Gen.proj_iso.Side where
  lead : Gen.proj_iso.Lead
  geographic : Bool
  height : Gen.height_axis.HeightAxis
deriving Inhabited, Repr, DecidableEq

structure Gen.proj_iso.Times (α : Type) where
  point : (Option α)
  normalized : ((Option α) × (Option α))
deriving Inhabited

@[nospecialize] def Gen.proj_iso.Side.with_height {α : Type} [Num α] (self : Gen.proj_iso.Side) (height : Gen.height_axis.HeightAxis) : Gen.proj_iso.Side :=
  ({ self with height := height } : Gen.proj_iso.Side)

@[nospecialize] def Gen.proj_iso.is_switched {α : Type} [Num α] (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : Bool :=
  #[source, target].any (fun (side : Gen.proj_iso.Side) => decide (side.lead = Gen.proj_iso.Lead.LatOrNorthing))

@[nospecialize] def Gen.proj_iso.format_year {α : Type} [Num α] (year : α) : String :=
  if ((Num.isFinite year) = true) ∧ (Num.eq (year - Num.trunc year) (0.0 : α)) then (Num.fixed 0 year) else (Num.disp year)

@[nospecialize] def Gen.proj_iso.with_epoch_steps {α : Type} [Num α] (definition : String) (p'1 : (String × String)) : String := Id.run do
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

@[nospecialize] def Gen.proj_iso.Side.VERTICAL {α : Type} [Num α] : Gen.proj_iso.Side :=
  ({ lead := Gen.proj_iso.Lead.LonOrEasting, geographic := false, height := Gen.height_axis.HeightAxis.Up } : Gen.proj_iso.Side)

@[nospecialize] def Gen.proj_iso.bare_tokens {α : Type} [Num α] (definition : String) : (Array String) :=
  (Rs.words definition).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)

@[nospecialize] def Gen.proj_iso.without_epoch_steps {α : Type} [Num α] (definition : String) : (String × (Option (String × String))) := Id.run do
  let tokens := (Gen.proj_iso.bare_tokens (α := α)) definition
  let tokens'1 := tokens.map (fun (x__ : String) => x__)
  let t'2 := tokens'1
  let part__3 := t'2
  if ((7 ≤ part__3.size) ∧ ((Rs.idx part__3 0) = "proj=pipeline") ∧ ((Rs.idx part__3 1) = "step") ∧ ((Rs.idx part__3 2) = "proj=set") ∧ ((Rs.idx part__3 (Int.ofNat part__3.size - 3)) = "step") ∧ ((Rs.idx part__3 (Int.ofNat part__3.size - 2)) = "proj=set")) then
    let first := Rs.idx part__3 3
    let body := Rs.slice part__3 4 (Int.ofNat part__3.size - 3)
    let last := Rs.idx part__3 (Int.ofNat part__3.size - 1)
    match (Rs.stripPrefix first (Rs.pStr "v_4="), Rs.stripPrefix last (Rs.pStr "v_4=")) with
    | (some first'4, some last'5) =>
      let undated := if body.isEmpty = true then "proj=noop" else ("proj=pipeline " ++ (Rs.join body " "))
      return (undated, some (first'4, last'5))
    | _ =>
      pure ()
  else
    match t'2 with
    | _ =>
      pure ()
  return (definition, none)

inductive Gen.proj_iso.AxisOrder where
  | Normalized
  | Authority
deriving Inhabited, Repr, DecidableEq
def Gen.proj_iso.AxisOrder.toIdx : Gen.proj_iso.AxisOrder → Int
  | .Normalized => 0
  | .Authority => 1

@[nospecialize] def Gen.proj_iso.DEFERRED_TEXT {α : Type} [Num α] : String :=
  "unavailable until proj_trans is called"

@[nospecialize] def Gen.proj_iso.LONE_NOOP {α : Type} [Num α] : String :=
  "proj=noop"

@[nospecialize] def Gen.proj_iso.LONE_SWAP {α : Type} [Num α] : (Array String) :=
  #["proj=axisswap", "order=2,1"]

@[nospecialize] def Gen.proj_iso.drop_leading_swap {α : Type} [Num α] (tokens : (Array String)) : (Array String) := Id.run do
  let mut tokens := tokens
  if (((((Int.ofNat tokens.size) ≥ (4 : Int)) ∧ ((Rs.idx tokens (0 : Int)) = "proj=pipeline")) ∧ ((Rs.idx tokens (1 : Int)) = "step")) ∧ ((Rs.idx tokens (2 : Int)) = "proj=axisswap")) ∧ ((Rs.idx tokens (3 : Int)) = "order=2,1") then
    let rest := Rs.slice tokens (4 : Int) (Int.ofNat tokens.size)
    if (Option.map (fun (x__ : String) => x__) (Rs.getO rest 0)) = (some "step") then
      let mut out := #["proj=pipeline"]
      out := out ++ rest
      return out
    return rest
  return tokens

@[nospecialize] def Gen.proj_iso.drop_trailing_swap {α : Type} [Num α] (tokens : (Array String)) : (Array String) := Id.run do
  let mut tokens := tokens
  let len := Int.ofNat tokens.size
  if (((len ≥ (3 : Int)) ∧ ((Rs.idx tokens (len - (3 : Int))) = "step")) ∧ ((Rs.idx tokens (len - (2 : Int))) = "proj=axisswap")) ∧ ((Rs.idx tokens (len - (1 : Int))) = "order=2,1") then
    tokens := Rs.slice tokens 0 (len - (3 : Int))
  return tokens

@[nospecialize] def Gen.proj_iso.visualization_definition {α : Type} [Num α] (definition : String) (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : String := Id.run do
  let mut tokens := (Gen.proj_iso.bare_tokens (α := α)) definition
  if (tokens = (Gen.proj_iso.LONE_SWAP (α := α) : (Array String))) ∧ (source.lead ≠ target.lead) then
    return (Gen.proj_iso.LONE_NOOP (α := α) : String)
  if source.lead = Gen.proj_iso.Lead.LatOrNorthing then
    tokens := (Gen.proj_iso.drop_leading_swap (α := α)) tokens
  if target.lead = Gen.proj_iso.Lead.LatOrNorthing then
    tokens := (Gen.proj_iso.drop_trailing_swap (α := α)) tokens
  return Rs.join tokens " "

@[nospecialize] def Gen.proj_iso.with_authority_swaps {α : Type} [Num α] (visualized : String) (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : String := Id.run do
  if (visualized = (Gen.proj_iso.LONE_NOOP (α := α) : String)) ∧ (source.lead ≠ target.lead) then
    return Rs.join (Gen.proj_iso.LONE_SWAP (α := α) : (Array String)) " "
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

@[nospecialize] def Gen.proj_iso.with_height_axes {α : Type} [Num α] (definition : String) (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : String := Id.run do
  if (source.height, target.height) = (Gen.height_axis.HeightAxis.Up, Gen.height_axis.HeightAxis.Up) then
    return definition
  let turned := fun (side : Gen.proj_iso.Side) => match side.height with | Gen.height_axis.HeightAxis.Up => "" | Gen.height_axis.HeightAxis.Down => " step proj=axisswap order=1,2,-3"
  let steps := match Rs.stripPrefix definition (Rs.pStr "proj=pipeline ") with | some steps => steps | none => "step " ++ definition
  return "proj=pipeline" ++ (turned source) ++ " " ++ steps ++ (turned target)

end ProjModel
