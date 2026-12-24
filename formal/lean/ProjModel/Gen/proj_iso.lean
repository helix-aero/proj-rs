-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.engine
import ProjModel.Gen.proj.raw

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.proj_iso

inductive AxisOrder where
  | Normalized
  | Authority
deriving Inhabited, Repr, DecidableEq
def AxisOrder.toIdx : AxisOrder → Int
  | .Normalized => 0
  | .Authority => 1

def DEFERRED_TEXT {α : Type} [Num α] : String :=
  "unavailable until proj_trans is called"

inductive Lead where
  | LatOrNorthing
  | LonOrEasting
deriving Inhabited, Repr, DecidableEq
def Lead.toIdx : Lead → Int
  | .LatOrNorthing => 0
  | .LonOrEasting => 1

structure Side where
  lead : Gen.proj_iso.Lead
  geographic : Bool
deriving Inhabited, Repr, DecidableEq

def Side.VERTICAL {α : Type} [Num α] : Gen.proj_iso.Side :=
  ({ lead := Gen.proj_iso.Lead.LonOrEasting, geographic := false } : Gen.proj_iso.Side)

def Side.in_pipeline_order {α : Type} [Num α] (self : Gen.proj_iso.Side) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  match self.lead with | Gen.proj_iso.Lead.LatOrNorthing => ({ x := coord.y, y := coord.x, z := coord.z, t := coord.t } : (Gen.engine.Coord α)) | Gen.proj_iso.Lead.LonOrEasting => coord

structure Times (α : Type) where
  point : (Option α)
  normalized : ((Option α) × (Option α))
deriving Inhabited

def bare_tokens {α : Type} [Num α] (definition : String) : (Array String) :=
  (Rs.words definition).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)

def drop_trailing_swap {α : Type} [Num α] (tokens : (Array String)) : (Array String) := Id.run do
  let mut tokens := tokens
  let len := Int.ofNat tokens.size
  if (((len ≥ (3 : Int)) ∧ ((Rs.idx tokens (len - (3 : Int))) = "step")) ∧ ((Rs.idx tokens (len - (2 : Int))) = "proj=axisswap")) ∧ ((Rs.idx tokens (len - (1 : Int))) = "order=2,1") then
    tokens := Rs.slice tokens 0 (len - (3 : Int))
  return tokens

def format_year {α : Type} [Num α] (year : α) : String :=
  if ((Num.isFinite year) = true) ∧ (Num.eq (year - Num.trunc year) (0.0 : α)) then "{year:.0}" else "{year}"

def is_switched {α : Type} [Num α] (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : Bool :=
  #[source, target].any (fun (side : Gen.proj_iso.Side) => decide (side.lead = Gen.proj_iso.Lead.LatOrNorthing))

def step_error {α : Type} [Num α] (error : Gen.proj.raw.PairError) : Gen.engine.TransformError :=
  match error with | Gen.proj.raw.PairError.Step error => error | Gen.proj.raw.PairError.NoOperation => Gen.engine.TransformError.OutsideGrid

def with_authority_swaps {α : Type} [Num α] (visualized : String) (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : String := Id.run do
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

def with_epoch_steps {α : Type} [Num α] (definition : String) (p'1 : (String × String)) : String := Id.run do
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

def without_epoch_steps {α : Type} [Num α] (definition : String) : (String × (Option (String × String))) := Id.run do
  let tokens := (Gen.proj_iso.bare_tokens (α := α)) definition
  let tokens := tokens.map (fun (x__ : String) => x__)
  let t'1 := tokens
  if ((7 ≤ t'1.size) ∧ ((Rs.idx t'1 0) = "proj=pipeline") ∧ ((Rs.idx t'1 1) = "step") ∧ ((Rs.idx t'1 2) = "proj=set") ∧ ((Rs.idx t'1 (Int.ofNat t'1.size - 3)) = "step") ∧ ((Rs.idx t'1 (Int.ofNat t'1.size - 2)) = "proj=set")) then
    let first := Rs.idx t'1 3
    let body := Rs.slice t'1 4 (Int.ofNat t'1.size - 3)
    let last := Rs.idx t'1 (Int.ofNat t'1.size - 1)
    match (Rs.stripPrefix first (Rs.pStr "v_4="), Rs.stripPrefix last (Rs.pStr "v_4=")) with
    | (.some first, .some last) =>
      let undated := if body.isEmpty = true then "proj=noop" else ("proj=pipeline " ++ (Rs.join body " "))
      return (undated, some (first, last))
    | _ =>
      pure ()
  else
    pure ()
  return (definition, none)

end Gen.proj_iso

end ProjModel
