-- Written by formal/extract from src/projections/nsper.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.nsper.dot {α : Type} [Num α] (a : (Array α)) (b : (Array α)) : α :=
  (((Rs.idx a (0 : Int)) * (Rs.idx b (0 : Int))) + ((Rs.idx a (1 : Int)) * (Rs.idx b (1 : Int)))) + ((Rs.idx a (2 : Int)) * (Rs.idx b (2 : Int)))

@[nospecialize] def Gen.projections.nsper.vertical {α : Type} [Num α] (lam : α) (phi : α) : (Array α) :=
  #[(Num.cos phi) * (Num.cos lam), (Num.cos phi) * (Num.sin lam), Num.sin phi]

@[nospecialize] def Gen.projections.nsper.point {α : Type} [Num α] (start : (Array α)) (ray : (Array α)) (along : α) : (Array α) :=
  #[(Rs.idx start (0 : Int)) + (along * (Rs.idx ray (0 : Int))), (Rs.idx start (1 : Int)) + (along * (Rs.idx ray (1 : Int))), (Rs.idx start (2 : Int)) + (along * (Rs.idx ray (2 : Int)))]

@[nospecialize] def Gen.projections.nsper.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Gen.projections.nsper.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.nsper.Mode.toIdx : Gen.projections.nsper.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gen.projections.nsper.NsPer (α : Type) where
  mode : Gen.projections.nsper.Mode
  sinph0 : α
  cosph0 : α
  phi0 : α
  p : α
  rp : α
  pn1 : α
  pfact : α
  h : α
  cg : α
  sg : α
  sw : α
  cw : α
  tilt : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.nsper.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "nsper" => some #["h", "h_0", "ellipsoidal"] | "tpers" => some #["h", "tilt", "azi"] | _ => none

end ProjModel
