-- Written by formal/extract from src/projections/adams.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.adams

def NO_KEYS {α : Type} [Num α] : (Array String) :=
  #[]

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (match name with | "adams_hemi" | "adams_ws1" | "adams_ws2" => true | _ => false) = true then (some (Gen.projections.adams.NO_KEYS (α := α) : (Array String))) else none

inductive Mode where
  | Hemi
  | Ws1
  | Ws2
deriving Inhabited, Repr, DecidableEq
def Mode.toIdx : Mode → Int
  | .Hemi => 0
  | .Ws1 => 1
  | .Ws2 => 2

structure Adams where
  mode : Gen.projections.adams.Mode
deriving Inhabited, Repr, DecidableEq

structure Clamped (α : Type) where
  value : α
  outside : Bool
deriving Inhabited

def ELL_C {α : Type} [Num α] : (Array α) :=
  #[(-8.58691003636495e-7 : α), (2.02692115653689e-7 : α), (3.12960480765314e-5 : α), (5.30394739921063e-5 : α), (-0.0012804644680613 : α), (-0.00575574836830288 : α), (0.0914203033408211 : α)]

def ELL_C0 {α : Type} [Num α] : α :=
  (2.19174570831038 : α)

def INV_TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def M_2_PI {α : Type} [Num α] : α :=
  (0.63661977236758134308 : α)

def ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

def RSQRT2 {α : Type} [Num α] : α :=
  (0.7071067811865475244008443620 : α)

structure Raw (α : Type) where
  x : α
  y : α
  outside : Bool
deriving Inhabited

def TOL {α : Type} [Num α] : α :=
  (1.0e-9 : α)

def WS2_LAM_SCALE {α : Type} [Num α] : α :=
  (2.62205760 : α)

def WS2_PHI_SCALE {α : Type} [Num α] : α :=
  (2.62181347 : α)

def aacos {α : Type} [Num α] (v : α) : (Gen.projections.adams.Clamped α) :=
  (let magnitude := Num.abs v; if magnitude ≥ (1.0 : α) then ({ value := if v < (0.0 : α) then (Num.pi : α) else (0.0 : α), outside := decide (magnitude > (Gen.projections.adams.ONE_TOL (α := α) : α)) } : (Gen.projections.adams.Clamped α)) else ({ value := Num.acos v, outside := false } : (Gen.projections.adams.Clamped α)))

def aasin {α : Type} [Num α] (v : α) : (Gen.projections.adams.Clamped α) :=
  (let magnitude := Num.abs v; if magnitude ≥ (1.0 : α) then ({ value := if v < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α), outside := decide (magnitude > (Gen.projections.adams.ONE_TOL (α := α) : α)) } : (Gen.projections.adams.Clamped α)) else ({ value := Num.asin v, outside := false } : (Gen.projections.adams.Clamped α)))

def cpp_max {α : Type} [Num α] (a : α) (b : α) : α :=
  if a < b then b else a

def cpp_min {α : Type} [Num α] (a : α) (b : α) : α :=
  if b < a then b else a

def ell_int_5 {α : Type} [Num α] (phi : α) : α := Id.run do
  let mut y := phi * (Gen.projections.adams.M_2_PI (α := α) : α)
  y := (((2.0 : α) * y) * y) - (1.0 : α)
  let y2 := (2.0 : α) * y
  let mut d1 := (0.0 : α)
  let mut d2 := (0.0 : α)
  for coefficient in (Gen.projections.adams.ELL_C (α := α) : (Array α)) do
    let temp := d1
    d1 := ((y2 * d1) - d2) + coefficient
    d2 := temp
  return phi * (((y * d1) - d2) + ((0.5 : α) * (Gen.projections.adams.ELL_C0 (α := α) : α)))

end Gen.projections.adams

end ProjModel
