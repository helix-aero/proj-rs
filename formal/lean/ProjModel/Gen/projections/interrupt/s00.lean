-- Written by formal/extract from src/projections/interrupt.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.interrupt.Zone (α : Type) where
  moll : Bool
  lam0 : α
  x0 : α
  y0 : α
deriving Inhabited

structure Gen.projections.interrupt.Igh (α : Type) where
  zones : (Array (Gen.projections.interrupt.Zone α))
  dy0 : α
deriving Inhabited

@[nospecialize] def Gen.projections.interrupt.DEG {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

@[nospecialize] def Gen.projections.interrupt.deg {α : Type} [Num α] (value : α) : α :=
  value * (Gen.projections.interrupt.DEG (α := α) : α)

@[nospecialize] def Gen.projections.interrupt.lobe {α : Type} [Num α] (moll : Bool) (lon_deg : α) (y0 : α) : (Gen.projections.interrupt.Zone α) :=
  (let lon := (Gen.projections.interrupt.deg (α := α)) lon_deg; ({ moll := moll, lam0 := lon, x0 := lon, y0 := y0 } : (Gen.projections.interrupt.Zone α)))

@[nospecialize] def Gen.projections.interrupt.PHI_B {α : Type} [Num α] : α :=
  (((40.0 : α) + ((44.0 : α) / (60.0 : α))) + ((11.8 : α) / (3600.0 : α))) * (Gen.projections.interrupt.DEG (α := α) : α)

@[nospecialize] def Gen.projections.interrupt.Igh.pick_forward {α : Type} [Num α] (lam : α) (phi : α) : Int :=
  (let d40 := (Gen.projections.interrupt.deg (α := α)) (-40.0 : α); if phi ≥ (Gen.projections.interrupt.PHI_B (α := α) : α) then (if (decide (lam > d40)) then (1 : Int) else 0) else (if phi ≥ (0.0 : α) then ((2 : Int) + (if (decide (lam > d40)) then (1 : Int) else 0)) else (if phi ≥ (-(Gen.projections.interrupt.PHI_B (α := α) : α)) then (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (4 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (5 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (6 : Int) else (7 : Int)))) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (8 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (9 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (10 : Int) else (11 : Int)))))))

@[nospecialize] def Gen.projections.interrupt.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.interrupt.covers {α : Type} [Num α] (lam : α) (lo : α) (hi : α) : Bool :=
  (decide (lam ≥ (lo - (Gen.projections.interrupt.EPS (α := α) : α)))) && (decide (lam ≤ (hi + (Gen.projections.interrupt.EPS (α := α) : α))))

structure Gen.projections.interrupt.IghO (α : Type) where
  zones : (Array (Gen.projections.interrupt.Zone α))
  dy0 : α
deriving Inhabited

structure Gen.projections.interrupt.Imoll (α : Type) where
  zones : (Array (Gen.projections.interrupt.Zone α))
  boundary12 : α
  boundary34 : α
  boundary45 : α
  boundary56 : α
deriving Inhabited

@[nospecialize] def Gen.projections.interrupt.pick_imoll {α : Type} [Num α] (zones : (Array (Gen.projections.interrupt.Zone α))) (lam : α) (phi : α) : (Gen.projections.interrupt.Zone α) :=
  (let index := if phi ≥ (0.0 : α) then (if (decide (lam > ((Gen.projections.interrupt.deg (α := α)) (-40.0 : α)))) then (1 : Int) else 0) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (2 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (3 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (4 : Int) else (5 : Int)))); Rs.idx zones index)

@[nospecialize] def Gen.projections.interrupt.seam {α : Type} [Num α] (forward : (α → α → (α × α))) (lam : α) (phi : α) : α :=
  (let (left, _) := forward (lam - (Gen.projections.interrupt.EPS (α := α) : α)) phi; let (right, _) := forward (lam + (Gen.projections.interrupt.EPS (α := α) : α)) phi; (left + right) / (2.0 : α))

structure Gen.projections.interrupt.ImollO (α : Type) where
  zones : (Array (Gen.projections.interrupt.Zone α))
  boundary12 : α
  boundary23 : α
  boundary45 : α
  boundary56 : α
deriving Inhabited

@[nospecialize] def Gen.projections.interrupt.pick_imoll_o {α : Type} [Num α] (zones : (Array (Gen.projections.interrupt.Zone α))) (lam : α) (phi : α) : (Gen.projections.interrupt.Zone α) :=
  (let index := if phi ≥ (0.0 : α) then (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) then (0 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) then (2 : Int) else (1 : Int))) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) then (3 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) then (5 : Int) else (4 : Int))); Rs.idx zones index)

@[nospecialize] def Gen.projections.interrupt.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (((name = "igh") ∨ (name = "igh_o")) ∨ (name = "imoll")) ∨ (name = "imoll_o") then (some #[]) else none

end ProjModel
