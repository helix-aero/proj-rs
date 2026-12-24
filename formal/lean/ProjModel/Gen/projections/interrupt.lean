-- Written by formal/extract from src/projections/interrupt.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projections.sphere2

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.interrupt.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (((name = "igh") ∨ (name = "igh_o")) ∨ (name = "imoll")) ∨ (name = "imoll_o") then (some #[]) else none

def Gen.projections.interrupt.DEG {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

def Gen.projections.interrupt.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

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

def Gen.projections.interrupt.PHI_B {α : Type} [Num α] : α :=
  (((40.0 : α) + ((44.0 : α) / (60.0 : α))) + ((11.8 : α) / (3600.0 : α))) * (Gen.projections.interrupt.DEG (α := α) : α)

def Gen.projections.interrupt.deg {α : Type} [Num α] (value : α) : α :=
  value * (Gen.projections.interrupt.DEG (α := α) : α)

def Gen.projections.interrupt.Igh.pick_forward {α : Type} [Num α] (lam : α) (phi : α) : Int :=
  (let d40 := (Gen.projections.interrupt.deg (α := α)) (-40.0 : α); if phi ≥ (Gen.projections.interrupt.PHI_B (α := α) : α) then (if (decide (lam > d40)) then (1 : Int) else 0) else (if phi ≥ (0.0 : α) then ((2 : Int) + (if (decide (lam > d40)) then (1 : Int) else 0)) else (if phi ≥ (-(Gen.projections.interrupt.PHI_B (α := α) : α)) then (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (4 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (5 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (6 : Int) else (7 : Int)))) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (8 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (9 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (10 : Int) else (11 : Int)))))))

def Gen.projections.interrupt.zone_forward {α : Type} [Num α] (zone : (Gen.projections.interrupt.Zone α)) (lam : α) (phi : α) : (α × α) :=
  (let lam'1 := lam - zone.lam0; let (x, y) := if zone.moll = true then ((Gen.projections.sphere2.mollweide_forward (α := α)) lam'1 phi) else (lam'1 * (Num.cos phi), phi); (x + zone.x0, y + zone.y0))

def Gen.projections.interrupt.Igh.forward {α : Type} [Num α] (self : (Gen.projections.interrupt.Igh α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok ((Gen.projections.interrupt.zone_forward (α := α)) (Rs.idx self.zones ((Gen.projections.interrupt.Igh.pick_forward (α := α)) lam phi)) lam phi)

def Gen.projections.interrupt.covers {α : Type} [Num α] (lam : α) (lo : α) (hi : α) : Bool :=
  (decide (lam ≥ (lo - (Gen.projections.interrupt.EPS (α := α) : α)))) && (decide (lam ≤ (hi + (Gen.projections.interrupt.EPS (α := α) : α))))

def Gen.projections.interrupt.zone_inverse {α : Type} [Num α] (zone : (Gen.projections.interrupt.Zone α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x - zone.x0
  let y'2 := y - zone.y0
  let mut t'3 : (α × α) := default
  if zone.moll = true then
    let t'4 ← (Gen.projections.sphere2.mollweide_inverse (α := α)) x'1 y'2
    t'3 := t'4
  else
    t'3 := (x'1 / (Num.cos y'2), y'2)
  let (lam, phi) := t'3
  return (lam + zone.lam0, phi)

def Gen.projections.interrupt.Igh.inverse {α : Type} [Num α] (self : (Gen.projections.interrupt.Igh α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let y90 := self.dy0 + (Num.sqrt (2.0 : α))
  let d40 := (Gen.projections.interrupt.deg (α := α)) (40.0 : α)
  let zone := if (y > (y90 + (Gen.projections.interrupt.EPS (α := α) : α))) ∨ (y < ((-y90) + (Gen.projections.interrupt.EPS (α := α) : α))) then none else (if y ≥ (Gen.projections.interrupt.PHI_B (α := α) : α) then (some (if (decide (x > (-d40))) then (1 : Int) else 0)) else (if y ≥ (0.0 : α) then (some ((2 : Int) + (if (decide (x > (-d40))) then (1 : Int) else 0))) else (if y ≥ (-(Gen.projections.interrupt.PHI_B (α := α) : α)) then (some (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (4 : Int) else (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (5 : Int) else (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (6 : Int) else (7 : Int))))) else (some (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (8 : Int) else (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (9 : Int) else (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (10 : Int) else (11 : Int))))))))
  let .some index := zone
    | throw Gen.engine.TransformError.OutsideDomain
  let t'1 ← (Gen.projections.interrupt.zone_inverse (α := α)) (Rs.idx self.zones index) x y
  let (lam, phi) := t'1
  let d180 := (Gen.projections.interrupt.deg (α := α)) (180.0 : α)
  let ok := match index with | 0 => ((Gen.projections.interrupt.covers (α := α)) lam (-d180) (-d40)) || (((Gen.projections.interrupt.covers (α := α)) lam (-d40) ((Gen.projections.interrupt.deg (α := α)) (-10.0 : α))) && ((Gen.projections.interrupt.covers (α := α)) phi ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)))) | 1 => (((Gen.projections.interrupt.covers (α := α)) lam (-d40) d180) || (((Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-160.0 : α))) && ((Gen.projections.interrupt.covers (α := α)) phi ((Gen.projections.interrupt.deg (α := α)) (50.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α))))) || (((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-50.0 : α)) (-d40)) && ((Gen.projections.interrupt.covers (α := α)) phi ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)))) | 2 => (Gen.projections.interrupt.covers (α := α)) lam (-d180) (-d40) | 3 => (Gen.projections.interrupt.covers (α := α)) lam (-d40) d180 | 4 | 8 => (Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) | 5 | 9 => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) | 6 | 10 => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) | _ => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) d180
  if ok = true then
    return (lam, phi)
  else
    throw Gen.engine.TransformError.OutsideDomain

def Gen.projections.interrupt.lobe {α : Type} [Num α] (moll : Bool) (lon_deg : α) (y0 : α) : (Gen.projections.interrupt.Zone α) :=
  (let lon := (Gen.projections.interrupt.deg (α := α)) lon_deg; ({ moll := moll, lam0 := lon, x0 := lon, y0 := y0 } : (Gen.projections.interrupt.Zone α)))

def Gen.projections.interrupt.raw_y_gap {α : Type} [Num α] : α :=
  (let (_, moll_y) := (Gen.projections.sphere2.mollweide_forward (α := α)) (0.0 : α) (Gen.projections.interrupt.PHI_B (α := α) : α); (Gen.projections.interrupt.PHI_B (α := α) : α) - moll_y)

def Gen.projections.interrupt.Igh.new {α : Type} [Num α] : (Gen.projections.interrupt.Igh α) :=
  (let dy0 := Gen.projections.interrupt.raw_y_gap (α := α); let zones := #[(Gen.projections.interrupt.lobe (α := α)) true (-100.0 : α) dy0, (Gen.projections.interrupt.lobe (α := α)) true (30.0 : α) dy0, (Gen.projections.interrupt.lobe (α := α)) false (-100.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (30.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (-160.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (-60.0 : α) (0.0 : α),
    (Gen.projections.interrupt.lobe (α := α)) false (20.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (140.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (-160.0 : α) (-dy0), (Gen.projections.interrupt.lobe (α := α)) true (-60.0 : α) (-dy0), (Gen.projections.interrupt.lobe (α := α)) true (20.0 : α) (-dy0), (Gen.projections.interrupt.lobe (α := α)) true (140.0 : α) (-dy0)]; ({ zones := zones, dy0 := dy0 } : (Gen.projections.interrupt.Igh α)))

structure Gen.projections.interrupt.IghO (α : Type) where
  zones : (Array (Gen.projections.interrupt.Zone α))
  dy0 : α
deriving Inhabited

def Gen.projections.interrupt.IghO.forward {α : Type} [Num α] (self : (Gen.projections.interrupt.IghO α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let index := if phi ≥ (Gen.projections.interrupt.PHI_B (α := α) : α) then (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) then (0 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) then (2 : Int) else (1 : Int))) else (if phi ≥ (0.0 : α) then (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) then (3 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) then (5 : Int) else (4 : Int))) else (if phi ≥ (-(Gen.projections.interrupt.PHI_B (α := α) : α)) then (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) then (6 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) then (8 : Int) else (7 : Int))) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) then (9 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) then (11 : Int) else (10 : Int))))); .ok ((Gen.projections.interrupt.zone_forward (α := α)) (Rs.idx self.zones index) lam phi))

def Gen.projections.interrupt.IghO.inverse {α : Type} [Num α] (self : (Gen.projections.interrupt.IghO α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let y90 := self.dy0 + (Num.sqrt (2.0 : α))
  let index := if (y > (y90 + (Gen.projections.interrupt.EPS (α := α) : α))) ∨ (y < ((-y90) + (Gen.projections.interrupt.EPS (α := α) : α))) then none else (if y ≥ (Gen.projections.interrupt.PHI_B (α := α) : α) then (some (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) then (0 : Int) else (if x ≥ ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) then (2 : Int) else (1 : Int)))) else (if y ≥ (0.0 : α) then (some (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) then (3 : Int) else (if x ≥ ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) then (5 : Int) else (4 : Int)))) else (if y ≥ (-(Gen.projections.interrupt.PHI_B (α := α) : α)) then (some (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) then (6 : Int) else (if x ≥ ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) then (8 : Int) else (7 : Int)))) else (some (if x ≤ ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) then (9 : Int) else (if x ≥ ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) then (11 : Int) else (10 : Int)))))))
  let .some index'1 := index
    | throw Gen.engine.TransformError.OutsideDomain
  let t'2 ← (Gen.projections.interrupt.zone_inverse (α := α)) (Rs.idx self.zones index'1) x y
  let (lam, phi) := t'2
  let d180 := (Gen.projections.interrupt.deg (α := α)) (180.0 : α)
  let ok := match index'1 with | 0 => ((Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α))) || (((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (160.0 : α)) d180) && ((Gen.projections.interrupt.covers (α := α)) phi ((Gen.projections.interrupt.deg (α := α)) (50.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)))) | 1 => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) | 2 => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) d180) || (((Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-160.0 : α))) && ((Gen.projections.interrupt.covers (α := α)) phi ((Gen.projections.interrupt.deg (α := α)) (50.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)))) | 3 => (Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) | 4 => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) | 5 => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) d180 | 6 | 9 => (Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) | 7 => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) | 8 | 11 => (Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) d180 | _ => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α))) || (((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (100.0 : α))) && ((Gen.projections.interrupt.covers (α := α)) phi ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (-40.0 : α))))
  if ok = true then
    return (lam, phi)
  else
    throw Gen.engine.TransformError.OutsideDomain

def Gen.projections.interrupt.IghO.new {α : Type} [Num α] : (Gen.projections.interrupt.IghO α) :=
  (let dy0 := Gen.projections.interrupt.raw_y_gap (α := α); let zones := #[(Gen.projections.interrupt.lobe (α := α)) true (-140.0 : α) dy0, (Gen.projections.interrupt.lobe (α := α)) true (-10.0 : α) dy0, (Gen.projections.interrupt.lobe (α := α)) true (130.0 : α) dy0, (Gen.projections.interrupt.lobe (α := α)) false (-140.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (-10.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (130.0 : α) (0.0 : α),
    (Gen.projections.interrupt.lobe (α := α)) false (-110.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (20.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) false (150.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (-110.0 : α) (-dy0), (Gen.projections.interrupt.lobe (α := α)) true (20.0 : α) (-dy0), (Gen.projections.interrupt.lobe (α := α)) true (150.0 : α) (-dy0)]; ({ zones := zones, dy0 := dy0 } : (Gen.projections.interrupt.IghO α)))

structure Gen.projections.interrupt.Imoll (α : Type) where
  zones : (Array (Gen.projections.interrupt.Zone α))
  boundary12 : α
  boundary34 : α
  boundary45 : α
  boundary56 : α
deriving Inhabited

def Gen.projections.interrupt.pick_imoll {α : Type} [Num α] (zones : (Array (Gen.projections.interrupt.Zone α))) (lam : α) (phi : α) : (Gen.projections.interrupt.Zone α) :=
  (let index := if phi ≥ (0.0 : α) then (if (decide (lam > ((Gen.projections.interrupt.deg (α := α)) (-40.0 : α)))) then (1 : Int) else 0) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) then (2 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) then (3 : Int) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) then (4 : Int) else (5 : Int)))); Rs.idx zones index)

def Gen.projections.interrupt.Imoll.forward {α : Type} [Num α] (self : (Gen.projections.interrupt.Imoll α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok ((Gen.projections.interrupt.zone_forward (α := α)) ((Gen.projections.interrupt.pick_imoll (α := α)) self.zones lam phi) lam phi)

def Gen.projections.interrupt.Imoll.inverse {α : Type} [Num α] (self : (Gen.projections.interrupt.Imoll α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let y90 := Num.sqrt (2.0 : α)
  if (y > (y90 + (Gen.projections.interrupt.EPS (α := α) : α))) ∨ (y < ((-y90) + (Gen.projections.interrupt.EPS (α := α) : α))) then
    throw Gen.engine.TransformError.OutsideDomain
  let index := if y ≥ (0.0 : α) then (if (decide (x > self.boundary12)) then (1 : Int) else 0) else (if x ≤ self.boundary34 then (2 : Int) else (if x ≤ self.boundary45 then (3 : Int) else (if x ≤ self.boundary56 then (4 : Int) else (5 : Int))))
  let t'1 ← (Gen.projections.interrupt.zone_inverse (α := α)) (Rs.idx self.zones index) x y
  let (lam, phi) := t'1
  let d180 := (Gen.projections.interrupt.deg (α := α)) (180.0 : α)
  let ok := match index with | 0 => ((Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-40.0 : α))) && (decide (phi ≥ (-(Gen.projections.interrupt.EPS (α := α) : α)))) | 1 => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-40.0 : α)) d180) && (decide (phi ≥ (-(Gen.projections.interrupt.EPS (α := α) : α)))) | 2 => ((Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α))) && (decide (phi ≤ (Gen.projections.interrupt.EPS (α := α) : α))) | 3 => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α))) && (decide (phi ≤ (Gen.projections.interrupt.EPS (α := α) : α))) | 4 => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (80.0 : α))) && (decide (phi ≤ (Gen.projections.interrupt.EPS (α := α) : α))) | _ => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) d180) && (decide (phi ≤ (Gen.projections.interrupt.EPS (α := α) : α)))
  if ok = true then
    return (lam, phi)
  else
    throw Gen.engine.TransformError.OutsideDomain

def Gen.projections.interrupt.seam {α : Type} [Num α] (forward : (α → α → (α × α))) (lam : α) (phi : α) : α :=
  (let (left, _) := forward (lam - (Gen.projections.interrupt.EPS (α := α) : α)) phi; let (right, _) := forward (lam + (Gen.projections.interrupt.EPS (α := α) : α)) phi; (left + right) / (2.0 : α))

def Gen.projections.interrupt.shift_to {α : Type} [Num α] (zones : (Array (Gen.projections.interrupt.Zone α))) (from' : Int) (onto : Int) (lam : α) (phi_from : α) (phi_onto : α) : (Array (Gen.projections.interrupt.Zone α)) := Id.run do
  let mut zones := zones
  let (x_onto, _) := (Gen.projections.interrupt.zone_forward (α := α)) (Rs.idx zones onto) lam phi_onto
  let (x_from, _) := (Gen.projections.interrupt.zone_forward (α := α)) (Rs.idx zones from') lam phi_from
  zones := Rs.setIdx zones from' ({ (Rs.idx zones from') with x0 := (Rs.idx zones from').x0 + (x_onto - x_from) } : (Gen.projections.interrupt.Zone α))
  return zones

def Gen.projections.interrupt.Imoll.new {α : Type} [Num α] : (Gen.projections.interrupt.Imoll α) := Id.run do
  let mut zones := #[(Gen.projections.interrupt.lobe (α := α)) true (-100.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (30.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (-160.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (-60.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (20.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (140.0 : α) (0.0 : α)]
  let t'2 := Gen.projections.interrupt.shift_to (α := α) zones (2 : Int) (0 : Int) ((Gen.projections.interrupt.deg (α := α)) (-160.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'2
  let t'4 := Gen.projections.interrupt.shift_to (α := α) zones (1 : Int) (0 : Int) ((Gen.projections.interrupt.deg (α := α)) (-40.0 : α)) (Gen.projections.interrupt.EPS (α := α) : α) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'4
  let t'6 := Gen.projections.interrupt.shift_to (α := α) zones (3 : Int) (0 : Int) ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'6
  let t'8 := Gen.projections.interrupt.shift_to (α := α) zones (4 : Int) (1 : Int) ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'8
  let t'10 := Gen.projections.interrupt.shift_to (α := α) zones (5 : Int) (1 : Int) ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'10
  let forward := fun lam phi => (Gen.projections.interrupt.zone_forward (α := α)) ((Gen.projections.interrupt.pick_imoll (α := α)) zones lam phi) lam phi
  let boundary12 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (-40.0 : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  let boundary34 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (-100.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α))
  let boundary45 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (-20.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α))
  let boundary56 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (80.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α))
  return ({ zones := zones, boundary12 := boundary12, boundary34 := boundary34, boundary45 := boundary45, boundary56 := boundary56 } : (Gen.projections.interrupt.Imoll α))

structure Gen.projections.interrupt.ImollO (α : Type) where
  zones : (Array (Gen.projections.interrupt.Zone α))
  boundary12 : α
  boundary23 : α
  boundary45 : α
  boundary56 : α
deriving Inhabited

def Gen.projections.interrupt.pick_imoll_o {α : Type} [Num α] (zones : (Array (Gen.projections.interrupt.Zone α))) (lam : α) (phi : α) : (Gen.projections.interrupt.Zone α) :=
  (let index := if phi ≥ (0.0 : α) then (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) then (0 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) then (2 : Int) else (1 : Int))) else (if lam ≤ ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) then (3 : Int) else (if lam ≥ ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) then (5 : Int) else (4 : Int))); Rs.idx zones index)

def Gen.projections.interrupt.ImollO.forward {α : Type} [Num α] (self : (Gen.projections.interrupt.ImollO α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok ((Gen.projections.interrupt.zone_forward (α := α)) ((Gen.projections.interrupt.pick_imoll_o (α := α)) self.zones lam phi) lam phi)

def Gen.projections.interrupt.ImollO.inverse {α : Type} [Num α] (self : (Gen.projections.interrupt.ImollO α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let y90 := Num.sqrt (2.0 : α)
  if (y > (y90 + (Gen.projections.interrupt.EPS (α := α) : α))) ∨ (y < ((-y90) + (Gen.projections.interrupt.EPS (α := α) : α))) then
    throw Gen.engine.TransformError.OutsideDomain
  let index := if y ≥ (0.0 : α) then (if x ≤ self.boundary12 then (0 : Int) else (if x ≥ self.boundary23 then (2 : Int) else (1 : Int))) else (if x ≤ self.boundary45 then (3 : Int) else (if x ≥ self.boundary56 then (5 : Int) else (4 : Int)))
  let t'1 ← (Gen.projections.interrupt.zone_inverse (α := α)) (Rs.idx self.zones index) x y
  let (lam, phi) := t'1
  let d180 := (Gen.projections.interrupt.deg (α := α)) (180.0 : α)
  let ok := match index with | 0 => ((Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α))) && (decide (phi ≥ (-(Gen.projections.interrupt.EPS (α := α) : α)))) | 1 => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (60.0 : α))) && (decide (phi ≥ (-(Gen.projections.interrupt.EPS (α := α) : α)))) | 2 => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) d180) && (decide (phi ≥ (-(Gen.projections.interrupt.EPS (α := α) : α)))) | 3 => ((Gen.projections.interrupt.covers (α := α)) lam (-d180) ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α))) && (decide (phi ≤ (Gen.projections.interrupt.EPS (α := α) : α))) | 4 => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α))) && (decide (phi ≤ (Gen.projections.interrupt.EPS (α := α) : α))) | _ => ((Gen.projections.interrupt.covers (α := α)) lam ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) d180) && (decide (phi ≤ (Gen.projections.interrupt.EPS (α := α) : α)))
  if ok = true then
    return (lam, phi)
  else
    throw Gen.engine.TransformError.OutsideDomain

def Gen.projections.interrupt.ImollO.new {α : Type} [Num α] : (Gen.projections.interrupt.ImollO α) := Id.run do
  let mut zones := #[(Gen.projections.interrupt.lobe (α := α)) true (-140.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (-10.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (130.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (-110.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (20.0 : α) (0.0 : α), (Gen.projections.interrupt.lobe (α := α)) true (150.0 : α) (0.0 : α)]
  let t'2 := Gen.projections.interrupt.shift_to (α := α) zones (1 : Int) (0 : Int) ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) (Gen.projections.interrupt.EPS (α := α) : α) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'2
  let t'4 := Gen.projections.interrupt.shift_to (α := α) zones (2 : Int) (1 : Int) ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) (Gen.projections.interrupt.EPS (α := α) : α) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'4
  let t'6 := Gen.projections.interrupt.shift_to (α := α) zones (3 : Int) (0 : Int) ((Gen.projections.interrupt.deg (α := α)) (-180.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'6
  let t'8 := Gen.projections.interrupt.shift_to (α := α) zones (4 : Int) (1 : Int) ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'8
  let t'10 := Gen.projections.interrupt.shift_to (α := α) zones (5 : Int) (2 : Int) ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  zones := t'10
  let forward := fun lam phi => (Gen.projections.interrupt.zone_forward (α := α)) ((Gen.projections.interrupt.pick_imoll_o (α := α)) zones lam phi) lam phi
  let boundary12 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (-90.0 : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  let boundary23 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (60.0 : α)) (Gen.projections.interrupt.EPS (α := α) : α)
  let boundary45 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (-60.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α))
  let boundary56 := (Gen.projections.interrupt.seam (α := α)) forward ((Gen.projections.interrupt.deg (α := α)) (90.0 : α)) (-(Gen.projections.interrupt.EPS (α := α) : α))
  return ({ zones := zones, boundary12 := boundary12, boundary23 := boundary23, boundary45 := boundary45, boundary56 := boundary56 } : (Gen.projections.interrupt.ImollO α))

def Gen.projections.interrupt.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "igh" =>
    t'1 := Gen.engine.classic_step (α := α) frame (Gen.projections.interrupt.Igh.forward (α := α) (Gen.projections.interrupt.Igh.new (α := α))) (Gen.projections.interrupt.Igh.inverse (α := α) (Gen.projections.interrupt.Igh.new (α := α)))
  | "igh_o" =>
    t'1 := Gen.engine.classic_step (α := α) frame (Gen.projections.interrupt.IghO.forward (α := α) (Gen.projections.interrupt.IghO.new (α := α))) (Gen.projections.interrupt.IghO.inverse (α := α) (Gen.projections.interrupt.IghO.new (α := α)))
  | "imoll" =>
    t'1 := Gen.engine.classic_step (α := α) frame (Gen.projections.interrupt.Imoll.forward (α := α) (Gen.projections.interrupt.Imoll.new (α := α))) (Gen.projections.interrupt.Imoll.inverse (α := α) (Gen.projections.interrupt.Imoll.new (α := α)))
  | "imoll_o" =>
    t'1 := Gen.engine.classic_step (α := α) frame (Gen.projections.interrupt.ImollO.forward (α := α) (Gen.projections.interrupt.ImollO.new (α := α))) (Gen.projections.interrupt.ImollO.inverse (α := α) (Gen.projections.interrupt.ImollO.new (α := α)))
  | _ =>
    return none
  let built := t'1
  return some built

end ProjModel
