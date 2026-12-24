-- Written by formal/extract from src/projections/sch.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.sch

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "sch" then (some #["plat_0", "plon_0", "phdg_0", "h_0"]) else none

structure Sch (α : Type) where
  frame : (Gen.engine.Frame α)
  sphere : (Gen.ellipsoid.Ellipsoid α)
  rcurv : α
  offset : (Array α)
  rot : (Array α)
deriving Inhabited

def Sch.computes_height {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Bool :=
  true

def Sch.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Sch.input_kind {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Sch.output_kind {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

end Gen.projections.sch

end ProjModel
