-- Written by formal/extract from src/iso19111/shared.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.shared.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.shared.REGISTERED {α : Type} [Num α] : (Array (Gen.iso19111.model.Crs α)) :=
  #[]

@[nospecialize] def Gen.iso19111.shared.is_registered {α : Type} [Num α] : Bool :=
  (fun (registered : (Array (Gen.iso19111.model.Crs α))) => !registered.isEmpty) (Gen.iso19111.shared.REGISTERED (α := α) : (Array (Gen.iso19111.model.Crs α)))

@[nospecialize] def Gen.iso19111.shared.enter {α : Type} [Num α] (crs : (Array (Gen.iso19111.model.Crs α))) : Gen.iso19111.shared.Scope :=
  ((fun (registered : (Array (Gen.iso19111.model.Crs α))) => (Id.run do
          let mut registered'1 := registered
          let registered_before := Int.ofNat registered'1.size
          registered'1 := registered'1 ++ crs
          return ({ registered_before := registered_before } : Gen.iso19111.shared.Scope))) (Gen.iso19111.shared.REGISTERED (α := α) : (Array (Gen.iso19111.model.Crs α))))

@[nospecialize] def Gen.iso19111.shared.ArcCrs_share {α : Type} [Num α] (this : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  this

@[nospecialize] def Gen.iso19111.shared.Scope.drop {α : Type} [Num α] (self : Gen.iso19111.shared.Scope) : Gen.iso19111.shared.Scope := Id.run do
  let mut self := self
  return self

@[nospecialize] def Gen.iso19111.shared.ref_ArcCrs_share {α : Type} [Num α] (this : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  this

@[nospecialize] def Gen.iso19111.shared.ref_Crs_share {α : Type} [Num α] (this : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  this

end ProjModel
