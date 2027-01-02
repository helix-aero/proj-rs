-- Written by formal/extract from src/iso19111/property.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.property.s00
import ProjModel.Gen.iso19111.property.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.property.set_identified_properties {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (properties : Gen.iso19111.property.PropertyMap) : (Except Gen.iso19111.property.InvalidValueTypeError (Gen.iso19111.model.Identified α)) := do
  let mut identified := identified
  match Gen.iso19111.property.PropertyMap.get (α := α) properties (Gen.iso19111.property.NAME_KEY (α := α) : String) with
  | some value =>
    let mut t'1 : String := default
    match value with
    | Gen.iso19111.property.PropertyValue.Text name =>
      t'1 := name
    | _ =>
      throw ((Gen.iso19111.property.InvalidValueTypeError.for_key (α := α)) (Gen.iso19111.property.NAME_KEY (α := α) : String))
    identified := ({ identified with name := t'1 } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  match Gen.iso19111.property.PropertyMap.get (α := α) properties (Gen.iso19111.property.IDENTIFIERS_KEY (α := α) : String) with
  | some value =>
    let mut t'4 : (Array Gen.iso19111.model.Identifier) := default
    match value with
    | Gen.iso19111.property.PropertyValue.Identifier identifier =>
      t'4 := #[identifier]
    | Gen.iso19111.property.PropertyValue.Array items =>
      let t'7 ← Rs.sequence (items.map (fun (item : Gen.iso19111.property.PropertyValue) => match item with | Gen.iso19111.property.PropertyValue.Identifier identifier => .ok identifier | _ => .error ((Gen.iso19111.property.InvalidValueTypeError.for_key (α := α)) (Gen.iso19111.property.IDENTIFIERS_KEY (α := α) : String))))
      t'4 := t'7
    | _ =>
      throw ((Gen.iso19111.property.InvalidValueTypeError.for_key (α := α)) (Gen.iso19111.property.IDENTIFIERS_KEY (α := α) : String))
    identified := ({ identified with identifiers := t'4 } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  match Gen.iso19111.property.PropertyMap.get (α := α) properties (Gen.iso19111.property.ALIAS_KEY (α := α) : String) with
  | some value =>
    let mut t'9 : (Array String) := default
    match value with
    | Gen.iso19111.property.PropertyValue.Text alias =>
      t'9 := #[alias]
    | Gen.iso19111.property.PropertyValue.Array items =>
      let t'12 ← Rs.sequence (items.map (fun (item : Gen.iso19111.property.PropertyValue) => match item with | Gen.iso19111.property.PropertyValue.Text alias => .ok alias | _ => .error ((Gen.iso19111.property.InvalidValueTypeError.for_key (α := α)) (Gen.iso19111.property.ALIAS_KEY (α := α) : String))))
      t'9 := t'12
    | _ =>
      throw ((Gen.iso19111.property.InvalidValueTypeError.for_key (α := α)) (Gen.iso19111.property.ALIAS_KEY (α := α) : String))
    identified := ({ identified with aliases := t'9 } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  match Gen.iso19111.property.PropertyMap.get (α := α) properties (Gen.iso19111.property.REMARKS_KEY (α := α) : String) with
  | some value =>
    let mut t'14 : String := default
    match value with
    | Gen.iso19111.property.PropertyValue.Text remarks =>
      t'14 := remarks
    | _ =>
      throw ((Gen.iso19111.property.InvalidValueTypeError.for_key (α := α)) (Gen.iso19111.property.REMARKS_KEY (α := α) : String))
    identified := ({ identified with remarks := t'14 } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  match Gen.iso19111.property.PropertyMap.get (α := α) properties (Gen.iso19111.property.DEPRECATED_KEY (α := α) : String) with
  | some value =>
    let mut t'17 : Bool := default
    match value with
    | Gen.iso19111.property.PropertyValue.Bool deprecated =>
      t'17 := deprecated
    | _ =>
      throw ((Gen.iso19111.property.InvalidValueTypeError.for_key (α := α)) (Gen.iso19111.property.DEPRECATED_KEY (α := α) : String))
    identified := ({ identified with deprecated := t'17 } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return identified

end ProjModel
