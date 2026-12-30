-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.projstring.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json_read.Reader.build_ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Ellipsoid α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let mut identified := t'1
  if ((Gen.iso19111.json_read.contains (α := α)) object "semi_major_axis") = true then
    let t'2 ← (Gen.iso19111.json_read.get_length (α := α)) object "semi_major_axis"
    let semi_major := t'2
    let body := (Gen.iso19111.projstring.guess_body (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) semi_major)
    if ((Gen.iso19111.json_read.contains (α := α)) object "semi_minor_axis") = true then
      let t'3 ← (Gen.iso19111.json_read.get_length (α := α)) object "semi_minor_axis"
      return ({ identified := identified, semi_major := semi_major, inverse_flattening := none, semi_minor := some t'3, body := body } : (Gen.iso19111.model.Ellipsoid α))
    if ((Gen.iso19111.json_read.contains (α := α)) object "inverse_flattening") = true then
      let t'4 ← (Gen.iso19111.json_read.get_number (α := α)) object "inverse_flattening"
      return ({ identified := identified, semi_major := semi_major, inverse_flattening := some t'4, semi_minor := none, body := body } : (Gen.iso19111.model.Ellipsoid α))
    return (← ((Gen.iso19111.json_read.invalid (α := α)) "Missing semi_minor_axis or inverse_flattening" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Ellipsoid α))))
  if ((Gen.iso19111.json_read.contains (α := α)) object "radius") = true then
    let t'5 ← (Gen.iso19111.json_read.get_length (α := α)) object "radius"
    let radius := t'5
    let body := (Gen.iso19111.projstring.guess_body (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) radius)
    let t'6 ← (Gen.iso19111.json_read.get_string (α := α)) object "name"
    identified := ({ identified with name := t'6 } : (Gen.iso19111.model.Identified α))
    return ({ identified := identified, semi_major := radius, inverse_flattening := some (0.0 : α), semi_minor := none, body := body } : (Gen.iso19111.model.Ellipsoid α))
  ((Gen.iso19111.json_read.invalid (α := α)) "Missing semi_major_axis or radius" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Ellipsoid α)))

@[nospecialize] def Gen.iso19111.json_read.read_ellipsoid_object {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Ellipsoid α)) :=
  Gen.iso19111.json_read.Reader.build_ellipsoid (α := α) ({ db := some db, deformation_model := none } : (Gen.iso19111.json_read.Reader α)) object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geodetic_frame {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (dynamic : Bool) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "ellipsoid"
  let t'2 ← Gen.iso19111.json_read.Reader.build_ellipsoid (α := α) self t'1
  let ellipsoid := t'2
  let mut t'3 : (Gen.iso19111.model.PrimeMeridian α) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "prime_meridian") = true then
    let t'4 ← (Gen.iso19111.json_read.get_object (α := α)) object "prime_meridian"
    let t'5 ← Gen.iso19111.json_read.Reader.build_prime_meridian (α := α) self t'4
    t'3 := t'5
  else
    t'3 := Gen.iso19111.model.PrimeMeridian.greenwich (α := α)
  let prime_meridian := t'3
  let t'6 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let mut identified := t'6
  let t'7 ← (Gen.iso19111.json_read.Reader.anchor (α := α)) object
  identified := ({ identified with anchor := t'7 } : (Gen.iso19111.model.Identified α))
  let mut t'8 : ((Option α) × (Option String)) := default
  if dynamic = true then
    let t'9 ← (Gen.iso19111.json_read.get_number (α := α)) object "frame_reference_epoch"
    let t'10 ← Gen.iso19111.json_read.Reader.dynamic_model (α := α) self object
    t'8 := (some t'9, t'10)
  else
    let t'11 ← (Gen.iso19111.json_read.Reader.anchor_epoch (α := α)) object
    identified := ({ identified with anchor_epoch := t'11 } : (Gen.iso19111.model.Identified α))
    t'8 := (none, none)
  let (frame_epoch, deformation_model) := t'8
  return ({ identified := identified, ellipsoid := ellipsoid, prime_meridian := prime_meridian, frame_epoch := frame_epoch, deformation_model := deformation_model } : (Gen.iso19111.model.GeodeticReferenceFrame α))

end ProjModel
