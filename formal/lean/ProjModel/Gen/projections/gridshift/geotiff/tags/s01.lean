-- Written by formal/extract from src/projections/gridshift/geotiff/tags.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.tags.unsigned_value {α : Type} [Num α] (value : (Gen.outside.Value α)) : (Except Unit Int) := do
  match value with
  | Gen.outside.Value.List items =>
    let t'2 ← Rs.okOr (Rs.getO items 0) ()
    let first := t'2
    let t'3 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Value.into_u32 (α := α) first)
    let number := t'3
    for item in Rs.slice items (1 : Int) (Int.ofNat items.size) do
      let t'4 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Value.into_u32 (α := α) item)
      if t'4 ≠ number then
        throw ()
    return number
  | other =>
    Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Value.into_u32 (α := α) other)

@[nospecialize] def Gen.projections.gridshift.geotiff.tags.optional_u32 {α : Type} [Num α] (decoder : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit ((Option Int) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.find_tag (α := α) decoder tag)
  match t'1 with
  | some value =>
    let t'2 ← (Gen.projections.gridshift.geotiff.tags.unsigned_value (α := α)) value
    return (some t'2, decoder)
  | none =>
    return (none, decoder)

@[nospecialize] def Gen.projections.gridshift.geotiff.tags.optional_f64s {α : Type} [Num α] (decoder : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit ((Option (Array α)) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.find_tag (α := α) decoder tag)
  match t'1 with
  | some value =>
    let t'2 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Value.into_f64_vec (α := α) value)
    return (some t'2, decoder)
  | none =>
    return (none, decoder)

@[nospecialize] def Gen.projections.gridshift.geotiff.tags.optional_u16s {α : Type} [Num α] (decoder : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit ((Option (Array Int)) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.find_tag (α := α) decoder tag)
  match t'1 with
  | some value =>
    let t'2 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Value.into_u16_vec (α := α) value)
    return (some t'2, decoder)
  | none =>
    return (none, decoder)

@[nospecialize] def Gen.projections.gridshift.geotiff.tags.first_unsigned {α : Type} [Num α] (decoder : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit (Int × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.find_tag (α := α) decoder tag)
  let t'2 ← Rs.okOr t'1 ()
  let value := t'2
  let t'3 ← (Gen.projections.gridshift.geotiff.tags.unsigned_value (α := α)) value
  return (t'3, decoder)

@[nospecialize] def Gen.projections.gridshift.geotiff.tags.optional_string {α : Type} [Num α] (decoder : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit ((Option String) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.find_tag (α := α) decoder tag)
  match t'1 with
  | some value =>
    let t'2 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Value.into_string (α := α) value)
    return (some t'2, decoder)
  | none =>
    return (none, decoder)

@[nospecialize] def Gen.projections.gridshift.geotiff.tags.required_u32 {α : Type} [Num α] (decoder : Gen.outside.Decoder) (tag : Gen.outside.Tag) : (Except Unit (Int × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let t'3 := Gen.projections.gridshift.geotiff.tags.first_unsigned (α := α) decoder tag
  match t'3 with
  | .ok (t'1, t'2) =>
    decoder := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, decoder)

end ProjModel
