-- Written by formal/extract from src/transform.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.transform.TransformError where
  | ProjCreateError (f0 : Gen.proj.ProjCreateError)
  | ProjError (f0 : Gen.proj.ProjError)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.transform.TransformError.code {α : Type} [Num α] (self : Gen.transform.TransformError) : Int :=
  match self with | Gen.transform.TransformError.ProjCreateError error => Gen.proj.ProjCreateError.code (α := α) error | Gen.transform.TransformError.ProjError error => Gen.proj.ProjError.code (α := α) error

@[nospecialize] def Gen.transform.TransformError.fmt {α : Type} [Num α] (self : Gen.transform.TransformError) (formatter : String) : (Except Unit String) := do
  let mut formatter := formatter
  match self with
  | Gen.transform.TransformError.ProjCreateError error =>
    let t'4 := Gen.proj.ProjCreateError.fmt (α := α) error formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | Gen.transform.TransformError.ProjError error =>
    let t'8 := Gen.proj.ProjError.fmt (α := α) error formatter
    match t'8 with
    | .ok t'7 =>
      formatter := t'7
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return formatter

@[nospecialize] def Gen.transform.TransformError.from_ProjCreateError {α : Type} [Num α] (error : Gen.proj.ProjCreateError) : Gen.transform.TransformError :=
  Gen.transform.TransformError.ProjCreateError error

@[nospecialize] def Gen.transform.TransformError.from_ProjError {α : Type} [Num α] (error : Gen.proj.ProjError) : Gen.transform.TransformError :=
  Gen.transform.TransformError.ProjError error

end ProjModel
