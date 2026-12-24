-- Written by formal/extract from src/projections/gridshift/geotiff/gdal.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.geotiff.samples.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.geotiff.gdal.GDAL_METADATA {α : Type} [Num α] : Int :=
  (42112 : Int)

def Gen.projections.gridshift.geotiff.gdal.GDAL_NODATA {α : Type} [Num α] : Int :=
  (42113 : Int)

structure Gen.projections.gridshift.geotiff.gdal.GdalFields (α : Type) where
  meta' : (Array ((Int × String) × String))
  scale : (Array α)
  offset : (Array α)
deriving Inhabited

def Gen.projections.gridshift.geotiff.gdal.attr {α : Type} [Num α] (tag : String) (key : String) : (Option String) := do
  let needle := key ++ "=\""
  let t'1 ← Rs.find tag (Rs.pStr needle)
  let start := t'1 + (Rs.slen needle)
  let t'2 ← Rs.find (Rs.sliceStr tag start (Rs.slen tag)) (Rs.pChar '"')
  let end' := t'2 + start
  some (Rs.sliceStr tag start end')

def Gen.projections.gridshift.geotiff.gdal.parse_gdal {α : Type} [Num α] (text : String) (spp : Int) : (Gen.projections.gridshift.geotiff.gdal.GdalFields α) := Id.run do
  let mut meta' : (Array ((Int × String) × String)) := #[]
  let mut scale := #[]
  let mut offset := #[]
  let mut rest := text
  for _ in [0:Rs.loopFuel] do
    let some start := Rs.find rest (Rs.pStr "<Item ")
      | break
    rest := Rs.sliceStr rest start (Rs.slen rest)
    let some end_tag := Rs.find rest (Rs.pChar '>')
      | break
    let some end_rel := Rs.find (Rs.sliceStr rest (end_tag + (1 : Int)) (Rs.slen rest)) (Rs.pChar '<')
      | break
    let end_value := (end_tag + (1 : Int)) + end_rel
    let tag := Rs.sliceStr rest 0 end_tag
    let value := Rs.sliceStr rest (end_tag + (1 : Int)) end_value
    let some name := (Gen.projections.gridshift.geotiff.gdal.attr (α := α)) tag "name"
      | break
    let sample := (((Gen.projections.gridshift.geotiff.gdal.attr (α := α)) tag "sample").bind (fun (text'1 : String) => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) text'1).toOption)).getD (-1 : Int)
    match (Gen.projections.gridshift.geotiff.gdal.attr (α := α)) tag "role" with
    | some role =>
      if (((role = "offset") ∨ (role = "scale")) ∧ (sample ≥ (0 : Int))) ∧ (((Option.map (fun (slot : Int) => decide (slot < spp)) (if 0 ≤ sample ∧ sample ≤ (2 ^ 64 - 1) then Except.ok sample else Except.error ()).toOption).getD false) = true) then
        if scale.isEmpty = true then
          scale := Rs.slice scale 0 spp ++ Array.replicate (spp.toNat - scale.size) (1.0 : α)
          offset := Rs.slice offset 0 spp ++ Array.replicate (spp.toNat - offset.size) (0.0 : α)
        match ((Rs.parseF value : Except Unit α), if 0 ≤ sample ∧ sample ≤ (2 ^ 64 - 1) then Except.ok sample else Except.error ()) with
        | (.ok number, .ok slot) =>
          if role = "offset" then
            offset := Rs.setIdx offset slot number
          else
            scale := Rs.setIdx scale slot number
        | _ =>
          pure ()
    | _ =>
      pure ()
    let t'2 := Rs.mapGet meta' (sample, name)
    meta' := Rs.mapPut (some (fun (a b : (Int × String)) => Ordering.then (Rs.cmpI a.1 b.1) (Rs.cmpS a.2 b.2))) meta' (sample, name) value
    rest := Rs.sliceStr rest (end_value + (1 : Int)) (Rs.slen rest)
  return ({ meta' := meta', scale := scale, offset := offset } : (Gen.projections.gridshift.geotiff.gdal.GdalFields α))

def Gen.projections.gridshift.geotiff.gdal.parse_nodata {α : Type} [Num α] (text : String) : (Option α) := do
  let text'1 := Rs.trimMatches text (Rs.pFn (fun (ch : Char) => (decide (ch = '\x00')) || (Rs.isWs ch)))
  let t'2 ← (Rs.parseF text'1 : Except Unit α).toOption
  let value := t'2
  some ((Gen.projections.gridshift.geotiff.samples.f32_from_f64 (α := α)) value)

end ProjModel
