-- Written by formal/extract from src/proj/convert_iter.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.convert_iter.s00
import ProjModel.Gen.proj.convert_iter.s06
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s18

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.convert_iter.ConvertIter.refill {α : Type} [Num α] (self : (Gen.proj.convert_iter.ConvertIter α)) : (Bool × (Gen.proj.convert_iter.ConvertIter α)) := Id.run do
  let mut self := self
  self := ({ self with small_next := (0 : Int) } : (Gen.proj.convert_iter.ConvertIter α))
  self := ({ self with small_len := (0 : Int) } : (Gen.proj.convert_iter.ConvertIter α))
  for slot in Rs.rangeI (0 : Int) (Gen.proj.SMALL_BATCH (α := α) : Int) do
    if self.points.isEmpty = true then
      break
    let t'1 := (0 : Int)
    let t'2 := Rs.idx self.points t'1
    self := ({ self with points := self.points.eraseIdxIfInBounds t'1.toNat } : (Gen.proj.convert_iter.ConvertIter α))
    self := ({ self with small := Rs.setIdx self.small slot (some t'2) } : (Gen.proj.convert_iter.ConvertIter α))
    self := ({ self with small_len := self.small_len + (1 : Int) } : (Gen.proj.convert_iter.ConvertIter α))
  if self.small_len = (0 : Int) then
    return (false, self)
  if self.small_len < (Gen.proj.SMALL_BATCH (α := α) : Int) then
    return (true, self)
  self := ({ self with block := #[] } : (Gen.proj.convert_iter.ConvertIter α))
  self := ({ self with originals := #[] } : (Gen.proj.convert_iter.ConvertIter α))
  self := ({ self with small_len := (0 : Int) } : (Gen.proj.convert_iter.ConvertIter α))
  for slot in Rs.rangeI (0 : Int) (Gen.proj.SMALL_BATCH (α := α) : Int) do
    match Rs.idx self.small slot with
    | some point =>
      let t'5 := slot
      self := ({ self with originals := self.originals.push point } : (Gen.proj.convert_iter.ConvertIter α))
      self := ({ self with block := self.block.push point } : (Gen.proj.convert_iter.ConvertIter α))
    | _ =>
      let t'8 := slot
      pure ()
    self := ({ self with small := Rs.setIdx self.small slot none } : (Gen.proj.convert_iter.ConvertIter α))
  let more := Rs.imin (Int.ofNat self.points.size) ((Gen.proj.convert_iter.BLOCK (α := α) : Int) - (Gen.proj.SMALL_BATCH (α := α) : Int))
  for point in Rs.slice self.points (0 : Int) more do
    self := ({ self with originals := self.originals.push point } : (Gen.proj.convert_iter.ConvertIter α))
    self := ({ self with block := self.block.push point } : (Gen.proj.convert_iter.ConvertIter α))
  self := ({ self with points := Rs.slice self.points more (Int.ofNat self.points.size) } : (Gen.proj.convert_iter.ConvertIter α))
  let mut converted := self.block
  let mut t'9 : (Array (Except Gen.proj.ProjError (α × α))) := default
  let t'12 := Gen.proj.Proj.convert_array (α := α) self.proj converted
  match t'12 with
  | .ok (t'10, t'11) =>
    converted := t'11
  | .error _ => pure ()
  if (Except.map (fun x => x.1) t'12).toOption.isSome = true then
    self := ({ self with block := #[] } : (Gen.proj.convert_iter.ConvertIter α))
    t'9 := converted.map (fun (point : (α × α)) => .ok point)
  else
    t'9 := self.originals.map (fun (point : (α × α)) => Gen.proj.Proj.convert (α := α) self.proj point)
  self := ({ self with out := t'9 } : (Gen.proj.convert_iter.ConvertIter α))
  return (true, self)

@[nospecialize] def Gen.proj.convert_iter.ConvertIter.next {α : Type} [Num α] (self : (Gen.proj.convert_iter.ConvertIter α)) : ((Option (Except Gen.proj.ProjError (α × α))) × (Gen.proj.convert_iter.ConvertIter α)) := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (self.out.isEmpty = true) then
      let t'1 := (0 : Int)
      let t'2 := Rs.idx self.out t'1
      self := ({ self with out := self.out.eraseIdxIfInBounds t'1.toNat } : (Gen.proj.convert_iter.ConvertIter α))
      return (some t'2, self)
    if self.small_next < self.small_len then
      let point := Rs.idx self.small self.small_next
      self := ({ self with small := Rs.setIdx self.small self.small_next none } : (Gen.proj.convert_iter.ConvertIter α))
      self := ({ self with small_next := self.small_next + (1 : Int) } : (Gen.proj.convert_iter.ConvertIter α))
      match point with
      | some point'3 =>
        return (some (Gen.proj.Proj.convert (α := α) self.proj point'3), self)
      | _ =>
        pure ()
      continue
    let (t'6, t'7) := Gen.proj.convert_iter.ConvertIter.refill (α := α) self
    self := t'7
    if ¬ (t'6 = true) then
      return (none, self)
  return default

end ProjModel
