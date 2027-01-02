-- Written by formal/extract from src/bin/support/libproj_timer.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.bin.bench_main.libproj_timer.Timer where
  child : Gen.outside.Stream
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.bench_main.libproj_timer.Timer.ask {α : Type} [Num α] (self : Gen.bin.bench_main.libproj_timer.Timer) (command : String) (points : (Array (α × α))) : ((Array α) × Gen.bin.bench_main.libproj_timer.Timer) := Id.run do
  let mut self := self
  let mut bytes := Rs.bytes (command ++ "\n")
  for (x, y) in points do
    bytes := bytes ++ ((Gen.outside.number_bytes (α := α)) x)
    bytes := bytes ++ ((Gen.outside.number_bytes (α := α)) y)
  let t'3 := Gen.outside.Stream.write_all (α := α) self.child bytes
  match t'3 with
  | .ok t'2 =>
    self := ({ self with child := t'2 } : Gen.bin.bench_main.libproj_timer.Timer)
  | .error _ => pure ()
  let mut line : String := ""
  let t'7 := Gen.outside.Stream.read_line (α := α) self.child line
  match t'7 with
  | .ok (t'4, t'5, t'6) =>
    self := ({ self with child := t'5 } : Gen.bin.bench_main.libproj_timer.Timer)
    line := t'6
  | .error _ => pure ()
  let numbers : String := (Rs.stripPrefix line (Rs.pStr "ok ")).getD default
  return ((Rs.words numbers).map (fun (number : String) => (Rs.parseF number : Except Unit α).toOption.getD default), self)

@[nospecialize] def Gen.bin.bench_main.libproj_timer.Timer.points {α : Type} [Num α] (self : Gen.bin.bench_main.libproj_timer.Timer) (count : Int) : ((Array (α × α)) × Gen.bin.bench_main.libproj_timer.Timer) := Id.run do
  let mut self := self
  let t'3 := Gen.outside.Stream.read_exact_len (α := α) self.child (count * (16 : Int))
  match t'3 with
  | .ok (t'1, t'2) =>
    self := ({ self with child := t'2 } : Gen.bin.bench_main.libproj_timer.Timer)
  | .error _ => pure ()
  let bytes : (Array Int) := (Except.map (fun x => x.1) t'3).toOption.getD default
  let value := fun (at' : Int) => (Num.ofBits (Rs.leInt (Rs.slice bytes at' (at' + (8 : Int)))) : α)
  return ((Rs.rangeI (0 : Int) count).map (fun (pair : Int) => (value ((16 : Int) * pair), value (((16 : Int) * pair) + (8 : Int)))), self)

@[nospecialize] def Gen.bin.bench_main.libproj_timer.Timer.facade {α : Type} [Num α] (self : Gen.bin.bench_main.libproj_timer.Timer) (from' : String) (to : String) (points : (Array (α × α))) : ((α × α × (Array (α × α))) × Gen.bin.bench_main.libproj_timer.Timer) := Id.run do
  let mut self := self
  let command := "facade " ++ (toString (Int.ofNat points.size)) ++ " " ++ from' ++ " " ++ to
  let (t'1, t'2) := Gen.bin.bench_main.libproj_timer.Timer.ask (α := α) self command points
  self := t'2
  let times := t'1
  let (t'3, t'4) := Gen.bin.bench_main.libproj_timer.Timer.points (α := α) self (Int.ofNat points.size)
  self := t'4
  let images := t'3
  return ((Rs.idx times (0 : Int), Rs.idx times (1 : Int), images), self)

@[nospecialize] def Gen.bin.bench_main.libproj_timer.Timer.start {α : Type} [Num α] : Gen.bin.bench_main.libproj_timer.Timer :=
  (let child := ((Gen.outside.Stream.start (α := α)) ((Rs.World.builtWith "PROJ_RS_LIBPROJ_TIMER").getD "")).toOption.getD default; ({ child := child } : Gen.bin.bench_main.libproj_timer.Timer))

inductive Gen.bin.bench_main.libproj_timer.UtmCheck where
  | Check
  | Skip
deriving Inhabited, Repr, DecidableEq
def Gen.bin.bench_main.libproj_timer.UtmCheck.toIdx : Gen.bin.bench_main.libproj_timer.UtmCheck → Int
  | .Check => 0
  | .Skip => 1

@[nospecialize] def Gen.bin.bench_main.libproj_timer.Timer.pipeline {α : Type} [Num α] (self : Gen.bin.bench_main.libproj_timer.Timer) (definition : String) (check : Gen.bin.bench_main.libproj_timer.UtmCheck) (points : (Array (α × α))) : (α × Gen.bin.bench_main.libproj_timer.Timer) := Id.run do
  let mut self := self
  let command := "pipeline " ++ (toString (Int.ofNat points.size)) ++ " " ++ (toString (if (decide (check = Gen.bin.bench_main.libproj_timer.UtmCheck.Check)) then (1 : Int) else 0)) ++ " " ++ definition
  let (t'1, t'2) := Gen.bin.bench_main.libproj_timer.Timer.ask (α := α) self command points
  self := t'2
  return (Rs.idx t'1 (0 : Int), self)

@[nospecialize] def Gen.bin.bench_main.libproj_timer.Timer.billion {α : Type} [Num α] (self : Gen.bin.bench_main.libproj_timer.Timer) (from' : String) (to : String) (total : Int) (source : (Array (α × α))) : ((α × α × (Array (α × α))) × Gen.bin.bench_main.libproj_timer.Timer) := Id.run do
  let mut self := self
  let command := "billion " ++ (toString (Int.ofNat source.size)) ++ " " ++ (toString total) ++ " " ++ from' ++ " " ++ to
  let (t'1, t'2) := Gen.bin.bench_main.libproj_timer.Timer.ask (α := α) self command source
  self := t'2
  let times := t'1
  let (t'3, t'4) := Gen.bin.bench_main.libproj_timer.Timer.points (α := α) self (Int.ofNat source.size)
  self := t'4
  let images := t'3
  return ((Rs.idx times (0 : Int), Rs.idx times (1 : Int), images), self)

@[nospecialize] def Gen.bin.bench_main.libproj_timer.Timer.drop {α : Type} [Num α] (self : Gen.bin.bench_main.libproj_timer.Timer) : Gen.bin.bench_main.libproj_timer.Timer := Id.run do
  let mut self := self
  self := ({ self with child := ({ self.child with sent := ({ self.child.sent with open' := false } : Gen.outside.Sink) } : Gen.outside.Stream) } : Gen.bin.bench_main.libproj_timer.Timer)
  return self

end ProjModel
