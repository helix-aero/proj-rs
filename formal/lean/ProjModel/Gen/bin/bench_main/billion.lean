-- Written by formal/extract from src/bin/support/bench_billion.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.billion.CHUNK {α : Type} [Num α] : Int :=
  (1000000 : Int)

@[nospecialize] def Gen.bin.bench_main.billion.TOTAL {α : Type} [Num α] : Int :=
  (1000000000 : Int)

@[nospecialize] def Gen.bin.bench_main.billion.refill {α : Type} [Num α] (buffer : (Array (α × α))) (source : (Array (α × α))) (pass : Int) : (Array (α × α)) := Id.run do
  let mut buffer := buffer
  let shift := (Num.ofInt pass : α) * (1.0e-6 : α)
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat buffer.size) (Int.ofNat source.size)) do
    let t'5 := t'2
    let (lon, lat) := Rs.idx source t'2
    buffer := Rs.setIdx buffer t'5 (lon + shift, lat)
  return buffer

@[nospecialize] def Gen.bin.bench_main.billion.source {α : Type} [Num α] : (Array (α × α)) :=
  (let (geographic, _) := Gen.bin.bench_main.facade_inputs (α := α); (Rs.rangeI (0 : Int) (Gen.bin.bench_main.billion.CHUNK (α := α) : Int)).map (fun (i : Int) => Rs.idx geographic (Int.tmod i (Int.ofNat geographic.size))))

end ProjModel
