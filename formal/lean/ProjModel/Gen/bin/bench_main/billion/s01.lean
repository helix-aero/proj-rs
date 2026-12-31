-- Written by formal/extract from src/bin/support/bench_billion.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main.billion.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.billion.seconds {α : Type} [Num α] (clock : Gen.outside.Clock) (source : (Array (α × α))) (pass : ((Array (α × α)) → (Array (α × α)))) : ((α × (Array (α × α))) × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let mut buffer := source
  let (t'1, t'2) := Gen.outside.Clock.read (α := α) clock
  clock := t'2
  let start := t'1
  for index in Rs.rangeI (0 : Int) (Int.tdiv (Gen.bin.bench_main.billion.TOTAL (α := α) : Int) (Gen.bin.bench_main.billion.CHUNK (α := α) : Int)) do
    let t'4 := Gen.bin.bench_main.billion.refill (α := α) buffer source index
    buffer := t'4
    buffer := pass buffer
  let (t'5, t'6) := Gen.outside.Clock.read (α := α) clock
  clock := t'6
  return (((Gen.outside.seconds_of (α := α)) (t'5 - start), buffer), clock)

end ProjModel
