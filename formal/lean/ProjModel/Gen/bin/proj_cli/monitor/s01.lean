-- Written by formal/extract from src/bin/support/proj_monitor.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.proj_cli.monitor.push_list {α : Type} [Num α] (out : String) (items : (Array Gen.engine.ParamUse)) : String := Id.run do
  let mut out := out
  let LINE_LEN : Int := (72 : Int)
  out := out.push '#'
  let mut n := (1 : Int)
  for item in items do
    let l := (Rs.slen item.text) + (1 : Int)
    if (n + l) > LINE_LEN then
      out := out ++ "\n#"
      n := (2 : Int)
    out := out ++ " +"
    out := out ++ item.text
    n := n + l
  if n > (1 : Int) then
    out := out.push '\n'
  return out

end ProjModel
