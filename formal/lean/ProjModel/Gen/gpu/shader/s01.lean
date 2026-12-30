-- Written by formal/extract from src/gpu/shader.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.device.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gpu.shader.precision_io {α : Type} [Num α] (precision : Gen.gpu.device.Precision) : String :=
  match precision with | Gen.gpu.device.Precision.DoubleFloat => "fn load_a(i: u32) -> R { let p = IN[i]; return DF(p.x, p.y); }\nfn load_b(i: u32) -> R { let p = IN[i]; return DF(p.z, p.w); }\nfn store(i: u32, v: PR) { OUT[i] = vec4<f32>(v.a.hi, v.a.lo, v.b.hi, v.b.lo); }\n" | Gen.gpu.device.Precision.Float64 => "fn load_a(i: u32) -> R { return IN[2u * i]; }\nfn load_b(i: u32) -> R { return IN[2u * i + 1u]; }\nfn store(i: u32, v: PR) { OUT[2u * i] = v.a; OUT[2u * i + 1u] = v.b; }\n"

end ProjModel
