-- Written by formal/extract from src/gpu/shader.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.gpu.program
import ProjModel.Gen.gpu.shader.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gpu.shader.konst {α : Type} [Num α] (precision : Gen.gpu.device.Precision) (value : α) : String :=
  match precision with | Gen.gpu.device.Precision.Float64 => "(" ++ ((Gen.outside.exponent_form (α := α)) value) ++ "lf)" | Gen.gpu.device.Precision.DoubleFloat => (let (hi, lo) := (Gen.gpu.shader.split (α := α)) value; "DF(" ++ ((Gen.outside.exponent_form (α := α)) hi) ++ ", " ++ ((Gen.outside.exponent_form (α := α)) lo) ++ ")")

@[nospecialize] def Gen.gpu.shader.horner {α : Type} [Num α] (precision : Gen.gpu.device.Precision) (name : String) (coefficients : (Array α)) (var : String) : String := Id.run do
  let last := (Int.ofNat coefficients.size) - (1 : Int)
  let mut out := "    var " ++ name ++ " = " ++ ((Gen.gpu.shader.konst (α := α)) precision (Rs.idx coefficients last)) ++ ";\n"
  for j in (Rs.rangeI (0 : Int) last).reverse do
    out := out ++ ("    " ++ name ++ " = ad(ml(" ++ name ++ ", " ++ var ++ "), " ++ ((Gen.gpu.shader.konst (α := α)) precision (Rs.idx coefficients j)) ++ ");\n")
  return out

@[nospecialize] def Gen.gpu.shader.konst_part {α : Type} [Num α] (precision : Gen.gpu.device.Precision) (part : α) : String :=
  match precision with | Gen.gpu.device.Precision.Float64 => "(" ++ ((Gen.outside.exponent_form (α := α)) part) ++ "lf)" | Gen.gpu.device.Precision.DoubleFloat => "DF(" ++ ((Gen.outside.exponent_form (α := α)) part) ++ ", 0.0)"

@[nospecialize] def Gen.gpu.shader.generated {α : Type} [Num α] (precision : Gen.gpu.device.Precision) : String := Id.run do
  let mut s : String := ""
  for (opcode, name) in (Gen.gpu.program.Opcode.ALL (α := α) : (Array (Gen.gpu.program.Opcode × String))) do
    s := s ++ ("const " ++ name ++ ": u32 = " ++ (toString (Gen.gpu.program.Opcode.code (α := α) opcode)) ++ "u;\n")
  let named := #[("k_pi", (Num.pi : α)), ("k_tau", (Rs.tau : α)), ("k_halfpi", (Rs.fracPi2 : α)), ("k_third", (1.0 : α) / (3.0 : α)), ("k_fifth", (0.2 : α)), ("k_adj", (Num.pi : α) + (1.0e-12 : α)),
    ("k_merc_lim", match precision with | Gen.gpu.device.Precision.DoubleFloat => Rs.toRadians (85.1 : α) | Gen.gpu.device.Precision.Float64 => (Rs.fracPi2 : α) - (1.0e-9 : α)), ("k_ce_limit", (2.623395162778 : α)), ("k_eps10", (1.0e-10 : α)), ("k_tmax", (2.0 : α) / (Num.sqrt (Num.epsilon : α)))]
  for (name, value) in named do
    s := s ++ ("fn " ++ name ++ "() -> R { return " ++ ((Gen.gpu.shader.konst (α := α)) precision value) ++ "; }\n")
  for (name, high, low) in #[("pio2", (1.5707963267948966 : α), (6.123233995736766e-17 : α)), ("ln2", (0.6931471805599453 : α), (2.3190468138462996e-17 : α))] do
    let (a, b, c) := (Gen.gpu.shader.split3 (α := α)) high low
    for (letter, part) in #[("a", a), ("b", b), ("c", c)] do
      s := s ++ ("fn k_" ++ name ++ "_" ++ letter ++ "() -> R { return " ++ ((Gen.gpu.shader.konst_part (α := α)) precision part) ++ "; }\n")
  let alternating := fun (first : Int) => (Rs.rangeI (0 : Int) (8 : Int)).map (fun (j : Int) => (let sign := if (Int.tmod j (2 : Int)) = (0 : Int) then (-1.0 : α) else (1.0 : α); sign / ((Gen.gpu.shader.factorial (α := α)) (((2 : Int) * j) + first))))
  s := s ++ "fn poly_sc(r: R) -> SC {\n    let r2 = ml(r, r);\n"
  s := s ++ ((Gen.gpu.shader.horner (α := α)) precision "qs" (alternating (3 : Int)) "r2")
  s := s ++ ((Gen.gpu.shader.horner (α := α)) precision "qc" (alternating (2 : Int)) "r2")
  s := s ++ "    return SC(ad(r, ml(ml(r, r2), qs)), ad(c(1.0), ml(r2, qc)));\n}\n"
  let exp_coefficients := (Rs.rangeI (0 : Int) ((13 : Int) + 1)).map (fun (n : Int) => (1.0 : α) / ((Gen.gpu.shader.factorial (α := α)) n))
  s := s ++ "fn poly_exp(r: R) -> R {\n"
  s := s ++ ((Gen.gpu.shader.horner (α := α)) precision "q" exp_coefficients "r")
  s := s ++ "    return q;\n}\n"
  return s

@[nospecialize] def Gen.gpu.shader.precision_io {α : Type} [Num α] (precision : Gen.gpu.device.Precision) : String :=
  match precision with | Gen.gpu.device.Precision.DoubleFloat => "fn load_a(i: u32) -> R { let p = IN[i]; return DF(p.x, p.y); }\nfn load_b(i: u32) -> R { let p = IN[i]; return DF(p.z, p.w); }\nfn store(i: u32, v: PR) { OUT[i] = vec4<f32>(v.a.hi, v.a.lo, v.b.hi, v.b.lo); }\n" | Gen.gpu.device.Precision.Float64 => "fn load_a(i: u32) -> R { return IN[2u * i]; }\nfn load_b(i: u32) -> R { return IN[2u * i + 1u]; }\nfn store(i: u32, v: PR) { OUT[2u * i] = v.a; OUT[2u * i + 1u] = v.b; }\n"

@[nospecialize] def Gen.gpu.shader.source {α : Type} [Num α] (precision : Gen.gpu.device.Precision) (product : Gen.gpu.shader.Product) : String := Id.run do
  let mut s : String := ""
  s := s ++ (match precision with | Gen.gpu.device.Precision.DoubleFloat => Rs.fromUtf8Lossy ((Rs.World.files "src/gpu/wgsl/bindings_df.wgsl").getD #[]) | Gen.gpu.device.Precision.Float64 => Rs.fromUtf8Lossy ((Rs.World.files "src/gpu/wgsl/bindings_f64.wgsl").getD #[]))
  s := s ++ (match precision with | Gen.gpu.device.Precision.DoubleFloat => Rs.fromUtf8Lossy ((Rs.World.files "src/gpu/wgsl/prelude_df.wgsl").getD #[]) | Gen.gpu.device.Precision.Float64 => Rs.fromUtf8Lossy ((Rs.World.files "src/gpu/wgsl/prelude_f64.wgsl").getD #[]))
  s := s ++ ((Gen.gpu.shader.generated (α := α)) precision)
  if precision = Gen.gpu.device.Precision.DoubleFloat then
    s := s ++ (match product with | Gen.gpu.shader.Product.Fma => "fn two_prod(a: f32, b: f32) -> DF { let p = bar(a * b); return DF(p, fma(a, b, -p)); }\n" | Gen.gpu.shader.Product.Dekker => "fn two_prod(a: f32, b: f32) -> DF { return two_prod_dekker(a, b); }\n")
  s := s ++ ((Gen.gpu.shader.precision_io (α := α)) precision)
  s := s ++ (Rs.fromUtf8Lossy ((Rs.World.files "src/gpu/wgsl/interpreter.wgsl").getD #[]))
  if precision = Gen.gpu.device.Precision.DoubleFloat then
    s := s ++ (Rs.fromUtf8Lossy ((Rs.World.files "src/gpu/wgsl/canary_df.wgsl").getD #[]))
  return s

end ProjModel
