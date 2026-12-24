//! The items written by hand in Lean, because Rust says them with a trait object, a string parser or a
//! generic wrapper. Each replaces the Rust item of the same path; `docs` in `formal/README.md`.

pub struct Hand {
    pub module: &'static [&'static str],
    pub name: &'static str,
    /// Items it uses, as `module::name` seen from its own module.
    pub deps: &'static [&'static str],
    pub lean: &'static str,
}

pub const HAND: &[Hand] = &[
    Hand {
        module: &["engine"],
        name: "Step",
        deps: &["Coord", "TransformError", "IoKind"],
        lean: r#"/-- `dyn Step`: a built operation is what it computes. -/
structure HERE.Step (α : Type) where
  forward : HERE.Coord α → Except HERE.TransformError (HERE.Coord α)
  inverse : HERE.Coord α → Except HERE.TransformError (HERE.Coord α)
  input_kind : HERE.IoKind := default
  output_kind : HERE.IoKind := default
  computes_height : Bool := false
instance {α : Type} : Inhabited (HERE.Step α) :=
  ⟨{ forward := fun _ => .error default, inverse := fun _ => .error default }⟩"#,
    },
    Hand {
        module: &["engine"],
        name: "classic_step",
        deps: &["Step", "Frame", "prepare_forward", "finish_angular"],
        lean: r#"/-- `impl Step for Classic<K>`: the frame around a kernel. -/
def HERE.classic_step {α : Type} [Num α] (frame : HERE.Frame α)
    (fwd inv : α → α → Except HERE.TransformError (α × α)) : HERE.Step α where
  forward coord := do
    if Num.isNan coord.x || Num.isNan coord.y then
      return { x := Num.nan, y := Num.nan, z := coord.z, t := coord.t }
    let (lam, phi) ← HERE.prepare_forward (α := α) frame coord.x coord.y
    let (x, y) ← fwd lam phi
    return {
      x := frame.fr_meter * (frame.earth.a * x + frame.x0)
      y := frame.fr_meter * (frame.earth.a * y + frame.y0)
      z := frame.vfr_meter * (coord.z + frame.z0)
      t := coord.t }
  inverse coord := do
    if Num.isNan coord.x || Num.isNan coord.y then
      return { x := Num.nan, y := Num.nan, z := coord.z, t := coord.t }
    let x := (frame.to_meter * coord.x - frame.x0) * frame.earth.ra
    let y := (frame.to_meter * coord.y - frame.y0) * frame.earth.ra
    let (lam, phi) ← inv x y
    let (lam, phi) := HERE.finish_angular (α := α) frame lam phi
    return { x := lam, y := phi, z := frame.vto_meter * coord.z - frame.z0, t := coord.t }
  input_kind := .Angular
  output_kind := .Projected"#,
    },
];
