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
        name: "CreateError",
        deps: &[],
        lean: r#"/-- `CreateError`: PROJ's code when the Rust code gives one, and a text. Interpolated texts are cut. -/
structure CreateError where
  code : Int
  text : String
deriving Inhabited, Repr, DecidableEq
def CreateError.UnknownProj (s : String) : CreateError := ⟨-1, "unknown +proj=" ++ s⟩
def CreateError.UnknownParameter (s : String) : CreateError := ⟨-2, "unknown parameter +" ++ s⟩
def CreateError.IllegalValue (s : String) : CreateError := ⟨-3, "illegal value for +" ++ s⟩
def CreateError.MissingArgument (s : String) : CreateError := ⟨-4, "missing +" ++ s⟩
def CreateError.Unsupported (s : String) : CreateError := ⟨-5, s ++ " is not built"⟩
def CreateError.NoInverse (s : String) : CreateError := ⟨-6, s⟩
def CreateError.NoShape : CreateError := ⟨-7, "Must specify ellipsoid or sphere"⟩
def CreateError.Syntax (s : String) : CreateError := ⟨-8, s⟩
def CreateError.rejected (code : Int) (s : String) : CreateError := ⟨code, s⟩
def CreateError.illegal (s : String) : CreateError := ⟨1027, s⟩
def CreateError.missing (s : String) : CreateError := ⟨1026, s⟩
def CreateError.file (s : String) : CreateError := ⟨1029, s⟩"#,
    },
    Hand {
        module: &["engine"],
        name: "Params",
        deps: &["CreateError"],
        lean: r#"/-- The parameters of one step after the text is read: the first visible token of each key, and the number
its text gives (`none` in `num` when the text is not one). The text parser is modelled in `ProjModel/Text`. -/
structure Param (α : Type) where
  key : String
  value : Option String
  num : Option α := none
  rad : Option α := none
deriving Inhabited
abbrev Params (α : Type) := Array (Param α)
def Params.find {α : Type} (p : Params α) (key : String) : Option (Param α) := p.find? (·.key == key)
def Params.text {α : Type} (p : Params α) (key : String) : Option String := (Params.find p key).bind (·.value)
def Params.contains {α : Type} (p : Params α) (key : String) : Bool := (Params.find p key).isSome
def Params.flag {α : Type} (p : Params α) (key : String) : Bool :=
  Params.contains p key
def Params.number {α : Type} (p : Params α) (key : String) : Except CreateError (Option α) :=
  match Params.find p key with
  | none => .ok none
  | some q => match q.value with
    | none => .ok none
    | some _ => match q.num with
      | some x => .ok (some x)
      | none => .error (CreateError.IllegalValue key)
def Params.radians {α : Type} (p : Params α) (key : String) : Except CreateError (Option α) :=
  match Params.find p key with
  | none => .ok none
  | some q => match q.value with
    | none => .ok none
    | some _ => match q.rad with
      | some x => .ok (some x)
      | none => .error (CreateError.IllegalValue key)
def Params.integer {α : Type} (p : Params α) (key : String) : Except CreateError (Option Int) :=
  match Params.text p key with
  | none => .ok none
  | some v => match (if v.startsWith "+" then (v.drop 1).toString else v).toInt? with
    | some x => .ok (some x)
    | none => .error (CreateError.IllegalValue key)"#,
    },
    Hand {
        module: &["engine"],
        name: "Step",
        deps: &["Coord", "TransformError", "IoKind"],
        lean: r#"/-- `dyn Step`: a built operation is what it computes. -/
structure Step (α : Type) where
  forward : Coord α → Except TransformError (Coord α)
  inverse : Coord α → Except TransformError (Coord α)
  input_kind : IoKind := default
  output_kind : IoKind := default
  computes_height : Bool := false
instance {α : Type} : Inhabited (Step α) :=
  ⟨{ forward := fun _ => .error default, inverse := fun _ => .error default }⟩"#,
    },
    Hand {
        module: &["engine"],
        name: "classic_step",
        deps: &["Step", "Frame", "prepare_forward", "finish_angular"],
        lean: r#"/-- `impl Step for Classic<K>`: the frame around a kernel. -/
def classic_step {α : Type} [Num α] (frame : Frame α)
    (fwd inv : α → α → Except TransformError (α × α)) : Step α where
  forward coord := do
    if Num.isNan coord.x || Num.isNan coord.y then
      return { x := Num.nan, y := Num.nan, z := coord.z, t := coord.t }
    let (lam, phi) ← prepare_forward (α := α) frame coord.x coord.y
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
    let (lam, phi) := finish_angular (α := α) frame lam phi
    return { x := lam, y := phi, z := frame.vto_meter * coord.z - frame.z0, t := coord.t }
  input_kind := .Angular
  output_kind := .Projected"#,
    },
];
