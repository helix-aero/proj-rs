import ProjModel

/-!
# The oracle

Runs the cases of `formal/oracle/cases.rs` through the model over `Float` and compares every bit with what the
Rust code gave. A difference is a fault of the translation, of `Num Float`, or of what the model leaves out.
-/

open ProjModel

def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def bits (s : String) : Float := Float.ofBits (hexNat s).toUInt64

def hex (x : Float) : String :=
  let n := x.toBits.toNat
  let d := (Nat.toDigits 16 n).asString
  "".pushn '0' (16 - d.length) ++ d

def coordOf (s : String) : Gen.engine.Coord Float :=
  match s.splitOn " " with
  | [x, y, z, t] => { x := bits x, y := bits y, z := bits z, t := bits t }
  | _ => default

/-- Rust and Lean may give a NaN of another payload. -/
def same (a b : String) : Bool :=
  a == b || match a.splitOn " ", b.splitOn " " with
    | [x, y, z, t], [x', y', z', t'] =>
      [(x, x'), (y, y'), (z, z'), (t, t')].all fun (p, q) => p == q || ((bits p).isNaN && (bits q).isNaN)
    | _, _ => false

def ulps (a b : String) : Nat :=
  match a.splitOn " ", b.splitOn " " with
  | [x, y, z, _], [x', y', z', _] =>
    [(x, x'), (y, y'), (z, z')].foldl (fun m (p, q) =>
      let (p, q) := (hexNat p, hexNat q)
      max m (if p ≥ q then p - q else q - p)) 0
  | _, _ => 0

def show' (r : Except Gen.engine.TransformError (Gen.engine.Coord Float)) : String :=
  match r with
  | .ok c => s!"{hex c.x} {hex c.y} {hex c.z} {hex c.t}"
  | .error e => ((toString (repr e)).splitOn ".").getLast!

structure Tally where
  ops : Nat := 0
  opsBad : Nat := 0
  points : Nat := 0
  pointsBad : Nat := 0
  worst : Nat := 0

def main (args : List String) : IO UInt32 := do
  let file := args.head!
  let limit := ((args.drop 1).head?.bind String.toNat?).getD 60
  let text ← IO.FS.readFile file
  let mut op : Option (Gen.engine.Operation Float) := none
  let mut name := ""
  let mut t : Tally := {}
  let mut shown := 0
  let mut badHere := 0
  for line in text.splitOn "\n" do
    match line.splitOn "\t" with
    | ["create", definition, want] =>
      name := definition
      badHere := 0
      t := { t with ops := t.ops + 1 }
      match Gen.engine.Operation.create (α := Float) definition with
      | .ok o =>
        op := some o
        if want != "ok" then
          t := { t with opsBad := t.opsBad + 1 }
          op := none
          IO.println s!"CREATE\t{definition}\n  rust: {want}\n  lean: ok"
      | .error e =>
        op := none
        let got := (Gen.engine.CreateError.fmt (α := Float) e "").toOption.getD ""
        if want == "ok" || got != want then
          t := { t with opsBad := t.opsBad + 1 }
          IO.println s!"CREATE\t{definition}\n  rust: {want}\n  lean: {got}"
    | [way, c, want] =>
      if let some o := op then
        let c := coordOf c
        let r := if way == "forward" then Gen.engine.Operation.forward o c else Gen.engine.Operation.inverse o c
        let got := show' r
        t := { t with points := t.points + 1 }
        unless same want got do
          t := { t with pointsBad := t.pointsBad + 1, worst := max t.worst (ulps want got) }
          badHere := badHere + 1
          if badHere ≤ 1 && shown < limit then
            shown := shown + 1
            IO.println s!"{way}\t{name}\n  at:   {c.x} {c.y} {c.z} {c.t}\n  rust: {want}\n  lean: {got}\n  ulps: {ulps want got}"
    | _ => pure ()
  IO.println s!"operations {t.ops}, not the same {t.opsBad}; points {t.points}, not the same {t.pointsBad} (worst {t.worst} ulp)"
  return if t.opsBad == 0 && t.pointsBad == 0 then 0 else 1
