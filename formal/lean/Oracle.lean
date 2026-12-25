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

def unescape (s : String) : String := Id.run do
  let mut out := ""
  let mut slash := false
  for c in s.toList do
    if slash then
      out := out.push (if c == 'n' then '\n' else if c == 't' then '\t' else c)
      slash := false
    else if c == '\\' then slash := true
    else out := out.push c
  return out

/-- What `cases.rs` writes of a `projinfo` run. -/
@[noinline, nospecialize] def report (num : Num Float) (words : String) : String :=
  let r := @Gen.projinfo.command Float num (words.splitOn "\x1f").toArray none
  let status := match r.status with
    | .Success => "Success"
    | .Failure => "Failure"
  let lines (a : Array String) := "\n".intercalate a.toList
  s!"{status}\n{r.output}\n--\n{lines r.warnings}\n--\n{lines r.errors}"

/-- The first line that is not the same. -/
def firstDifference (a b : String) : String × String :=
  let rec go : List String → List String → String × String
    | x :: xs, y :: ys => if x == y then go xs ys else (x, y)
    | x :: _, [] => (x, "<end>")
    | [], y :: _ => ("<end>", y)
    | [], [] => ("", "")
  go (a.splitOn "\n") (b.splitOn "\n")

structure Tally where
  ops : Nat := 0
  opsBad : Nat := 0
  points : Nat := 0
  pointsBad : Nat := 0
  worst : Nat := 0
  runs : Nat := 0
  runsBad : Nat := 0

/-- `num` is a variable here, or the compiler would specialize the whole model to `Float`. -/
@[noinline, nospecialize] def run (num : Num Float) (args : List String) : IO UInt32 := do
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
      match @Gen.engine.Operation.create Float num definition with
      | .ok o =>
        op := some o
        if want != "ok" then
          t := { t with opsBad := t.opsBad + 1 }
          op := none
          IO.println s!"CREATE\t{definition}\n  rust: {want}\n  lean: ok"
      | .error e =>
        op := none
        let got := (@Gen.engine.CreateError.fmt Float num e "").toOption.getD ""
        if want == "ok" || got != want then
          t := { t with opsBad := t.opsBad + 1 }
          IO.println s!"CREATE\t{definition}\n  rust: {want}\n  lean: {got}"
    | ["projinfo", words, want] =>
      let words := unescape words
      let got := report num words
      let want := unescape want
      t := { t with runs := t.runs + 1 }
      if got != want then
        t := { t with runsBad := t.runsBad + 1 }
        if shown < limit then
          shown := shown + 1
          let (r, l) := firstDifference want got
          IO.println s!"PROJINFO\t{words.replace "\x1f" " "}\n  rust: {r}\n  lean: {l}"
          if (← IO.getEnv "PROJ_FORMAL_WHOLE").isSome then IO.println got
    | [way, c, want] =>
      if let some o := op then
        let c := coordOf c
        let r := if way == "forward" then @Gen.engine.Operation.forward Float num o c else @Gen.engine.Operation.inverse Float num o c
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
  if t.runs > 0 then IO.println s!"projinfo runs {t.runs}, not the same {t.runsBad}"
  return if t.opsBad == 0 && t.pointsBad == 0 && t.runsBad == 0 then 0 else 1

def main (args : List String) : IO UInt32 := run inferInstance args
