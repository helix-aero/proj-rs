-- Written by formal/extract from src/datadir.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.datadir

inductive Os where
  | Windows
  | Apple
  | Unix
deriving Inhabited, Repr, DecidableEq
def Os.toIdx : Os → Int
  | .Windows => 0
  | .Apple => 1
  | .Unix => 2

def relative_share_proj_for {α : Type} [Num α] (module' : String) (os : Gen.datadir.Os) : String := Id.run do
  let windows := decide (os = Gen.datadir.Os.Windows)
  let separator := if windows = true then '\\' else '/'
  let mut out := module'
  if ¬ (windows = true) then
    out := Rs.replace out (Rs.pStr "/bin/../") "/"
    match Rs.stripPrefix out (Rs.pStr "./") with
    | .some rest =>
      out := rest
    | _ =>
      pure ()
  let .some position := Rs.rfind out (Rs.pChar separator)
    | return "../share/proj"
  out := if position < Rs.slen out then Rs.sliceStr out 0 position else out
  let .some position := Rs.rfind out (Rs.pChar separator)
    | return "share/proj"
  out := if position < Rs.slen out then Rs.sliceStr out 0 position else out
  out := out ++ "/share/proj"
  return out

end Gen.datadir

end ProjModel
