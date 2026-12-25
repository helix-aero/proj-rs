-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.info.Corner (α : Type) where
  lon : α
  lat : α
deriving Inhabited

@[nospecialize] def Gen.info.Corner.beq {α : Type} [Num α] (a b : (Gen.info.Corner α)) : Bool :=
  (decide (Num.eq a.lon b.lon)) && (decide (Num.eq a.lat b.lat))

structure Gen.info.GridFileInfo (α : Type) where
  gridname : String
  filename : (Option String)
  format : String
  n_lon : Int
  n_lat : Int
  cs_lon : α
  cs_lat : α
  lower_left : (Gen.info.Corner α)
  upper_right : (Gen.info.Corner α)
deriving Inhabited

@[nospecialize] def Gen.info.GridFileInfo.beq {α : Type} [Num α] (a b : (Gen.info.GridFileInfo α)) : Bool :=
  (decide (a.gridname = b.gridname)) && (decide (a.filename = b.filename)) && (decide (a.format = b.format)) && (decide (a.n_lon = b.n_lon)) && (decide (a.n_lat = b.n_lat)) && (decide (Num.eq a.cs_lon b.cs_lon)) && (decide (Num.eq a.cs_lat b.cs_lat)) && (Gen.info.Corner.beq (α := α) a.lower_left b.lower_left) && (Gen.info.Corner.beq (α := α) a.upper_right b.upper_right)

structure Gen.info.InitInfo where
  name : String
  filename : (Option String)
  origin : String
  version : String
  lastupdate : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.info.chomp {α : Type} [Num α] (line : String) : String :=
  (let uncommented := (Rs.getO (Rs.split line (Rs.pChar '#')) 0).getD ""; Rs.trimMatches uncommented (Rs.pFn (fun (c : Char) => (Rs.isWs c) || (decide (c = ';')))))

@[nospecialize] def Gen.info.parameter {α : Type} [Num α] (section' : String) (key : String) : (Option String) :=
  ((Rs.words section').findSome? (fun (item : String) => (do
          let item'1 := (Rs.stripPrefix item (Rs.pChar '+')).getD item
          let t'2 ← Rs.splitOnce item'1 (Rs.pChar '=')
          let (name, value) := t'2
          if (decide (name = key)) then some value else none)))

@[nospecialize] def Gen.info.opens_section {α : Type} [Num α] (line : String) (section' : String) : Bool :=
  (let bytes := Rs.bytes line; let n := Rs.slen section'; ((decide ((Rs.getO bytes 0) = (some (60 : Int)))) && (decide ((Rs.getO bytes (n + (1 : Int))) = (some (62 : Int))))) && (decide ((if (1 : Int) ≤ (n + 1) ∧ (n + 1) ≤ Int.ofNat bytes.size then some (Rs.slice bytes (1 : Int) (n + 1)) else none) = (some (Rs.bytes section')))))

@[nospecialize] def Gen.info.section_text {α : Type} [Num α] (bytes : (Array Int)) (section' : String) : (Option String) := do
  let text := Rs.fromUtf8Lossy bytes
  let mut lines := (Rs.lines text).map (Gen.info.chomp (α := α))
  let t'1 ← lines.find? (fun (line : String) => (Gen.info.opens_section (α := α)) line section')
  let header := t'1
  let mut buffer := Rs.sliceStr header ((Rs.slen section') + (2 : Int)) (Rs.slen header)
  for _ in [0:Rs.loopFuel] do
    match Rs.find buffer (Rs.pChar '<') with
    | some cut =>
      buffer := if cut < Rs.slen buffer then Rs.sliceStr buffer 0 cut else buffer
      break
    | _ =>
      pure ()
    let t'2 := Rs.getO lines 0
    lines := Rs.slice lines 1 (Int.ofNat lines.size)
    match t'2 with
    | some line =>
      buffer := buffer.push ' '
      buffer := buffer ++ line
    | none =>
      break
  some buffer

end ProjModel
