-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.info

structure Corner (α : Type) where
  lon : α
  lat : α
deriving Inhabited

def Corner.beq {α : Type} [Num α] (a b : (Gen.info.Corner α)) : Bool :=
  (decide (Num.eq a.lon b.lon)) && (decide (Num.eq a.lat b.lat))

def chomp {α : Type} [Num α] (line : String) : String :=
  (let uncommented := (Rs.getO (Rs.split line (Rs.pChar '#')) 0).getD ""; Rs.trimMatches uncommented (Rs.pFn (fun (c : Char) => (Rs.isWs c) || (decide (c = ';')))))

def opens_section {α : Type} [Num α] (line : String) (section' : String) : Bool :=
  (let bytes := Rs.bytes line; let n := Rs.slen section'; ((decide ((Rs.getO bytes 0) = (some (60 : Int)))) && (decide ((Rs.getO bytes (n + (1 : Int))) = (some (62 : Int))))) && (decide ((if (1 : Int) ≤ (n + 1) ∧ (n + 1) ≤ Int.ofNat bytes.size then some (Rs.slice bytes (1 : Int) (n + 1)) else none) = (some (Rs.bytes section')))))

def parameter {α : Type} [Num α] (section' : String) (key : String) : (Option String) :=
  (Rs.words section').findSome? (fun (item : String) => (do
          let item := (Rs.stripPrefix item (Rs.pChar '+')).getD item
          let t'1 ← Rs.splitOnce item (Rs.pChar '=')
          let (name, value) := t'1
          if (decide (name = key)) then some value else none))

end Gen.info

end ProjModel
