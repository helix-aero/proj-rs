import ProjModel.Base

/-! Rust's `str`, `Ordering`, maps and sorts, as the translated code uses them. Indices into a string
count bytes, as in Rust. -/

namespace ProjModel.Rs

/-- A Rust string pattern: how many characters it takes at the front. -/
abbrev Pattern := List Char → Option Nat

def pStr (p : String) : Pattern := fun s => if p.toList.isPrefixOf s then some p.length else none
def pFn (f : Char → Bool) : Pattern
  | c :: _ => if f c then some 1 else none
  | [] => none
def pChar (c : Char) : Pattern := pFn (· == c)
def pAny (cs : Array Char) : Pattern := pFn cs.contains

def bytesOf (s : List Char) : Nat := (s.map Char.utf8Size).sum

def slen (s : String) : Int := s.utf8ByteSize

/-- White space of `char::is_whitespace`. -/
def isWs (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A)
    || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

/-- `u8::is_ascii_whitespace`: no vertical tab. -/
def isAsciiWs (n : Int) : Bool := n == 32 || n == 9 || n == 10 || n == 12 || n == 13
def isDigit (n : Int) : Bool := 48 ≤ n && n ≤ 57
def isUpper (n : Int) : Bool := 65 ≤ n && n ≤ 90
def isLower (n : Int) : Bool := 97 ≤ n && n ≤ 122
def isAlpha (n : Int) : Bool := isUpper n || isLower n
def isAlnum (n : Int) : Bool := isAlpha n || isDigit n
def isPunct (n : Int) : Bool := (33 ≤ n && n ≤ 126) && !isAlnum n
def isGraphic (n : Int) : Bool := 33 ≤ n && n ≤ 126
def isControl (n : Int) : Bool := n < 32 || n == 127
def isAscii (n : Int) : Bool := 0 ≤ n && n < 128
def isHex (n : Int) : Bool := isDigit n || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)
def lowerI (n : Int) : Int := if isUpper n then n + 32 else n
def upperI (n : Int) : Int := if isLower n then n - 32 else n
def cp (c : Char) : Int := c.toNat
def lowerC (c : Char) : Char := if isUpper (cp c) then Char.ofNat (c.toNat + 32) else c
def upperC (c : Char) : Char := if isLower (cp c) then Char.ofNat (c.toNat - 32) else c
def toDigit (c : Char) (radix : Int) : Option Int :=
  let n := cp c
  let d := if isDigit n then n - 48 else if isAlpha n then lowerI n - 87 else 99
  if d < radix then some d else none
def lower (s : String) : String := String.ofList (s.toList.map lowerC)
def upper (s : String) : String := String.ofList (s.toList.map upperC)
def eqIgnoreCase (a b : String) : Bool := lower a == lower b

def dropWs (s : List Char) : List Char := s.dropWhile isWs
def trimStart (s : String) : String := String.ofList (dropWs s.toList)
def trimEnd (s : String) : String := String.ofList (dropWs s.toList.reverse).reverse
def trim (s : String) : String := trimEnd (trimStart s)

def stripFront (p : Pattern) : Nat → List Char → List Char
  | 0, s => s
  | fuel + 1, s => match p s with
    | some (n + 1) => stripFront p fuel (s.drop (n + 1))
    | _ => s
def trimStartMatches (s : String) (p : Pattern) : String := String.ofList (stripFront p s.length s.toList)

def startsWith (s : String) (p : Pattern) : Bool := (p s.toList).isSome
def stripPrefix (s : String) (p : Pattern) : Option String :=
  (p s.toList).map fun n => String.ofList (s.toList.drop n)

/-- The first place `p` matches: characters before, characters taken. -/
def locate (p : Pattern) : List Char → Nat → Option (Nat × Nat)
  | s, k => match p s with
    | some n => some (k, n)
    | none => match s with
      | [] => none
      | _ :: t => locate p t (k + 1)

def locateLast (p : Pattern) (s : List Char) : Option (Nat × Nat) :=
  (List.range (s.length + 1)).reverse.findSome? fun k => (p (s.drop k)).map fun n => (k, n)

def endsWith (s : String) (p : Pattern) : Bool :=
  (List.range (s.length + 1)).any fun k => p (s.toList.drop k) == some (s.length - k)
def stripSuffix (s : String) (p : Pattern) : Option String :=
  ((List.range (s.length + 1)).find? fun k => p (s.toList.drop k) == some (s.length - k)).map
    fun k => String.ofList (s.toList.take k)

def trimEndMatches (s : String) (p : Pattern) : String :=
  go s.length s
where
  go : Nat → String → String
    | 0, s => s
    | n + 1, s => match stripSuffix s p with
      | some t => if t.length < s.length then go n t else s
      | none => s
def trimMatches (s : String) (p : Pattern) : String := trimEndMatches (trimStartMatches s p) p

def contains (s : String) (p : Pattern) : Bool := (locate p s.toList 0).isSome
def find (s : String) (p : Pattern) : Option Int :=
  (locate p s.toList 0).map fun (k, _) => (bytesOf (s.toList.take k) : Int)
def rfind (s : String) (p : Pattern) : Option Int :=
  (locateLast p s.toList).map fun (k, _) => (bytesOf (s.toList.take k) : Int)
def splitOnce (s : String) (p : Pattern) : Option (String × String) :=
  (locate p s.toList 0).map fun (k, n) => (String.ofList (s.toList.take k), String.ofList (s.toList.drop (k + n)))
def rsplitOnce (s : String) (p : Pattern) : Option (String × String) :=
  (locateLast p s.toList).map fun (k, n) => (String.ofList (s.toList.take k), String.ofList (s.toList.drop (k + n)))

/-- `limit` pieces at most. -/
def splitGo (p : Pattern) : Nat → List Char → List String
  | 0, s => [String.ofList s]
  | limit + 1, s => match locate p s 0 with
    | none => [String.ofList s]
    | some (k, n) => String.ofList (s.take k) :: splitGo p limit (s.drop (k + n))
def split (s : String) (p : Pattern) : Array String := (splitGo p s.length s.toList).toArray
def splitn (s : String) (n : Int) (p : Pattern) : Array String :=
  if n ≤ 0 then #[] else (splitGo p (n.toNat - 1) s.toList).toArray
def words (s : String) : Array String := (split s (pFn isWs)).filter fun w => !w.isEmpty
def lines (s : String) : Array String :=
  let a := split s (pChar '\n')
  let a := if a.back? == some "" then a.pop else a
  a.map fun l => (stripSuffix l (pChar '\r')).getD l
def replace (s : String) (p : Pattern) (r : String) : String := r.intercalate (split s p).toList
def join (a : Array String) (sep : String) : String := sep.intercalate a.toList

/-- `s.split_inclusive(p)`: each piece keeps its end; no empty piece at the end. -/
def splitInclusiveGo (p : Pattern) : Nat → List Char → List String
  | 0, s => if s.isEmpty then [] else [String.ofList s]
  | limit + 1, s => if s.isEmpty then [] else match locate p s 0 with
    | none => [String.ofList s]
    | some (k, n) => String.ofList (s.take (k + n)) :: splitInclusiveGo p limit (s.drop (k + n))
def splitInclusive (s : String) (p : Pattern) : Array String := (splitInclusiveGo p s.length s.toList).toArray

/-- `Path::file_name`. -/
def fileName (s : String) : Option String :=
  let s := trimEndMatches s (pChar '/')
  let name := match rsplitOnce s (pChar '/') with
    | some (_, name) => name
    | none => s
  if name = "" ∨ name = ".." then none else some name
/-- `Path::parent`. -/
def parent (s : String) : Option String :=
  let t := trimEndMatches s (pChar '/')
  if t = "" then none else match rsplitOnce t (pChar '/') with
    | none => some ""
    | some (head, _) =>
      let head := trimEndMatches head (pChar '/')
      some (if head = "" then "/" else head)

/-- Whether two references name the same value in memory. -/
opaque same {β : Type} (a b : β) : Bool

/-- `{:?}` of a text without control characters. -/
def quoted (s : String) : String :=
  let one (c : Char) : String := match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => String.singleton c
  "\"" ++ String.join (s.toList.map one) ++ "\""

def bytes (s : String) : Array Int := s.toUTF8.data.map fun b => (b.toNat : Int)
def chars (s : String) : Array Char := s.toList.toArray
def charIndices (s : String) : Array (Int × Char) :=
  ((s.toList.foldl (fun (a, k) c => (a.push (k, c), k + (c.utf8Size : Int))) ((#[] : Array (Int × Char)), (0 : Int)))).1

/-- The characters before byte `n`; `none` when `n` cuts one. -/
def takeBytes : List Char → Nat → Option (List Char)
  | _, 0 => some []
  | [], _ + 1 => none
  | c :: s, n => if c.utf8Size ≤ n then (takeBytes s (n - c.utf8Size)).map (c :: ·) else none

/-- `s.get(lo..hi)`. -/
def getStr (s : String) (lo hi : Int) : Option String :=
  if lo < 0 || hi < lo then none else do
    let front ← takeBytes s.toList hi.toNat
    let skip ← takeBytes s.toList lo.toNat
    return String.ofList (front.drop skip.length)
/-- `&s[lo..hi]`: Rust panics where this gives the empty string. -/
def sliceStr (s : String) (lo hi : Int) : String := (getStr s lo hi).getD ""

def digits (s : List Char) : Option Nat :=
  if s.isEmpty || !(s.all fun c => isDigit (cp c)) then none
  else some (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)

/-- `str::parse` of an integer type. -/
def parseInt (lo hi : Int) (s : String) : Except Unit Int :=
  let r : Option Int := match s.toList with
    | '+' :: t => (digits t).map Int.ofNat
    | '-' :: t => if lo < 0 then (digits t).map fun n => -(n : Int) else none
    | t => (digits t).map Int.ofNat
  match r with
  | some x => if lo ≤ x ∧ x ≤ hi then .ok x else .error ()
  | none => .error ()

/-- `str::parse::<f64>`: `[+-] (digits [. digits] | . digits) [(e|E) [+-] digits]`, `inf`, `infinity`, `nan`. -/
def parseF {α : Type} [Num α] (s : String) : Except Unit α :=
  let (neg, body) := match s.toList with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let sign (x : α) : α := if neg then -x else x
  let word := lower (String.ofList body)
  if word == "inf" || word == "infinity" then .ok (sign Num.infinity)
  else if word == "nan" then .ok (sign Num.nan)
  else
    let isD (c : Char) : Bool := isDigit (cp c)
    let whole := body.takeWhile isD
    let rest := body.dropWhile isD
    let (frac, rest) := match rest with
      | '.' :: t => (t.takeWhile isD, t.dropWhile isD)
      | t => ([], t)
    if whole.isEmpty && frac.isEmpty then .error ()
    else
      let exp : Option Int := match rest with
        | [] => some 0
        | c :: t => if c == 'e' || c == 'E' then
            match t with
            | '-' :: u => (digits u).map fun n => -(n : Int)
            | '+' :: u => (digits u).map Int.ofNat
            | u => (digits u).map Int.ofNat
          else none
      match exp with
      | none => .error ()
      | some e =>
        let m := ((digits (whole ++ frac)).getD 0)
        let e := e - frac.length
        -- Beyond this the double is zero or infinite; the power of ten would not fit in memory.
        if m == 0 then .ok (sign (OfScientific.ofScientific 0 true 0))
        else if e < -5000 then .ok (sign (OfScientific.ofScientific 0 true 0))
        else if e > 5000 then .ok (sign Num.infinity)
        else .ok (sign (OfScientific.ofScientific m (decide (e < 0)) e.natAbs))

/-! `Ordering` and the sorts. -/

def cmpI (a b : Int) : Ordering := compare a b
def cmpS (a b : String) : Ordering := compare a b
def cmpC (a b : Char) : Ordering := compare a.toNat b.toNat
def cmpB (a b : Bool) : Ordering := compare a.toNat b.toNat
/-- `f64::partial_cmp`. -/
def cmpF {α : Type} [Num α] (a b : α) : Option Ordering :=
  if a < b then some .lt else if Num.eq a b then some .eq else if a > b then some .gt else none
/-- `f64::total_cmp`, but for the signs of zeros and the payloads of `NaN`. -/
def totalCmpF {α : Type} [Num α] (a b : α) : Ordering :=
  match cmpF a b with
  | some o => o
  | none =>
    let key (x : α) : Int := if Num.isNan x then (if Num.isSignNegative x then -1 else 1) else 0
    compare (key a) (key b)
def cmpOpt {β : Type} (f : β → β → Ordering) : Option β → Option β → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => f a b
/-- The order of slices: the first difference, then the length. -/
def cmpList {β : Type} (f : β → β → Ordering) : List β → List β → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t => (f a b).then (cmpList f s t)
def cmpArr {β : Type} (f : β → β → Ordering) (a b : Array β) : Ordering := cmpList f a.toList b.toList

/-- `sort_by`: stable. -/
def sortBy {β : Type} (f : β → β → Ordering) (a : Array β) : Array β :=
  (a.toList.mergeSort fun x y => f x y != .gt).toArray

def dedupBy {β : Type} (eq : β → β → Bool) (a : Array β) : Array β :=
  a.foldl (fun out x => match out.back? with
    | some y => if eq y x then out else out.push x
    | none => out.push x) #[]

def minBy {β : Type} (f : β → β → Ordering) (a : Array β) : Option β :=
  a.foldl (fun m x => match m with
    | none => some x
    | some y => if f y x == .gt then some x else some y) none
/-- The last of the greatest, as `Iterator::max_by`. -/
def maxBy {β : Type} (f : β → β → Ordering) (a : Array β) : Option β :=
  a.foldl (fun m x => match m with
    | none => some x
    | some y => if f y x == .gt then some y else some x) none

/-! Maps and sets are arrays of entries, sorted by key when the Rust type is a `BTree`. -/

def mapGet {κ β : Type} [BEq κ] (m : Array (κ × β)) (k : κ) : Option β := (m.find? (·.1 == k)).map (·.2)
def mapHas {κ β : Type} [BEq κ] (m : Array (κ × β)) (k : κ) : Bool := m.any (·.1 == k)
def insertAt {β : Type} (before : β → Bool) (a : Array β) (x : β) : Array β :=
  a.takeWhile before ++ #[x] ++ (a.extract (a.takeWhile before).size a.size)
/-- `cmp` is `none` for the maps that hash. -/
def mapPut {κ β : Type} [BEq κ] (cmp : Option (κ → κ → Ordering)) (m : Array (κ × β)) (k : κ) (v : β) :
    Array (κ × β) :=
  if mapHas m k then m.map fun e => if e.1 == k then (e.1, v) else e
  else match cmp with
    | some f => insertAt (fun e => f e.1 k == .lt) m (k, v)
    | none => m.push (k, v)
def mapDel {κ β : Type} [BEq κ] (m : Array (κ × β)) (k : κ) : Array (κ × β) := m.filter fun e => !(e.1 == k)
def setPut {κ : Type} [BEq κ] (cmp : Option (κ → κ → Ordering)) (m : Array κ) (k : κ) : Array κ :=
  if m.contains k then m else match cmp with
    | some f => insertAt (fun e => f e k == .lt) m k
    | none => m.push k
def setDel {κ : Type} [BEq κ] (m : Array κ) (k : κ) : Array κ := m.filter fun e => !(e == k)

def filterMap {β γ : Type} (f : β → Option γ) (a : Array β) : Array γ := a.filterMap f
def takeWhileA {β : Type} (f : β → Bool) (a : Array β) : Array β := a.takeWhile f
def skipWhileA {β : Type} (f : β → Bool) (a : Array β) : Array β := (a.toList.dropWhile f).toArray
def stepBy {β : Type} (a : Array β) (n : Int) : Array β :=
  (a.mapIdx fun k x => (k, x)).filterMap fun (k, x) => if k % n.toNat = 0 then some x else none
def sumI (a : Array Int) : Int := a.foldl (· + ·) 0
def padLeft (n : Nat) (c : Char) (s : String) : String := String.ofList (List.replicate (n - s.length) c) ++ s
def padRight (n : Nat) (c : Char) (s : String) : String := s ++ String.ofList (List.replicate (n - s.length) c)
def repeatS (s : String) (n : Int) : String := String.join (List.replicate n.toNat s)
/-- `Path::join` with `/`. -/
def pathJoin (a b : String) : String :=
  if a.isEmpty || b.startsWith "/" then b else if a.endsWith "/" then a ++ b else a ++ "/" ++ b
/-- `a.get(i)`. -/
def getO {β : Type} (a : Array β) (i : Int) : Option β := a[i.toNat]?
def orElseE {β ε : Type} (x : Except ε β) (f : ε → β) : β :=
  match x with
  | .ok v => v
  | .error e => f e
def transposeO {β ε : Type} : Option (Except ε β) → Except ε (Option β)
  | none => .ok none
  | some (.ok v) => .ok (some v)
  | some (.error e) => .error e
def transposeR {β ε : Type} : Except ε (Option β) → Option (Except ε β)
  | .ok none => none
  | .ok (some v) => some (.ok v)
  | .error e => some (.error e)
/-- `a[lo..lo + b.len()].copy_from_slice(b)`. -/
def blit {β : Type} (a : Array β) (lo : Int) (b : Array β) : Array β :=
  a.extract 0 lo.toNat ++ b ++ a.extract (lo.toNat + b.size) a.size
def chunksUp {β : Type} (a : Array β) (n : Int) : Array (Array β) :=
  (Array.range ((a.size + n.toNat - 1) / n.toNat)).map fun k => a.extract (k * n.toNat) ((k + 1) * n.toNat)
/-- The first arm that gives a value, for `Result<Vec<_>, _>` collected. -/
def sequence {β ε : Type} (a : Array (Except ε β)) : Except ε (Array β) :=
  a.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) (.ok #[])
def sequenceO {β : Type} (a : Array (Option β)) : Option (Array β) :=
  a.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) (some #[])

/-- The integer little-endian bytes write. -/
def leInt (b : Array Int) : Int := b.toList.foldr (fun x n => x + 256 * n) 0
def leBytes : Nat → Int → List Int
  | 0, _ => []
  | k + 1, n => n % 256 :: leBytes k (n / 256)

def utf8 (b : Array Int) : ByteArray := ⟨b.map fun n => n.toNat.toUInt8⟩
def fromUtf8 (b : Array Int) : Except Unit String :=
  match String.fromUTF8? (utf8 b) with
  | some s => .ok s
  | none => .error ()
/-- `from_utf8_lossy` of valid bytes. -/
def fromUtf8Lossy (b : Array Int) : String := (String.fromUTF8? (utf8 b)).getD "\uFFFD"

/-- `char::to_lowercase` on ASCII, Latin-1 and Latin Extended-A; any other character is left as it is. -/
def lowerU (c : Char) : Char :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then Char.ofNat (n + 32)
  else if 0xC0 ≤ n && n ≤ 0xDE && n != 0xD7 then Char.ofNat (n + 32)
  else if ((0x100 ≤ n && n ≤ 0x137) || (0x14A ≤ n && n ≤ 0x177)) && n % 2 == 0 && n != 0x130 then Char.ofNat (n + 1)
  else if ((0x139 ≤ n && n ≤ 0x148) || (0x179 ≤ n && n ≤ 0x17E)) && n % 2 == 1 then Char.ofNat (n + 1)
  else c

def orE {β ε ε' : Type} (a : Except ε β) (b : Except ε' β) : Except ε' β :=
  match a with
  | .ok x => .ok x
  | .error _ => b

def errOf {β ε : Type} : Except ε β → Option ε
  | .ok _ => none
  | .error e => some e

/-- `from_str_radix`: digits only, after an optional sign when the type has one. -/
def parseRadix (lo hi : Int) (s : String) (r : Int) : Except Unit Int :=
  let body (cs : List Char) : Option Int :=
    if cs.isEmpty then none
    else cs.foldlM (fun n c => (toDigit c r).map fun d => n * r + d) 0
  let v := match s.toList with
    | '+' :: cs => body cs
    | '-' :: cs => if lo < 0 then (body cs).map Int.neg else none
    | cs => body cs
  match v with
  | some n => if lo ≤ n ∧ n ≤ hi then .ok n else .error ()
  | none => .error ()

/-- `char::from_u32`. -/
def charOf (n : Int) : Option Char :=
  if 0 ≤ n ∧ n.toNat.isValidChar then some (Char.ofNat n.toNat) else none

/-- `{:?}` of a number whose size asks for no exponent. -/
def debugF {α : Type} [Num α] (x : α) : String :=
  let s := Num.disp x
  if s.toList.all (fun c => c.isDigit || c == '-') then s ++ ".0" else s

end ProjModel.Rs
