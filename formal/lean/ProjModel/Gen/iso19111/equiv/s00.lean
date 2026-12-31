-- Written by formal/extract from src/iso19111/equiv.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.equiv.Equivalence where
  | Strict
  | Equivalent
  | ExceptAxisOrder
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.equiv.Equivalence.toIdx : Gen.iso19111.equiv.Equivalence → Int
  | .Strict => 0
  | .Equivalent => 1
  | .ExceptAxisOrder => 2

@[nospecialize] def Gen.iso19111.equiv.close_si {α : Type} [Num α] (left : α) (right : α) (max_relative_error : α) : Bool := Id.run do
  if ((Num.isInfinite left) = true) ∧ ((Num.isInfinite right) = true) then
    return decide ((left * right) > (0.0 : α))
  return decide ((Num.abs (left - right)) ≤ (max_relative_error * (Num.max (Num.abs left) (Num.abs right))))

@[nospecialize] def Gen.iso19111.equiv.same_name {α : Type} [Num α] (left : String) (right : String) : Bool :=
  Rs.eqIgnoreCase left right

inductive Gen.iso19111.equiv.NameComparison where
  | Exact
  | BiggerDifferences
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.equiv.NameComparison.toIdx : Gen.iso19111.equiv.NameComparison → Int
  | .Exact => 0
  | .BiggerDifferences => 1

@[nospecialize] def Gen.iso19111.equiv.accent_ascii {α : Type} [Num α] (ch : Char) : (Option Char) := Id.run do
  let mut t'1 : Char := default
  match ch with
  | 'á' | 'ä' =>
    t'1 := 'a'
  | 'ě' | 'è' | 'é' | 'ë' =>
    t'1 := 'e'
  | 'í' =>
    t'1 := 'i'
  | 'ô' | 'ö' =>
    t'1 := 'o'
  | 'ç' =>
    t'1 := 'c'
  | _ =>
    return none
  return some t'1

@[nospecialize] def Gen.iso19111.equiv.is_digit_at {α : Type} [Num α] (text : (Array Char)) (idx : Int) : Bool :=
  (Option.map (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.getO text idx)).getD false

@[nospecialize] def Gen.iso19111.equiv.is_ignored_char {α : Type} [Num α] (ch : Char) : Bool :=
  decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '(') ∨ (ch = ')') ∨ (ch = '.') ∨ (ch = '&') ∨ (ch = ','))

@[nospecialize] def Gen.iso19111.equiv.lower_ascii {α : Type} [Num α] (ch : Char) : Char :=
  Rs.lowerC ch

@[nospecialize] def Gen.iso19111.equiv.matches_at {α : Type} [Num α] (text : (Array Char)) (idx : Int) (needle : String) : Bool :=
  ((Rs.chars needle).mapIdx fun k x => ((k : Int), x)).all (fun ((offset, ch) : (Int × Char)) => (Option.map (fun (c : Char) => decide (((Gen.iso19111.equiv.lower_ascii (α := α)) c) = ((Gen.iso19111.equiv.lower_ascii (α := α)) ch))) (Rs.getO text (idx + offset))).getD false)

@[nospecialize] def Gen.iso19111.equiv.preceded_by {α : Type} [Num α] (text : (Array Char)) (idx : Int) (test : (Char → Bool)) : Bool :=
  (decide (idx > (0 : Int))) && ((Option.map (fun (ch : Char) => test ch) (Rs.getO text (idx - (1 : Int)))).getD false)

@[nospecialize] def Gen.iso19111.equiv.shorten_word {α : Type} [Num α] (ch : Char) (text : (Array Char)) (idx : Int) (word : String) : (Bool × Int) := Id.run do
  let mut idx := idx
  let start := idx
  if ((ch = ((Rs.getO (Rs.chars word) 0).getD '\x00')) ∧ ((((Gen.iso19111.equiv.preceded_by (α := α)) text start (Gen.iso19111.equiv.is_ignored_char (α := α))) = true) ∨ (((Gen.iso19111.equiv.preceded_by (α := α)) text start (fun (c : Char) => Rs.isDigit (Rs.cp c))) = true))) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) text start word) = true) then
    idx := idx + ((Rs.slen word) - (1 : Int))
    return (true, idx)
  return (false, idx)

@[nospecialize] def Gen.iso19111.equiv.skip_word {α : Type} [Num α] (ch : Char) (text : (Array Char)) (idx : Int) (word : String) : (Bool × Int) := Id.run do
  let mut idx := idx
  let start := idx
  if ((ch = ((Rs.getO (Rs.chars word) 0).getD '\x00')) ∧ (((Gen.iso19111.equiv.preceded_by (α := α)) text start (Gen.iso19111.equiv.is_ignored_char (α := α))) = true)) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) text start word) = true) then
    idx := idx + (Rs.slen word)
    return (true, idx)
  return (false, idx)

@[nospecialize] def Gen.iso19111.equiv.read_in_step {α : Type} [Num α] (a : (Array Char)) (b : (Array Char)) (comparison : Gen.iso19111.equiv.NameComparison) : Bool := Id.run do
  let bigger := decide (comparison = Gen.iso19111.equiv.NameComparison.BiggerDifferences)
  let at' := fun (text : (Array Char)) (idx : Int) => (Rs.getO text idx).getD '\x00'
  let (i, j) := ((0 : Int), (0 : Int))
  let mut i := i
  let mut j := j
  let (last_a, last_b) := ('\x00', '\x00')
  let mut last_a := last_a
  let mut last_b := last_b
  for _ in [0:Rs.loopFuel] do
    if ¬ ((i < (Int.ofNat a.size)) ∨ (j < (Int.ofNat b.size))) then break
    let mut ca := (Gen.iso19111.equiv.lower_ascii (α := α)) (at' a i)
    let mut cb := (Gen.iso19111.equiv.lower_ascii (α := α)) (at' b j)
    if (((ca = ' ') ∧ ((at' a (i + (1 : Int))) = '+')) ∧ ((at' a (i + (2 : Int))) = ' ')) ∧ ((at' a (i + (3 : Int))) ≠ '\x00') then
      i := i + (3 : Int)
      continue
    if (((cb = ' ') ∧ ((at' b (j + (1 : Int))) = '+')) ∧ ((at' b (j + (2 : Int))) = ' ')) ∧ ((at' b (j + (3 : Int))) ≠ '\x00') then
      j := j + (3 : Int)
      continue
    if (((((Gen.iso19111.equiv.matches_at (α := α)) a i "_IntlFeet") = true) ∧ ((at' a (i + (9 : Int))) = '\x00')) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) b j "_Feet") = true)) ∧ ((at' b (j + (5 : Int))) = '\x00') then
      return true
    if (((((Gen.iso19111.equiv.matches_at (α := α)) a i "_Feet") = true) ∧ ((at' a (i + (5 : Int))) = '\x00')) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) b j "_IntlFeet") = true)) ∧ ((at' b (j + (9 : Int))) = '\x00') then
      return true
    if ((Gen.iso19111.equiv.is_ignored_char (α := α)) ca) = true then
      i := i + (1 : Int)
      continue
    if ((Gen.iso19111.equiv.is_ignored_char (α := α)) cb) = true then
      j := j + (1 : Int)
      continue
    if ((((ca = '1') ∧ (¬ ((Rs.isDigit (Rs.cp last_a)) = true))) ∧ ((at' a (i + (1 : Int))) = '9')) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) a (i + (2 : Int))) = true)) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) a (i + (3 : Int))) = true) then
      i := i + (2 : Int)
      last_a := '9'
      continue
    if ((((cb = '1') ∧ (¬ ((Rs.isDigit (Rs.cp last_b)) = true))) ∧ ((at' b (j + (1 : Int))) = '9')) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) b (j + (2 : Int))) = true)) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) b (j + (3 : Int))) = true) then
      j := j + (2 : Int)
      last_b := '9'
      continue
    if bigger = true then
      let (t'1, t'2) := Gen.iso19111.equiv.skip_word (α := α) ca a i "zone"
      i := t'2
      let zone_a := t'1
      let (t'3, t'4) := Gen.iso19111.equiv.skip_word (α := α) cb b j "zone"
      j := t'4
      let zone_b := t'3
      if (zone_a = true) ∨ (zone_b = true) then
        continue
      let (t'5, t'6) := Gen.iso19111.equiv.skip_word (α := α) ca a i "height"
      i := t'6
      let height_a := t'5
      let (t'7, t'8) := Gen.iso19111.equiv.skip_word (α := α) cb b j "height"
      j := t'8
      let height_b := t'7
      if (height_a = true) ∨ (height_b = true) then
        continue
      let (t'9, t'10) := Gen.iso19111.equiv.shorten_word (α := α) ca a i "north"
      i := t'10
      if ¬ (t'9 = true) then
        let (t'11, t'12) := Gen.iso19111.equiv.shorten_word (α := α) ca a i "south"
        i := t'12
      let (t'13, t'14) := Gen.iso19111.equiv.shorten_word (α := α) cb b j "north"
      j := t'14
      if ¬ (t'13 = true) then
        let (t'15, t'16) := Gen.iso19111.equiv.shorten_word (α := α) cb b j "south"
        j := t'16
    match (Gen.iso19111.equiv.accent_ascii (α := α)) ca with
    | some replacement =>
      ca := replacement
    | _ =>
      pure ()
    match (Gen.iso19111.equiv.accent_ascii (α := α)) cb with
    | some replacement =>
      cb := replacement
    | _ =>
      pure ()
    if ca ≠ cb then
      return false
    last_a := ca
    last_b := cb
    if ca ≠ '\x00' then
      i := i + (1 : Int)
    if cb ≠ '\x00' then
      j := j + (1 : Int)
  return true

@[nospecialize] def Gen.iso19111.equiv.equivalent_name_with {α : Type} [Num α] (left : String) (right : String) (comparison : Gen.iso19111.equiv.NameComparison) : Bool :=
  (let left'1 := Rs.takeWhileA (fun (ch : Char) => decide (ch ≠ '\x00')) (Rs.chars left); let right'2 := Rs.takeWhileA (fun (ch : Char) => decide (ch ≠ '\x00')) (Rs.chars right); ((Gen.iso19111.equiv.read_in_step (α := α)) left'1 right'2 comparison) || ((Gen.iso19111.equiv.read_in_step (α := α)) right'2 left'1 comparison))

@[nospecialize] def Gen.iso19111.equiv.equivalent_name_bigger_differences {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (Gen.iso19111.equiv.equivalent_name_with (α := α)) left right Gen.iso19111.equiv.NameComparison.BiggerDifferences

@[nospecialize] def Gen.iso19111.equiv.has_prefix_ci {α : Type} [Num α] (text : String) (prefix' : String) : Bool :=
  (Option.map (fun (head : String) => Rs.eqIgnoreCase head prefix') (Rs.getStr text 0 (Rs.slen prefix'))).getD false

@[nospecialize] def Gen.iso19111.equiv.datum_alias_equivalent {α : Type} [Num α] (this : String) (other : String) : Bool :=
  (let same_or_unknown := fun (a : String) (b : String) => ((decide (a = b)) || (decide (a = "unknown"))) || (decide (b = "unknown")); match ((Gen.iso19111.equiv.has_prefix_ci (α := α)) this "D_", (Gen.iso19111.equiv.has_prefix_ci (α := α)) other "D_") with | (true, false) => (let stripped := Rs.sliceStr this (2 : Int) (Rs.slen this); ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) stripped other) || (same_or_unknown stripped other)) | (false, true) => (let stripped := Rs.sliceStr other (2 : Int) (Rs.slen other); ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) this stripped) || (same_or_unknown this stripped)) | _ => same_or_unknown this other)

@[nospecialize] def Gen.iso19111.equiv.names_equivalent_with {α : Type} [Num α] (left : String) (right : String) (criterion : Gen.iso19111.equiv.Equivalence) (alias : (String → String → Bool)) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (Gen.iso19111.equiv.same_name (α := α)) left right
  return (((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) left right) || (alias left right)) || (match (left, right) with | ("unknown", "unnamed") | ("unnamed", "unknown") => true | _ => false)

@[nospecialize] def Gen.iso19111.equiv.datum_name_equivalent {α : Type} [Num α] (left : String) (right : String) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.names_equivalent_with (α := α)) left right criterion (Gen.iso19111.equiv.datum_alias_equivalent (α := α))

@[nospecialize] def Gen.iso19111.equiv.CLARKE_1880_MOD {α : Type} [Num α] : String :=
  "Clarke 1880 mod."

@[nospecialize] def Gen.iso19111.equiv.epoch_equivalent {α : Type} [Num α] (left : (Option α)) (right : (Option α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  match (left, right) with | (some left'1, some right'2) => (if criterion = Gen.iso19111.equiv.Equivalence.Strict then (decide (Num.eq left'1 right'2)) else ((Gen.iso19111.equiv.close_si (α := α)) left'1 right'2 (1.0e-10 : α))) | (none, none) => true | _ => decide (criterion ≠ Gen.iso19111.equiv.Equivalence.Strict)

@[nospecialize] def Gen.iso19111.equiv.never_alias {α : Type} [Num α] (_ : String) (_ : String) : Bool :=
  false

@[nospecialize] def Gen.iso19111.equiv.object_name_equivalent {α : Type} [Num α] (left : String) (right : String) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.names_equivalent_with (α := α)) left right criterion (Gen.iso19111.equiv.never_alias (α := α))

@[nospecialize] def Gen.iso19111.equiv.models_equivalent {α : Type} [Num α] (left : (Option String)) (right : (Option String)) : Bool :=
  match (left, right) with | (some left'1, some right'2) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) left'1 right'2 | _ => true

@[nospecialize] def Gen.iso19111.equiv.spherical_method_pair {α : Type} [Num α] (left : String) (right : String) : Bool :=
  match (left, right) with | ("1027", "9820") | ("9820", "1027") | ("1029", "1028") | ("1028", "1029") => true | _ => false

@[nospecialize] def Gen.iso19111.equiv.proj_extensions_equivalent {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (let options := (fun (text : String) => (Id.run do
          let mut options := (Rs.words text).map (fun (token : String) => Rs.trimStartMatches token (Rs.pChar '+'))
          options := Rs.sortBy Rs.cmpS options
          return options)); decide ((options left) = (options right)))

@[nospecialize] def Gen.iso19111.equiv.same_epoch {α : Type} [Num α] (left : (Option α)) (right : (Option α)) : Bool :=
  match (left, right) with | (some left'1, some right'2) => decide (Num.eq left'1 right'2) | (none, none) => true | _ => false

@[nospecialize] def Gen.iso19111.equiv.equivalent_name {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (Gen.iso19111.equiv.equivalent_name_with (α := α)) left right Gen.iso19111.equiv.NameComparison.Exact

@[nospecialize] def Gen.iso19111.equiv.starts_with_ci {α : Type} [Num α] (text : String) (prefix' : String) : Bool :=
  (Option.map (fun (head : (Array Int)) => decide (head.map Rs.lowerI = (Rs.bytes prefix').map Rs.lowerI)) (if 0 ≤ (Rs.slen prefix') ∧ (Rs.slen prefix') ≤ Int.ofNat (Rs.bytes text).size then some (Rs.slice (Rs.bytes text) 0 (Rs.slen prefix')) else none)).getD false

@[nospecialize] def Gen.iso19111.equiv.folded_name {α : Type} [Num α] (name : String) : String :=
  String.ofList ((((Rs.chars name).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '(') ∨ (ch = ')') ∨ (ch = '.') ∨ (ch = '&') ∨ (ch = ','))))).flatMap (fun (x__ : Char) => #[Rs.lowerU x__])).map (fun (ch : Char) => ((Gen.iso19111.equiv.accent_ascii (α := α)) ch).getD ch)).toList

@[nospecialize] def Gen.iso19111.equiv.are_equivalent_parameters {α : Type} [Num α] (left : String) (right : String) : Bool := Id.run do
  let left'1 := (Gen.iso19111.equiv.folded_name (α := α)) left
  let right'2 := (Gen.iso19111.equiv.folded_name (α := α)) right
  if left'1 = right'2 then
    return false
  let GROUPS : (Array (Array String)) := #[#["latitude_of_point_1", "Latitude_Of_1st_Point"], #["longitude_of_point_1", "Longitude_Of_1st_Point"], #["latitude_of_point_2", "Latitude_Of_2nd_Point"], #["longitude_of_point_2", "Longitude_Of_2nd_Point"], #["satellite_height", "height"], #["False easting", "Easting at false origin", "Easting at projection centre"],
    #["False northing", "Northing at false origin", "Northing at projection centre"], #["Scale factor at natural origin", "scale_factor", "Scale factor on initial line", "Scale factor at projection centre", "Scale factor on pseudo standard parallel"], #["latitude_of_origin", "latitude_of_center", "Latitude of natural origin", "Latitude of false origin", "Latitude of projection centre", "Central_Parallel"], #["central_meridian", "longitude_of_center", "Longitude of natural origin", "Longitude of false origin", "Longitude of projection centre", "Longitude of origin"], #["Azimuth of initial line", "Azimuth at projection centre"], #["pseudo_standard_parallel_1", "standard_parallel_1"]]
  return GROUPS.any (fun (group : (Array String)) => (let in_group := fun (name : String) => group.any (fun (entry : String) => decide (((Gen.iso19111.equiv.folded_name (α := α)) entry) = name)); (in_group left'1) && (in_group right'2)))

inductive Gen.iso19111.equiv.IdentifyAxisOrder where
  | Exact
  | Implicit
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.equiv.IdentifyAxisOrder.toIdx : Gen.iso19111.equiv.IdentifyAxisOrder → Int
  | .Exact => 0
  | .Implicit => 1

end ProjModel
