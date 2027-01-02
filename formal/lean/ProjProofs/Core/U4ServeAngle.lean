import ProjProofs.Reals
import ProjModel.Gen.bin.serve

/-! # The coordinates a person types in `proj-rs serve` -/

namespace ProjModel

open Gen.bin.serve

variable {α : Type} [Num α]

/-- The signs of degrees, minutes and seconds, whatever the keyboard, and the comma for the decimal point. -/
def u4_mark (c : Char) : Char :=
  if c = '°' ∨ c = 'º' then 'd' else if c = '′' ∨ c = '’' ∨ c = '‘' ∨ c = '´' then '\'' else if c = '″' ∨ c = '”' ∨ c = '“' then '"' else if c = ',' then '.' else c

/-- One of `NSEWnsew`. -/
def u4_hemisphere (c : Char) : Bool := Rs.contains "NSEWnsew" (Rs.pChar c)

/-- The hemisphere at the front of a text, put at its end. -/
def u4_turned (s : String) : String :=
  match (Rs.getO (Rs.chars s) 0).filter u4_hemisphere with
  | some first => Rs.trim (Rs.sliceStr s 1 (Rs.slen s)) ++ String.singleton first
  | none => s

/-- The text without its last hemisphere, and this hemisphere. -/
def u4_last_letter (s : String) : String × String :=
  match (Rs.chars s).back? with
  | some c => if u4_hemisphere c = true then (Rs.trim (Rs.sliceStr s 0 (Rs.slen s - 1)), String.singleton c) else (s, "")
  | none => (s, "")

/-- A digit or a point. -/
def u4_figure (c : Char) : Bool := Rs.isDigit (Rs.cp c) || decide (c = '.')

/-- Two words in a row, the first ending with a figure and the second starting with one. -/
def u4_unsigned (s : String) : Bool :=
  (Rs.windowsA (Rs.words s) 2).any fun pair => Rs.endsWith (Rs.idx pair 0) (Rs.pFn u4_figure) && Rs.startsWith (Rs.idx pair 1) (Rs.pFn u4_figure)

/-- The text without its blanks, unless one of them stands between two numbers. -/
def u4_closed (s : String) : Option String := if u4_unsigned s = true then none else some (Rs.replace s (Rs.pChar ' ') "")

/-- The text `dmstor` reads. One to three groups without a sign get `d`, `'` and `"`; with a sign somewhere, the text is kept and its blanks go, unless one of them stands between two numbers. -/
def u4_typed (text : String) : Option String :=
  let s := u4_turned (String.ofList ((Rs.chars (Rs.trim text)).map u4_mark).toList)
  if Rs.contains s (Rs.pAny #['d', 'D', '\'', '"']) = true then u4_closed s
  else
    let parts := Rs.words (u4_last_letter s).1
    if parts.isEmpty = true ∨ Int.ofNat parts.size > 3 then none
    else u4_closed (Rs.join ((parts.zip #["d", "'", "\""]).map fun x => x.1 ++ x.2) "" ++ (u4_last_letter s).2)

/-- An angle in degrees: `dmstor` must read the text to its end and give a finite number. -/
def u4_read_angle (s : String) : Option α :=
  if (decide ((Gen.dms.dmstor_with_end (α := α) (Rs.bytes s)).2 = Rs.slen s) && Num.isFinite (Gen.dms.dmstor_with_end (α := α) (Rs.bytes s)).1) = true then some (Rs.toDegrees (Gen.dms.dmstor_with_end (α := α) (Rs.bytes s)).1) else none

private theorem u4_mark_eq : (fun (c : Char) => match c with | '°' | 'º' => 'd' | '′' | '’' | '‘' | '´' => '\'' | '″' | '”' | '“' => '"' | ',' => '.' | c'1 => c'1) = u4_mark := by
  funext c
  unfold u4_mark
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · next h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rw [ite_eq_right (by rintro (h | h); exact h1 h; exact h2 h), ite_eq_right (by rintro (h | h | h | h); exact h3 h; exact h4 h; exact h5 h; exact h6 h), ite_eq_right (by rintro (h | h | h); exact h7 h; exact h8 h; exact h9 h), ite_eq_right h10]

/-- What is left to read once the hemisphere is at the end. -/
def u4_grouped (s : String) : Option String :=
  if Rs.contains s (Rs.pAny #['d', 'D', '\'', '"']) = true then u4_closed s
  else if (Rs.words (u4_last_letter s).1).isEmpty = true ∨ Int.ofNat (Rs.words (u4_last_letter s).1).size > 3 then none
  else u4_closed (Rs.join (((Rs.words (u4_last_letter s).1).zip #["d", "'", "\""]).map fun x => x.1 ++ x.2) "" ++ (u4_last_letter s).2)

private theorem u4_groups_read (J : Unit → String → Id (Option α)) (f1 : ∀ s, J () s = (u4_closed s).bind u4_read_angle) (g m : String) :
    (if (Rs.words g).isEmpty = true ∨ Int.ofNat (Rs.words g).size > 3 then pure none
      else J () (Rs.join (((Rs.words g).zip #["d", "'", "\""]).map fun x => x.1 ++ x.2) "" ++ m) : Id (Option α)) =
    (if (Rs.words g).isEmpty = true ∨ Int.ofNat (Rs.words g).size > 3 then none else u4_closed (Rs.join (((Rs.words g).zip #["d", "'", "\""]).map fun x => x.1 ++ x.2) "" ++ m)).bind u4_read_angle := by
  generalize Rs.words g = parts
  by_cases d : parts.isEmpty = true ∨ Int.ofNat parts.size > 3
  · rw [ite_eq_left d, ite_eq_left d]; rfl
  · rw [ite_eq_right d, ite_eq_right d, f1]

/-- A coordinate is the number it writes, else the angle `dmstor` reads in the text with its signs. -/
theorem u4_angle_all (text : String) : angle (α := α) text = (number (α := α) text).or ((u4_typed text).bind u4_read_angle) := by
  have typed : u4_typed text = u4_grouped (u4_turned (String.ofList ((Rs.chars (Rs.trim text)).map u4_mark).toList)) := rfl
  rw [typed, ← u4_mark_eq]
  unfold angle Id.run
  split
  · next w hw => rw [hw]; exact rfl
  · next hn =>
    have hn : number (α := α) text = none := by
      cases k : number (α := α) text with
      | none => rfl
      | some w => exact absurd k (hn w)
    rw [hn, Option.none_or]
    extract_lets s jp1 jp2
    change _ = (u4_grouped (u4_turned s)).bind u4_read_angle
    clear_value s
    have f1 : ∀ s, jp1 () s = (u4_closed s).bind u4_read_angle := by
      intro s
      have h : has_unsigned_group (α := α) s = u4_unsigned s := rfl
      unfold jp1 u4_closed
      rw [h]
      cases u4_unsigned s <;> rfl
    clear_value jp1
    have f2 : ∀ s, jp2 () s = (u4_grouped s).bind u4_read_angle := by
      intro s
      unfold jp2 u4_grouped
      generalize Rs.contains s (Rs.pAny _) = B
      cases B
      · refine (ite_eq_left (by decide : ¬ (false = true))).trans ?_
        rw [ite_eq_right (by decide : ¬ (false = true))]
        unfold u4_last_letter
        cases hb : (Rs.chars s).back? with
        | none => simp only; exact u4_groups_read jp1 f1 _ _
        | some c =>
          simp only
          have hc : Rs.contains (HEMISPHERES (α := α)) (Rs.pChar c) = u4_hemisphere c := rfl
          rw [hc]
          generalize u4_hemisphere c = B
          cases B
          · exact u4_groups_read jp1 f1 _ _
          · exact u4_groups_read jp1 f1 _ _
      · refine (ite_eq_right (by decide : ¬ ¬ (true = true))).trans ?_
        rw [ite_eq_left rfl, f1]
    clear_value jp2
    unfold u4_turned
    have hf : (fun c => Rs.contains (HEMISPHERES (α := α)) (Rs.pChar c)) = u4_hemisphere := rfl
    rw [hf]
    cases (Rs.getO (Rs.chars s) 0).filter u4_hemisphere with
    | none => exact f2 _
    | some c => exact f2 _

/-- A blank between two numbers is refused as soon as one sign is written: `12 30'` does not say what 12 is. Without any sign the groups are degrees, minutes and seconds, and a blank next to a sign or a hemisphere goes. -/
theorem u4_angle_unsigned : u4_typed "12 30'" = none ∧ u4_typed "48° 51 24" = none ∧ u4_typed "48 51' 24" = none ∧ u4_typed "48° 51' 24\" N" = some "48d51'24\"N" ∧ u4_typed "48 51 24" = some "48d51'24\"" := by
  decide +kernel

/-- The check of the program is this one, for every text. -/
theorem u4_unsigned_group (s : String) : has_unsigned_group (α := α) s = true ↔
    ∃ pair ∈ Rs.windowsA (Rs.words s) 2, Rs.endsWith (Rs.idx pair 0) (Rs.pFn u4_figure) = true ∧ Rs.startsWith (Rs.idx pair 1) (Rs.pFn u4_figure) = true := by
  have h : has_unsigned_group (α := α) s = u4_unsigned s := rfl
  rw [h]
  simp only [u4_unsigned, Array.any_eq_true', Bool.and_eq_true]

end ProjModel
