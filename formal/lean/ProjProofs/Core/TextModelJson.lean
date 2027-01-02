import ProjProofs.Reals
import ProjModel.Gen.projections.models.json

/-! # The strings of the JSON reader of the projection models -/

namespace ProjModel.TextE2M

open ProjModel Gen.projections.models.json

def parser (bytes : List Int) (i : ℕ) : Parser := { bytes := bytes.toArray, index := (i : Int) }

theorem getO_at (pre suf : List Int) : Rs.getO (pre ++ suf).toArray (pre.length : Int) = suf.head? := by
  unfold Rs.getO
  rw [List.getElem?_toArray, Int.toNat_natCast, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.head?_eq_getElem?]

/-- `skip` does nothing in front of a byte that is not ASCII white space. -/
theorem skip_stays (pre suf : List Int) (c : Int) (hc : Rs.isAsciiWs c = false) :
    Parser.skip (α := ℝ) (parser (pre ++ c :: suf) pre.length) = parser (pre ++ c :: suf) pre.length := by
  unfold Parser.skip parser
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  obtain ⟨n, hn⟩ : ∃ n, (Rs.loopFuel - 0 + 1 - 1) / 1 = n + 1 :=
    ⟨(Rs.loopFuel - 0 + 1 - 1) / 1 - 1, by unfold Rs.loopFuel; omega⟩
  rw [hn, List.range'_succ, List.forIn_cons]
  have h : Rs.getO (pre ++ c :: suf).toArray (pre.length : Int) = some c := by rw [getO_at]; rfl
  have w : decide (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13) = false := by
    rw [decide_eq_false_iff_not]
    rintro (rfl | rfl | rfl | rfl) <;> revert hc <;> decide
  simp only [h, Option.map_some, Option.getD_some, w, Bool.false_eq_true, not_false_eq_true, if_true, pure_bind]
  rfl

theorem eat_here (pre suf : List Int) (c : Int) (hc : Rs.isAsciiWs c = false) :
    Parser.eat (α := ℝ) (parser (pre ++ c :: suf) pre.length) c
      = (some (), parser (pre ++ c :: suf) (pre.length + 1)) := by
  have h : Rs.getO (pre ++ c :: suf).toArray (pre.length : Int) = some c := by rw [getO_at]; rfl
  have peek : Parser.peek (α := ℝ) (parser (pre ++ c :: suf) pre.length)
      = (some c, parser (pre ++ c :: suf) pre.length) := by
    unfold Parser.peek
    simp only [skip_stays pre suf c hc]
    show (Rs.getO (pre ++ c :: suf).toArray (pre.length : Int), _) = _
    rw [h]
  unfold Parser.eat
  simp only [peek, if_true]
  unfold parser
  rw [Nat.cast_add, Nat.cast_one]
  rfl

/-- The body of a JSON string as a writer escapes quotes and backslashes. -/
def esc : List Char → List Int
  | [] => []
  | c :: r =>
    if c = '"' then 92 :: 34 :: esc r
    else if c = '\\' then 92 :: 92 :: esc r
    else (c.toNat : Int) :: esc r

private abbrev SState := Option (Option String × Parser) × Parser × String

/-- The characters a writer can put as they are, or with a backslash before `"` and `\`: printable ASCII. -/
def Printable (l : List Char) : Prop := ∀ c ∈ l, 32 ≤ c.toNat ∧ c.toNat ≤ 126

/-- A JSON string of printable ASCII, with its quotes and backslashes escaped, reads back as it was, and the
parser stops right after the closing quote. -/
theorem json_string_quoted (pre rest : List Int) (v : List Char) (hv : Printable v) (hl : v.length < Rs.loopFuel) :
    Parser.string (α := ℝ) (parser (pre ++ 34 :: (esc v ++ 34 :: rest)) pre.length)
      = (some (String.ofList v),
          parser (pre ++ 34 :: (esc v ++ 34 :: rest)) (pre.length + 1 + (esc v).length + 1)) := by
  have heat := eat_here pre (esc v ++ 34 :: rest) 34 (by decide)
  generalize hB : pre ++ 34 :: (esc v ++ 34 :: rest) = B at heat ⊢
  unfold Parser.string
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [heat]
  have hlen : v.length < (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)).length := by
    rw [List.length_range']; omega
  generalize List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1) = l at hlen ⊢
  have B1 : B = (pre ++ [34]) ++ (esc v ++ 34 :: rest) := by simp [← hB]
  rw [show (pre.length + 1 + (esc v).length + 1 : ℕ) = (pre ++ [34]).length + (esc v).length + 1 by simp]
  rw [show pre.length + 1 = (pre ++ [34]).length by simp]
  generalize pre ++ [34] = q at B1 ⊢
  rw [show String.ofList v = String.ofList ("".toList ++ v) by simp]
  generalize "" = out
  clear hB hl heat
  induction v generalizing q out l with
  | nil =>
    cases l with
    | nil => simp at hlen
    | cons i l =>
      have h : Rs.getO B.toArray (q.length : Int) = some 34 := by rw [B1, getO_at]; rfl
      rw [List.forIn_cons]
      simp only [parser, h, esc, List.length_nil, List.append_nil, Nat.add_zero, Nat.cast_add,
        Nat.cast_one, String.ofList_toList]
      rfl
  | cons c v ih =>
    cases l with
    | nil => simp at hlen
    | cons i l =>
      have hc := hv c (by simp)
      have hv' : Printable v := fun d hd => hv d (by simp [hd])
      have hlen' : v.length < l.length := by simpa using hlen
      have hof : Char.ofNat c.toNat = c := Char.ofNat_toNat c
      rw [List.forIn_cons]
      by_cases hs : c = '"' ∨ c = '\\'
      · have e : esc (c :: v) = 92 :: (c.toNat : Int) :: esc v := by
          rcases hs with rfl | rfl <;> rfl
        have h1 : Rs.getO B.toArray (q.length : Int) = some 92 := by rw [B1, e, getO_at]; rfl
        have h2 : Rs.getO B.toArray ((q.length : Int) + 1) = some (c.toNat : Int) := by
          have : B = (q ++ [92]) ++ ((c.toNat : Int) :: (esc v ++ 34 :: rest)) := by rw [B1, e]; simp
          have g := getO_at (q ++ [92]) ((c.toNat : Int) :: (esc v ++ 34 :: rest))
          rw [← this, List.length_append, Nat.cast_add] at g
          exact g
        have k := ih hv' l hlen' (q ++ [92, (c.toNat : Int)]) (by rw [B1, e]; simp) (out.push c)
        have n1 : (q ++ [92, (c.toNat : Int)]).length = q.length + 2 := by simp
        have n2 : q.length + 2 + (esc v).length + 1 = q.length + (esc (c :: v)).length + 1 := by
          rw [e]; simp; omega
        have n3 : (out.push c).toList ++ v = out.toList ++ c :: v := by simp
        rw [n1, n2, n3] at k
        rw [← k]
        rcases hs with rfl | rfl <;>
          · simp only [parser, h1, h2, Nat.cast_add, Nat.cast_ofNat, add_assoc]
            rfl
      · rw [not_or] at hs
        have e : esc (c :: v) = (c.toNat : Int) :: esc v := by simp [esc, hs.1, hs.2]
        have h1 : Rs.getO B.toArray (q.length : Int) = some (c.toNat : Int) := by rw [B1, e, getO_at]; rfl
        have n34 : (c.toNat : Int) ≠ 34 := by
          intro h
          exact hs.1 (Char.toNat_inj.mp (show c.toNat = 34 by exact_mod_cast h))
        have n92 : (c.toNat : Int) ≠ 92 := by
          intro h
          exact hs.2 (Char.toNat_inj.mp (show c.toNat = 92 by exact_mod_cast h))
        have rng : (32 : Int) ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ 126 := by omega
        have k := ih hv' l hlen' (q ++ [(c.toNat : Int)]) (by rw [B1, e]; simp) (out.push c)
        have n1 : (q ++ [(c.toNat : Int)]).length = q.length + 1 := by simp
        have n2 : q.length + 1 + (esc v).length + 1 = q.length + (esc (c :: v)).length + 1 := by
          rw [e]; simp; omega
        have n3 : (out.push c).toList ++ v = out.toList ++ c :: v := by simp
        rw [n1, n2, n3] at k
        rw [← k]
        simp only [parser, h1]
        rw [if_pos rng, Int.toNat_natCast, hof, Nat.cast_add, Nat.cast_one]
        rfl

end ProjModel.TextE2M
