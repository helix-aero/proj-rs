import ProjProofs.Reals
import ProjModel.Gen.crs_text

/-! # The PROJJSON reader: literals and strings -/

namespace ProjModel.TextE2J

open ProjModel Gen.crs_text

def parser (text : String) (bytes : List Int) (i : ℕ) : JsonParser := { text := text, bytes := bytes.toArray, index := (i : Int) }

variable (whole : String)

theorem getO_at (pre suf : List Int) : Rs.getO (pre ++ suf).toArray (pre.length : Int) = suf.head? := by
  unfold Rs.getO
  rw [List.getElem?_toArray, Int.toNat_natCast, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.head?_eq_getElem?]

/-- `skip` does nothing in front of a byte that is not ASCII white space. -/
theorem skip_stays (pre suf : List Int) (c : Int) (hc : Rs.isAsciiWs c = false) :
    JsonParser.skip (α := ℝ) (parser whole (pre ++ c :: suf) pre.length) = parser whole (pre ++ c :: suf) pre.length := by
  unfold JsonParser.skip parser
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  obtain ⟨n, hn⟩ : ∃ n, (Rs.loopFuel - 0 + 1 - 1) / 1 = n + 1 :=
    ⟨(Rs.loopFuel - 0 + 1 - 1) / 1 - 1, by unfold Rs.loopFuel; omega⟩
  rw [hn, List.range'_succ, List.forIn_cons]
  have h : Rs.getO (pre ++ c :: suf).toArray (pre.length : Int) = some c := by rw [getO_at]; rfl
  simp only [h, Option.map_some, Option.getD_some, hc, Bool.false_eq_true, not_false_eq_true, if_true, pure_bind]
  rfl

theorem eat_here (pre suf : List Int) (c : Int) (hc : Rs.isAsciiWs c = false) :
    JsonParser.eat (α := ℝ) (parser whole (pre ++ c :: suf) pre.length) c
      = .ok (parser whole (pre ++ c :: suf) (pre.length + 1)) := by
  have h : Rs.getO (pre ++ c :: suf).toArray (pre.length : Int) = some c := by rw [getO_at]; rfl
  have peek : JsonParser.peek (α := ℝ) (parser whole (pre ++ c :: suf) pre.length)
      = (some c, parser whole (pre ++ c :: suf) pre.length) := by
    unfold JsonParser.peek
    simp only [skip_stays whole pre suf c hc]
    show (Rs.getO (pre ++ c :: suf).toArray (pre.length : Int), _) = _
    rw [h]
  unfold JsonParser.eat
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

private abbrev SState := Option (String × JsonParser) × JsonParser × String

/-- The characters a writer can put as they are, or with a backslash before `"` and `\`: printable ASCII. -/
def Printable (l : List Char) : Prop := ∀ c ∈ l, 32 ≤ c.toNat ∧ c.toNat ≤ 126

/-- A JSON string of printable ASCII, with its quotes and backslashes escaped, reads back as it was, and the
parser stops right after the closing quote. -/
theorem json_string_quoted (pre rest : List Int) (v : List Char) (hv : Printable v) (hl : v.length < Rs.loopFuel) :
    JsonParser.string (α := ℝ) (parser whole (pre ++ 34 :: (esc v ++ 34 :: rest)) pre.length)
      = .ok (String.ofList v,
          parser whole (pre ++ 34 :: (esc v ++ 34 :: rest)) (pre.length + 1 + (esc v).length + 1)) := by
  have heat := eat_here whole pre (esc v ++ 34 :: rest) 34 (by decide)
  generalize hB : pre ++ 34 :: (esc v ++ 34 :: rest) = B at heat ⊢
  unfold JsonParser.string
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
  have bind_ok : ∀ {β γ : Type} (a : β) (k : β → Except String γ), (Except.ok a >>= k) = k a := fun _ _ => rfl
  simp only [bind_ok]
  clear hB hl heat
  induction v generalizing q out l with
  | nil =>
    cases l with
    | nil => simp at hlen
    | cons i l =>
      have h : Rs.getO B.toArray (q.length : Int) = some 34 := by rw [B1, getO_at]; rfl
      rw [List.forIn_cons]
      simp only [parser, h, Rs.okOr, bind_ok, esc, List.length_nil, List.append_nil, Nat.add_zero, Nat.cast_add,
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
          · simp only [parser, h1, h2, Rs.okOr, bind_ok, Nat.cast_add, Nat.cast_ofNat, add_assoc]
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
        simp only [parser, h1, Rs.okOr, bind_ok]
        have low : ¬ ((0 : Int) ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ 31) := by omega
        rw [if_neg low, if_pos rng, Int.toNat_natCast, hof, Nat.cast_add, Nat.cast_one]
        rfl

/-- `true`, `false` and `null` are taken exactly when the bytes start with the word, and refused otherwise. -/
theorem literal_exact (pre suf text : List Int) (c : Int) (hc : Rs.isAsciiWs c = false) (value : Value ℝ) :
    JsonParser.literal (α := ℝ) (parser whole (pre ++ c :: suf) pre.length) text.toArray value
      = if text.isPrefixOf (c :: suf) = true then .ok (value, parser whole (pre ++ c :: suf) (pre.length + text.length))
        else .error "PROJJSON literal is not valid" := by
  have hslice : Rs.slice (pre ++ c :: suf).toArray (pre.length : Int) (Int.ofNat (pre ++ c :: suf).toArray.size)
      = (c :: suf).toArray := by
    apply Array.toList_inj.mp
    simp [Rs.slice, List.extract_eq_take_drop]
    omega
  have cond : (pre.length : Int) ≤ Int.ofNat (pre ++ c :: suf).toArray.size
      ∧ Int.ofNat (pre ++ c :: suf).toArray.size ≤ Int.ofNat (pre ++ c :: suf).toArray.size := by
    refine ⟨?_, le_refl _⟩
    simp; omega
  unfold JsonParser.literal
  simp only [skip_stays whole pre suf c hc]
  unfold parser
  simp only [if_pos cond, hslice, Option.map_some, Option.getD_some]
  rw [List.size_toArray, show Int.ofNat text.length = (text.length : Int) from rfl, ← Nat.cast_add]
  rfl

end ProjModel.TextE2J
