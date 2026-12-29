import ProjProofs.Reals
import ProjModel.Gen.crs_text

/-! # The quoted strings of a WKT text -/

namespace ProjModel.TextE2W

open ProjModel

theorem slen_ofList (l : List Char) : Rs.slen (String.ofList l) = (Rs.bytesOf l : Int) := by
  have : (String.ofList l).utf8ByteSize = Rs.bytesOf l := by
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
        rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
      rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton]
      simp [Rs.bytesOf]
  unfold Rs.slen; exact_mod_cast this

theorem takeBytes_append (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, if_pos (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem sliceStr_mid (a b c : List Char) :
    Rs.sliceStr (String.ofList (a ++ b ++ c)) (Rs.bytesOf a) (Rs.bytesOf a + Rs.bytesOf b) = String.ofList b := by
  unfold Rs.sliceStr Rs.getStr
  rw [if_neg (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)]
  have h1 : ((Rs.bytesOf a : Int) + Rs.bytesOf b).toNat = Rs.bytesOf (a ++ b) := by
    unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  have h2 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf (a ++ b)) = some (a ++ b) := takeBytes_append _ _
  have h3 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf a) = some a := by
    rw [List.append_assoc]; exact takeBytes_append _ _
  rw [List.append_assoc] at h2 h3
  rw [String.toList_ofList, h1, Int.toNat_natCast, List.append_assoc a b c, h2, h3]
  simp

/-- A name as WKT writes it between quotes: each quote doubled. -/
def esc : List Char → List Char
  | [] => []
  | c :: r => if c = '"' then '"' :: '"' :: esc r else c :: esc r

theorem rest_from (a b : List Char) :
    Rs.sliceStr (String.ofList (a ++ b)) (Rs.bytesOf a) (Rs.slen (String.ofList (a ++ b))) = String.ofList b := by
  have h := sliceStr_mid a b []
  rw [List.append_nil] at h
  have hs : Rs.slen (String.ofList (a ++ b)) = (Rs.bytesOf a : Int) + Rs.bytesOf b := by
    rw [slen_ofList]; unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; push_cast; ring
  rw [hs]; exact h

def at_ (text : String) (pre : List Char) : Gen.crs_text.WktParser := { text := text, index := (Rs.bytesOf pre : Int) }

theorem bump_char (pre r : List Char) (c : Char) :
    Gen.crs_text.WktParser.bump (α := ℝ) (at_ (String.ofList (pre ++ c :: r)) pre)
      = (some c, at_ (String.ofList (pre ++ c :: r)) (pre ++ [c])) := by
  unfold Gen.crs_text.WktParser.bump at_
  have h : Rs.getO (Rs.chars (String.ofList (c :: r))) 0 = some c := by
    simp [Rs.getO, Rs.chars]
  simp only [rest_from, h]
  have e : (Rs.bytesOf pre : Int) + Int.ofNat c.utf8Size = (Rs.bytesOf (pre ++ [c]) : Int) := by
    unfold Rs.bytesOf; simp
  simp only [e]
  rfl

private abbrev SState := Option (String × Gen.crs_text.WktParser) × Gen.crs_text.WktParser × String

private noncomputable def sstep (s : SState) : Except String (ForInStep SState) :=
  let b := Gen.crs_text.WktParser.bump (α := ℝ) s.2.1
  match b.1 with
  | some '"' =>
    if (Rs.startsWith (Rs.sliceStr b.2.text b.2.index (Rs.slen b.2.text)) (Rs.pChar '"')) = true then
      pure (.yield (none, { b.2 with index := b.2.index + 1 }, s.2.2.push '"'))
    else pure (.done (some (s.2.2, b.2), b.2, s.2.2))
  | some ch => pure (.yield (none, b.2, s.2.2.push ch))
  | none => do
    throw "WKT string is not closed"
    pure (.yield (none, b.2, s.2.2))

private theorem string_run (text : String) (rest : List Char) (hr : rest.head? ≠ some '"') (v pre : List Char)
    (ht : text = String.ofList (pre ++ (esc v ++ '"' :: rest))) (out : String) (l : List ℕ) (hl : v.length < l.length) :
    ∃ p s, (forIn l ((none, at_ text pre, out) : SState) (fun _ s => sstep s) : Except String SState)
      = .ok (some (String.ofList (out.toList ++ v), at_ text (pre ++ esc v ++ ['"'])), p, s) := by
  induction v generalizing pre out l with
  | nil =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      simp only [esc, List.nil_append] at ht
      have hb := bump_char pre rest '"'
      rw [← ht] at hb
      have hrest : Rs.startsWith (Rs.sliceStr text (Rs.bytesOf (pre ++ ['"'])) (Rs.slen text)) (Rs.pChar '"') = false := by
        have e : text = String.ofList ((pre ++ ['"']) ++ rest) := by rw [ht]; simp
        rw [e, rest_from]
        unfold Rs.startsWith
        rw [String.toList_ofList]
        cases rest with
        | nil => rfl
        | cons d t =>
          have : d ≠ '"' := by simpa using hr
          simp [Rs.pChar, Rs.pFn, this]
      have hs : sstep (none, at_ text pre, out)
          = .ok (.done (some (out, at_ text (pre ++ ['"'])), at_ text (pre ++ ['"']), out)) := by
        unfold sstep
        simp only [hb]
        rw [if_neg (by show ¬ Rs.startsWith (Rs.sliceStr text (Rs.bytesOf (pre ++ ['"'])) (Rs.slen text)) _ = true
                       rw [hrest]; simp)]
        rfl
      rw [List.forIn_cons, hs]
      exact ⟨at_ text (pre ++ ['"']), out, by simp [esc]; rfl⟩
  | cons c v ih =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      have hl' : v.length < l.length := by simpa using hl
      by_cases hc : c = '"'
      · subst hc
        simp only [esc, if_true, List.cons_append] at ht
        have hb := bump_char pre ('"' :: (esc v ++ '"' :: rest)) '"'
        rw [← ht] at hb
        have hq : Rs.startsWith (Rs.sliceStr text (Rs.bytesOf (pre ++ ['"'])) (Rs.slen text)) (Rs.pChar '"') = true := by
          have e : text = String.ofList ((pre ++ ['"']) ++ ('"' :: (esc v ++ '"' :: rest))) := by rw [ht]; simp
          rw [e, rest_from]
          unfold Rs.startsWith
          rw [String.toList_ofList]
          simp [Rs.pChar, Rs.pFn]
        have hi : ({ at_ text (pre ++ ['"']) with index := (at_ text (pre ++ ['"'])).index + 1 } : Gen.crs_text.WktParser)
            = at_ text (pre ++ ['"', '"']) := by
          unfold at_
          have h1 : Char.utf8Size '"' = 1 := by decide
          simp [Rs.bytesOf, h1, add_assoc]
        have hs : sstep (none, at_ text pre, out) = .ok (.yield (none, at_ text (pre ++ ['"', '"']), out.push '"')) := by
          unfold sstep
          simp only [hb]
          rw [if_pos (by exact hq), hi]
          rfl
        rw [List.forIn_cons, hs]
        obtain ⟨p, s, h⟩ := ih (pre ++ ['"', '"']) (by rw [ht]; simp) (out.push '"') l hl'
        refine ⟨p, s, ?_⟩
        simp only [bind, Except.bind]
        rw [h]
        simp [esc]
      · simp only [esc, if_neg hc, List.cons_append] at ht
        have hb := bump_char pre (esc v ++ '"' :: rest) c
        rw [← ht] at hb
        have hs : sstep (none, at_ text pre, out) = .ok (.yield (none, at_ text (pre ++ [c]), out.push c)) := by
          unfold sstep
          simp only [hb]
          rfl
        rw [List.forIn_cons, hs]
        obtain ⟨p, s, h⟩ := ih (pre ++ [c]) (by rw [ht]; simp) (out.push c) l hl'
        refine ⟨p, s, ?_⟩
        simp only [bind, Except.bind]
        rw [h]
        simp [esc, hc]

/-- A quoted WKT string with its quotes doubled reads back as the name, and the parser stops right after the
closing quote. -/
theorem wkt_string_quoted (pre v rest : List Char) (hr : rest.head? ≠ some '"') (hl : v.length < Rs.loopFuel) :
    Gen.crs_text.WktParser.string (α := ℝ)
        (at_ (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) pre)
      = .ok (String.ofList v,
          at_ (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) (pre ++ '"' :: esc v ++ ['"'])) := by
  have hb := bump_char pre (esc v ++ '"' :: rest) '"'
  have hlen : v.length < (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)).length := by
    rw [List.length_range']; omega
  obtain ⟨p, s, h⟩ := string_run (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) rest hr v (pre ++ ['"'])
    (by simp) "" _ hlen
  unfold Gen.crs_text.WktParser.string
  simp only [hb, ne_eq, not_true_eq_false, if_false, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  change ((forIn (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1))
      ((none, at_ (String.ofList (pre ++ '"' :: (esc v ++ '"' :: rest))) (pre ++ ['"']), "") : SState)
      (fun _ s => sstep s) : Except String SState) >>= _) = _
  rw [h]
  simp
  rfl

end ProjModel.TextE2W
