import ProjProofs.Core.TextWords
import ProjProofs.Iso.TxWktNode
import ProjProofs.Iso.M8Names
import ProjModel.Gen.iso19111.wkt_grammar.s00
import ProjModel.Gen.iso19111.suggest.s00
import ProjModel.Gen.iso19111.transform_export.s02

/-! # Small readers of texts: the names of the grammar, quotes, prefixes -/

namespace ProjModel.R3Text

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-! ## The tables of the WKT grammar -/

/-- `cell` reads the table, and answers 0 for an index outside of it, negative ones included. -/
theorem r3_cell (t : Array Int) (i : Int) (h : t.size ≤ 2 ^ 64) :
    (∀ (_ : 0 ≤ i) (l : i.toNat < t.size), wkt_grammar.cell (α := α) t i = t[i.toNat])
      ∧ ((i < 0 ∨ (t.size : Int) ≤ i) → wkt_grammar.cell (α := α) t i = 0) := by
  constructor
  · intro h0 l
    unfold wkt_grammar.cell
    rw [ite_eq_left (⟨h0, by omega⟩ : 0 ≤ i ∧ i ≤ 2 ^ 64 - 1)]
    simp [Except.toOption, Rs.getO, l]
  · intro g
    unfold wkt_grammar.cell
    by_cases c : 0 ≤ i ∧ i ≤ 2 ^ 64 - 1
    · have : ¬ i.toNat < t.size := by omega
      rw [ite_eq_left c]
      simp [Except.toOption, Rs.getO, this]
    · rw [ite_eq_right c]; simp [Except.toOption]

/-- A token number that the scanner cannot give is the undefined token. -/
theorem r3_translate (t : wkt_grammar.Tables) (k : Int) :
    (¬ (0 ≤ k ∧ k ≤ t.yymaxutok) → t.translate (α := α) k = t.yyundeftok)
      ∧ (t.translate (α := α) k = t.yyundeftok ∨ t.translate (α := α) k = 0 ∨ t.translate (α := α) k ∈ t.yytranslate) := by
  unfold wkt_grammar.Tables.translate
  constructor
  · intro h
    rw [ite_eq_right]
    simpa using h
  · split_ifs with h
    · right
      unfold wkt_grammar.cell
      rcases e : ((if 0 ≤ k ∧ k ≤ (2 ^ 64 - 1) then Except.ok k else Except.error ()).toOption.bind
        (fun (i : Int) => Rs.getO t.yytranslate i) : Option Int) with _ | v
      · left; rfl
      · right
        change v ∈ _
        obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.1 e
        exact Array.mem_of_getElem? hj
    · exact Or.inl rfl

/-- How bison writes a name between quotes. -/
def bison : List Char → List Char
  | [] => []
  | c :: r => if c = '\\' then '\\' :: '\\' :: bison r else c :: bison r

private theorem r3_run (f : ℕ → Option String × String × Array Char → Id (ForInStep (Option String × String × Array Char)))
    (hc : ∀ i c out r, c ≠ '\'' → c ≠ ',' → c ≠ '\\' → c ≠ '"' →
      f i (none, out, (c :: r).toArray) = pure (.yield (none, out.push c, r.toArray)))
    (hb : ∀ i out r, f i (none, out, ('\\' :: '\\' :: r).toArray) = pure (.yield (none, out.push '\\', r.toArray)))
    (s : List Char) (hs : ∀ c ∈ s, c ≠ '\'' ∧ c ≠ ',' ∧ c ≠ '"') (rest : List Char) (e : Option String × String × Array Char)
    (he : ∀ i, f i (none, String.ofList s, rest.toArray) = pure (.done e)) (l : List ℕ) (hl : s.length < l.length) :
    forIn l (none, "", (bison s ++ rest).toArray) f = pure e := by
  suffices h : ∀ (a b : List Char), s = a ++ b → ∀ l : List ℕ, b.length < l.length →
      forIn l (none, String.ofList a, (bison b ++ rest).toArray) f = pure e from h [] s rfl l hl
  intro a b
  induction b generalizing a with
  | nil =>
    intro e1 l hl
    cases l with
    | nil => simp at hl
    | cons i l =>
      rw [List.append_nil] at e1; subst e1
      rw [List.forIn_cons]
      change (f i (none, _, rest.toArray) >>= _) = _
      rw [he]; rfl
  | cons c b ih =>
    intro e1 l hl
    cases l with
    | nil => simp at hl
    | cons i l =>
      obtain ⟨h1, h2, h3⟩ := hs c (by simp [e1])
      have p : (String.ofList a).push c = String.ofList (a ++ [c]) := by
        apply String.toList_inj.1; simp
      have g := ih (a ++ [c]) (by simp [e1]) l (by simpa using hl)
      rw [List.forIn_cons, bison]
      by_cases k : c = '\\'
      · subst k
        rw [ite_eq_left rfl]
        change (f i (none, _, ('\\' :: '\\' :: (bison b ++ rest)).toArray) >>= _) = _
        rw [hb, p]; exact g
      · rw [ite_eq_right k]
        change (f i (none, _, (c :: (bison b ++ rest)).toArray) >>= _) = _
        rw [hc _ _ _ _ h1 h2 k h3, p]; exact g

private theorem r3_getO_cons (c : Char) (r : List Char) : Rs.getO (c :: r).toArray 0 = some c := rfl

private theorem r3_slice_cons (c : Char) (r : List Char) :
    Rs.slice (c :: r).toArray 1 (Int.ofNat (c :: r).toArray.size) = r.toArray := TextE2.slice_tail _

/-- `yytnamerr`: a name that bison wrote between quotes loses them and its doubled backslashes; with an apostrophe or a
comma before the closing quote it is shown as it is, like a name that has no quote in front. -/
theorem r3_tnamerr (s t : List Char) (hs : ∀ c ∈ s, c ≠ '\'' ∧ c ≠ ',' ∧ c ≠ '"') (len : s.length < 1000000) :
    wkt_grammar.tnamerr (α := α) (String.ofList ('"' :: (bison s ++ '"' :: t))) = String.ofList s
      ∧ (∀ c, c = '\'' ∨ c = ',' → wkt_grammar.tnamerr (α := α) (String.ofList ('"' :: (bison s ++ c :: t)))
          = String.ofList ('"' :: (bison s ++ c :: t)))
      ∧ (∀ n : String, n.toList.head? ≠ some '"' → wkt_grammar.tnamerr (α := α) n = n) := by
  have strip : ∀ l, Rs.stripPrefix (String.ofList ('"' :: l)) (Rs.pChar '"') = some (String.ofList l) := by
    intro l; simp [Rs.stripPrefix, Rs.pChar, Rs.pFn]
  refine ⟨?_, ?_, ?_⟩
  · unfold wkt_grammar.tnamerr
    simp only [strip, Rs.chars, String.toList_ofList, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    rw [r3_run (s := s) (hs := hs) (rest := '"' :: t) (e := (some (String.ofList s), String.ofList s, t.toArray))]
    case he => intro i; simp only [r3_getO_cons, r3_slice_cons]
    case hl => rw [List.length_range']; simpa [Rs.loopFuel] using len
    case hc =>
      intro i c out r h1 h2 h3 h4
      simp only [r3_getO_cons, r3_slice_cons]
    case hb =>
      intro i out r
      simp only [r3_getO_cons, r3_slice_cons, ne_eq, not_true, ite_false]
    rfl
  · intro c hc
    unfold wkt_grammar.tnamerr
    simp only [strip, Rs.chars, String.toList_ofList, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    rw [r3_run (s := s) (hs := hs) (rest := c :: t) (e := (some (String.ofList ('"' :: (bison s ++ c :: t))), String.ofList s, t.toArray))]
    case he => intro i; rcases hc with rfl | rfl <;> simp only [r3_getO_cons, r3_slice_cons]
    case hl => rw [List.length_range']; simpa [Rs.loopFuel] using len
    case hc =>
      intro i c out r h1 h2 h3 h4
      simp only [r3_getO_cons, r3_slice_cons]
    case hb =>
      intro i out r
      simp only [r3_getO_cons, r3_slice_cons, ne_eq, not_true, ite_false]
    rfl
  · intro n h
    have : Rs.stripPrefix n (Rs.pChar '"') = none := by
      cases e : n.toList with
      | nil => simp [Rs.stripPrefix, Rs.pChar, Rs.pFn, e]
      | cons c r => simp [Rs.stripPrefix, Rs.pChar, Rs.pFn, e] at h ⊢; exact h
    unfold wkt_grammar.tnamerr
    rw [this]; rfl

/-! ## Quotes -/

/-- A value between quotes keeps its outer quotes and has each inner one doubled; any other
value is written as it is. -/
theorem r3_escape_quoted (t : String) :
    (wkt_import.escape_quoted (α := α) (String.ofList ('"' :: (t.toList ++ ['"'])))).toList
        = '"' :: (t.toList.flatMap (fun c => if c = '"' then ['"', '"'] else [c]) ++ ['"'])
      ∧ (∀ v : String, v.toList.head? ≠ some '"' → wkt_import.escape_quoted (α := α) v = v) := by
  constructor
  · have := TxWktNode.escape_written (v := String.ofList ('"' :: (t.toList ++ ['"']))) (s := _)
      (by rw [String.toList_ofList]; exact .quoted t.toList)
    have e : ∀ l : List Char, TxWktNode.esc l = l.flatMap (fun c => if c = '"' then ['"', '"'] else [c]) := by
      intro l
      induction l with
      | nil => rfl
      | cons c l ih => rw [TxWktNode.esc, List.flatMap_cons, ← ih]; split_ifs <;> rfl
    rw [← e]
    exact this
  · intro v h
    unfold wkt_import.escape_quoted
    rw [ite_eq_right]
    · rfl
    · rintro ⟨⟨-, h2⟩, -⟩
      unfold Rs.startsWith Rs.pChar Rs.pFn at h2
      cases e : v.toList with
      | nil => simp [e] at h2
      | cons c r => simp [e] at h2 h; exact h h2

/-! ## Prefixes and lists of names -/

/-- The kinds of temporal axes, without regard to case. -/
theorem r3_is_temporal_cs_type (s : String) : wkt_import.is_temporal_cs_type (α := α) s = true ↔
    Rs.lower s ∈ ["temporal", "temporaldatetime", "temporalcount", "temporalmeasure"] := by
  have a : Rs.lower "temporal" = "temporal" := by decide
  have b : Rs.lower "TemporalDateTime" = "temporaldatetime" := by decide
  have c : Rs.lower "TemporalCount" = "temporalcount" := by decide
  have d : Rs.lower "TemporalMeasure" = "temporalmeasure" := by decide
  simp [wkt_import.is_temporal_cs_type, wkt_import.matches_any, wkt_import.ci_eq, Rs.eqIgnoreCase, a, b, c, d]

private theorem r3_bytes_size (a : String) : ((Rs.bytes a).toList.length : Int) = Rs.slen a := by
  simp [Rs.bytes, Rs.slen]

private theorem r3_take (a : Array Int) (n : Int) : (Rs.slice a 0 n).toList = a.toList.take n.toNat := by
  simp [Rs.slice, List.extract_eq_take_drop]

/-- `ci_starts`: the bytes of the keyword are the first bytes of the text, without regard to the case of the ASCII letters. -/
theorem r3_ci_starts (s t : String) : wkt_import.ci_starts (α := α) s t = true ↔
    (Rs.bytes t).toList.map Rs.lowerI <+: (Rs.bytes s).toList.map Rs.lowerI := by
  have hs := r3_bytes_size s
  have ht := r3_bytes_size t
  have e : (Rs.slen t).toNat = ((Rs.bytes t).toList.map Rs.lowerI).length := by rw [List.length_map]; omega
  unfold wkt_import.ci_starts
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← Array.toList_inj, Array.toList_map, Array.toList_map, r3_take,
    List.map_take, e, List.prefix_iff_eq_take]
  constructor
  · rintro ⟨-, h⟩; exact h.symm
  · intro h
    refine ⟨?_, h.symm⟩
    have := congrArg List.length h
    rw [List.length_take, List.length_map, List.length_map] at this
    omega

/-- The operations that go first in a list of candidates are those whose name holds one of six names. -/
theorem r3_priority_operation (n : String) : suggest.priority_operation (α := α) n = true ↔
    ∃ p ∈ ["NAD83 to NAD83(HARN) (47)", "NAD83 to NAD83(HARN) (48)", "NAD83 to NAD83(HARN) (49)", "NAD83 to NAD83(HARN) (50)",
      "GDA94 to WGS 84 (1)", "GDA2020 to WGS 84 (2)"], p.toList <:+: n.toList := by
  simp only [suggest.priority_operation, Bool.or_eq_true, M8Names.contains_iff, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, or_assoc]

/-- `has_d_prefix`: the two first bytes are `D_` or `d_`. -/
theorem r3_has_d_prefix (s : String) : identify.has_d_prefix (α := α) s = true ↔
    ∃ a r, (a = 68 ∨ a = 100) ∧ (Rs.bytes s).toList = a :: 95 :: r := by
  have low : ∀ n : Int, Rs.lowerI n = 100 ↔ n = 68 ∨ n = 100 := by
    intro n; unfold Rs.lowerI Rs.isUpper; split_ifs with h <;> simp at h <;> omega
  have low' : ∀ n : Int, Rs.lowerI n = 95 ↔ n = 95 := by
    intro n; unfold Rs.lowerI Rs.isUpper; split_ifs with h <;> simp at h <;> omega
  have k : (#[(68 : Int), 95].map Rs.lowerI) = #[100, 95] := by simp [Rs.lowerI, Rs.isUpper]
  unfold identify.has_d_prefix
  rw [k]
  generalize Rs.bytes s = b
  obtain ⟨l⟩ := b
  match l with
  | [] => simp
  | [x] => simp
  | x :: y :: r =>
    have : (0 : Int) ≤ 2 ∧ (2 : Int) ≤ Int.ofNat (x :: y :: r).toArray.size := by simp; omega
    rw [ite_eq_left this]
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, ← Array.toList_inj, Array.toList_map, r3_take]
    simp [low, low']
    grind

private theorem r3_lower_size (c : Char) : (Rs.lowerC c).utf8Size = c.utf8Size := by
  unfold Rs.lowerC
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n, n = c.toNat := ⟨_, rfl⟩
    have e : c = Char.ofNat n := by rw [hn, Char.ofNat_toNat]
    have : 65 ≤ n ∧ n ≤ 90 := by simp [Rs.isUpper, Rs.cp] at h; omega
    rw [← hn, e]
    obtain ⟨h1, h2⟩ := this
    clear hn e h
    interval_cases n <;> decide
  · rfl

private theorem r3_takeBytes_prefix (l f : List Char) (n : ℕ) (h : Rs.takeBytes l n = some f) : f <+: l := by
  induction l generalizing n f with
  | nil =>
    cases n with
    | zero => simp [Rs.takeBytes] at h; simp [← h]
    | succ n => simp [Rs.takeBytes] at h
  | cons c l ih =>
    cases n with
    | zero =>
      rw [show Rs.takeBytes (c :: l) 0 = some [] from rfl] at h
      cases h; exact List.nil_prefix
    | succ n =>
      rw [Rs.takeBytes] at h
      · split_ifs at h with g
        obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (List.prefix_cons_inj c).2 (ih _ _ h1)
      · simp

/-- `starts_unknown_based`: the name starts with "Unknown based on ", without regard to case. -/
theorem r3_starts_unknown_based (s : String) : identify.starts_unknown_based (α := α) s = true ↔
    ∃ a b, s.toList = a ++ b ∧ a.map Rs.lowerC = "unknown based on ".toList := by
  have low : Rs.lower "Unknown based on " = "unknown based on " := by decide
  have len : Rs.slen "Unknown based on " = 17 := by decide
  have whole : identify.starts_unknown_based (α := α) s = (Rs.lower (Rs.sliceStr s 0 17) == "unknown based on ") := by
    unfold identify.starts_unknown_based identify.UNKNOWN_BASED_ON Rs.eqIgnoreCase Rs.sliceStr
    rw [low, len]
    cases Rs.getStr s 0 17 with
    | none => exact (by decide : false = (Rs.lower "" == "unknown based on "))
    | some head => rfl
  rw [whole, beq_iff_eq]
  constructor
  · intro h
    unfold Rs.sliceStr Rs.getStr at h
    rw [ite_eq_right (by decide)] at h
    cases e : Rs.takeBytes s.toList (17 : Int).toNat with
    | none =>
      rw [e] at h
      exact absurd (show Rs.lower "" = _ from h) (by decide)
    | some f =>
      have z : Rs.takeBytes s.toList (0 : Int).toNat = some [] := by cases s.toList <;> rfl
      rw [e, z] at h
      obtain ⟨b, hb⟩ := r3_takeBytes_prefix _ _ _ e
      refine ⟨f, b, hb.symm, ?_⟩
      have := congrArg String.toList h
      simpa [Rs.lower] using this
  · rintro ⟨a, b, h, k⟩
    have sz : Rs.bytesOf a = 17 := by
      have : Rs.bytesOf (a.map Rs.lowerC) = Rs.bytesOf a := by
        unfold Rs.bytesOf
        rw [List.map_map]
        congr 1
        exact List.map_congr_left fun c _ => r3_lower_size c
      rw [← this, k]; decide
    have e : s = String.ofList ([] ++ a ++ b) := by rw [List.nil_append, ← h, String.ofList_toList]
    have := TextE2.sliceStr_mid [] a b
    rw [sz, ← e] at this
    rw [show Rs.sliceStr s 0 17 = String.ofList a from this]
    unfold Rs.lower
    rw [String.toList_ofList, k]; rfl

/-- `proj_linear_name`: the id is that of a linear unit of the PROJ table whose size is the factor asked for, within 1e-10 of
it; no unit has the factor 0. -/
theorem r3_proj_linear_name (f : ℝ) :
    (∀ n, transform_export.proj_linear_name (α := ℝ) f = some n →
      ∃ u ∈ Gen.projections.conversions.named_units (α := ℝ), u.linear = true ∧ u.id' = n ∧ |u.factor - f| < 1.0e-10 * |f|)
      ∧ transform_export.proj_linear_name (α := ℝ) 0 = none := by
  have e : ∀ f : ℝ, transform_export.proj_linear_name (α := ℝ) f = Gen.projections.conversions.linear_proj_unit (α := ℝ) f := fun _ => rfl
  constructor
  · intro n h
    rw [e] at h
    unfold Gen.projections.conversions.linear_proj_unit at h
    obtain ⟨u, hu, g⟩ := Array.exists_of_findSome?_eq_some h
    split_ifs at g with c
    rw [Bool.and_eq_true, decide_eq_true_eq] at c
    exact ⟨u, hu, c.1, Option.some.inj g, c.2⟩
  · rw [e]
    unfold Gen.projections.conversions.linear_proj_unit
    rw [Array.findSome?_eq_none_iff]
    intro u _
    rw [ite_eq_right]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨-, h⟩
    change |u.factor - 0| < 1.0e-10 * |(0 : ℝ)| at h
    rw [abs_zero, mul_zero] at h
    exact absurd h (not_lt.2 (abs_nonneg _))

end ProjModel.R3Text
