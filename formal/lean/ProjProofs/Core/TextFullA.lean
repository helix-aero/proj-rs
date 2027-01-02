import ProjProofs.Core.TextDms
import ProjProofs.Core.TextStrtod

/-! # `strtod_before_d` on a decimal numeral, and `dmstor` on `DdM'S"H` with no hypothesis on it -/

namespace ProjModel.TextF2

open ProjModel ProjModel.TextE2N ProjModel.TextE2D

private theorem copy_loop (L : List Int) (hk : ∀ c ∈ L, Kept c) (hlen : L.length ≤ 63)
    (f : ℕ → Array Int × Int → Id (ForInStep (Array Int × Int)))
    (hf : ∀ k (s : Array Int × Int), f k s = if ¬(Int.ofNat s.1.size < Gen.dms.MAX_WORK (α := ℝ) - 1 ∧
          (Option.map (fun c => Rs.isGraphic c || decide (c = 194) || decide (c = 176))
            (Rs.getO L.toArray s.2)).getD false = true)
      then pure (.done (s.1, s.2)) else pure (.yield (s.1.push (Rs.idx L.toArray s.2), s.2 + 1)))
    (suf pre : List Int) (e : L = pre ++ suf) (l : List ℕ) (hl : suf.length < l.length) :
    (forIn l (pre.toArray, (pre.length : Int)) f : Id _) = pure (L.toArray, (L.length : Int)) := by
  induction suf generalizing pre l with
  | nil =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      rw [List.append_nil] at e
      subst e
      rw [List.forIn_cons, hf, if_pos]
      · rfl
      · simp only [getO_nat, List.getElem?_eq_none (le_refl _)]; simp
  | cons c suf ih =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      have hg : L[pre.length]? = some c := by rw [e]; simp
      have hpre : pre.length < 63 := by
        have := congrArg List.length e
        simp at this; omega
      rw [List.forIn_cons, hf, if_neg]
      · simp only [pure_bind]
        have hi : Rs.idx L.toArray (pre.length : Int) = c := by simp [Rs.idx, hg]
        have := ih (pre ++ [c]) (by simp [e]) r (by simpa using hl)
        rw [hi]
        simpa using this
      · rw [not_not]
        refine ⟨?_, ?_⟩
        · simp [Gen.dms.MAX_WORK]; omega
        · rw [getO_nat, hg]; exact hk c (by rw [e]; simp)
/-- A decimal numeral: digits, then optionally a point and more digits. -/
structure Num10 where
  ip : List Char
  point : Bool
  fp : List Char
def Num10.text (n : Num10) : List Char := n.ip ++ (if n.point then '.' :: n.fp else [])
noncomputable def Num10.val (n : Num10) : ℝ := (TextE2N.val (n.ip ++ n.fp) : ℝ) / 10 ^ n.fp.length
structure Num10.Ok (n : Num10) : Prop where
  ip : Digits n.ip
  fp : Digits n.fp
  ne : n.ip ≠ []
  pt : n.point = false → n.fp = []
  il : n.ip.length ≤ 63
  fl : n.fp.length ≤ 63
theorem Num10.mem_text {n : Num10} (h : n.Ok) : ∀ c ∈ n.text, c = '.' ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h1
  · exact Or.inr (digit_range (h.ip c h1))
  · cases hp : n.point
    · simp [hp] at h1
    · simp only [hp, if_true, List.mem_cons] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (digit_range (h.fp c h1))
/-- The number is read whole, whatever follows, as long as what follows is not a digit, `.`, `e` or `E`;
a `d` or `D` after it cuts the text there. -/
theorem strtod_before_d_decimal (n : Num10) (h : n.Ok) (rest : List Char)
    (hr : ∀ c, rest.head? = some c → Rs.isDigit (byte c) = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E') :
    Gen.dms.strtod_before_d (α := ℝ) (bytes (n.text ++ rest)) = (n.val, (n.text.length : Int)) := by
  have hnum : ∀ x ∈ n.text.map byte, (decide (x = 100) || decide (x = 68)) = false := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have h46 : c = '.' → c.toNat = 46 := by rintro rfl; rfl
    have : c.toNat ≠ 100 ∧ c.toNat ≠ 68 := by
      rcases Num10.mem_text h c hc with h1 | h1
      · have := h46 h1; constructor <;> omega
      · constructor <;> omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, byte]
    exact ⟨decide_eq_false (by exact_mod_cast this.1), decide_eq_false (by exact_mod_cast this.2)⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (((bytes (n.text ++ rest)).findIdx? (fun c => decide (c = 100) || decide (c = 68))).map Int.ofNat).getD
      (Int.ofNat (bytes (n.text ++ rest)).size) = ((n.text.length + k : ℕ) : Int) := by
    simp only [bytes, List.findIdx?_toArray, List.map_append, List.findIdx?_append,
      List.findIdx?_eq_none_iff.mpr hnum, Option.none_or, List.size_toArray, List.length_append, List.length_map]
    cases (rest.map byte).findIdx? (fun c => decide (c = 100) || decide (c = 68)) with
    | none => exact ⟨rest.length, by simp⟩
    | some i => exact ⟨i, by simp [Nat.add_comm]⟩
  have hs : Rs.slice (bytes (n.text ++ rest)) 0 ((n.text.length + k : ℕ) : Int) = bytes (n.text ++ rest.take k) := by
    apply Array.toList_inj.mp
    have e1 : ((n.text.length : Int) + (k : Int)).toNat = n.text.length + k := by omega
    simp [Rs.slice, bytes, List.extract_eq_take_drop, List.take_append, List.map_take, e1, List.take_of_length_le]
  unfold Gen.dms.strtod_before_d
  simp only [hk, hs]
  have hl : n.ip.length < Rs.loopFuel := by have := h.il; unfold Rs.loopFuel; omega
  refine strtod_decimal n.ip n.fp (rest.take k) h.ip h.fp h.ne n.point h.pt hl (by have := h.fl; omega) ?_
  intro c hc
  refine hr c ?_
  cases rest with
  | nil => simp at hc
  | cons a t =>
    cases k with
    | zero => simp at hc
    | succ k => simpa using hc
theorem starts {n : Num10} (h : n.Ok) : Starts (n.text.map byte) := by
  obtain ⟨c, t, e⟩ := List.exists_cons_of_ne_nil h.ne
  refine ⟨byte c, (t ++ (if n.point then '.' :: n.fp else [])).map byte, by simp [Num10.text, e], ?_⟩
  rw [h.ip c (by simp [e])]; rfl
theorem kept_num {n : Num10} (h : n.Ok) : ∀ c ∈ n.text.map byte, Kept c := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have h46 : c = '.' → c.toNat = 46 := by rintro rfl; rfl
  have : 33 ≤ c.toNat ∧ c.toNat ≤ 126 := by
    rcases Num10.mem_text h c hc with h1 | h1
    · have := h46 h1; constructor <;> omega
    · constructor <;> omega
  unfold Kept Rs.isGraphic byte
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega
/-- The bytes of `DdM'S"H`. -/
def dmsText (d m s : Num10) (h : Char) : List Char := d.text ++ 'd' :: (m.text ++ '\'' :: (s.text ++ ['"', h]))
/-- `DdM'S"H` with decimal numerals and a hemisphere letter `NnEe` (`neg = false`) or `SsWw`: the angle is
`±(D + M/60 + S/3600)` in units of `DEG_TO_RAD` and every byte is read. At most 63 bytes. -/
theorem dmstor_dms_text (d m s : Num10) (hd : d.Ok) (hm : m.Ok) (hs : s.Ok) (h : Char) (neg : Bool)
    (hh : h ∈ (if neg then ['S', 's', 'W', 'w'] else ['N', 'n', 'E', 'e'] : List Char))
    (hlen : (dmsText d m s h).length ≤ 63) :
    Gen.dms.dmstor_with_end (α := ℝ) (bytes (dmsText d m s h))
      = ((if neg then -1 else 1) * ((Gen.dms.DEG_TO_RAD : ℝ) * (d.val + m.val / 60 + s.val / 3600)),
          ((dmsText d m s h).length : Int)) := by
  have hb : byte h ∈ (if neg then [83, 115, 87, 119] else [78, 110, 69, 101] : List Int) := by
    cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false] at hh ⊢ <;>
      rcases hh with rfl | rfl | rfl | rfl <;> decide
  have hkh : Kept (byte h) := by
    cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false] at hh <;>
      rcases hh with rfl | rfl | rfl | rfl <;> unfold Kept <;> decide
  have e : (dmsText d m s h).map byte
      = d.text.map byte ++ 100 :: (m.text.map byte ++ 39 :: (s.text.map byte ++ [34, byte h])) := by
    simp [dmsText, byte]
  have eb : bytes (dmsText d m s h)
      = (d.text.map byte ++ 100 :: (m.text.map byte ++ 39 :: (s.text.map byte ++ [34, byte h]))).toArray := by
    rw [bytes, e]
  have el : (dmsText d m s h).length
      = (d.text.map byte ++ 100 :: (m.text.map byte ++ 39 :: (s.text.map byte ++ [34, byte h]))).length := by
    rw [← e, List.length_map]
  have x : ∀ (n : Num10), n.Ok → ∀ (r : List Char), (∀ c, r.head? = some c → c = 'd' ∨ c = '\'' ∨ c = '"') →
      Gen.dms.strtod_before_d (α := ℝ) (bytes (n.text ++ r)) = (n.val, ((n.text.map byte).length : Int)) := by
    intro n hn r hr
    rw [List.length_map]
    refine strtod_before_d_decimal n hn r (fun c hc => ?_)
    rcases hr c hc with rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide⟩
  have hD := x d hd ('d' :: (m.text ++ '\'' :: (s.text ++ ['"', h]))) (by simp)
  have hM := x m hm ('\'' :: (s.text ++ ['"', h])) (by simp)
  have hS := x s hs ['"', h] (by simp)
  simp only [bytes, List.map_append, List.map_cons, List.map_nil, show byte 'd' = 100 from rfl,
    show byte '\'' = 39 from rfl, show byte '"' = 34 from rfl] at hD hM hS
  have := dmstor_dms (d.text.map byte) (m.text.map byte) (s.text.map byte) (byte h) neg d.val m.val s.val hb
    (starts hd) (starts hm) (starts hs)
    (by
      intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | rfl | hc | rfl | hc | rfl | rfl
      · exact kept_num hd c hc
      · unfold Kept; decide
      · exact kept_num hm c hc
      · unfold Kept; decide
      · exact kept_num hs c hc
      · unfold Kept; decide
      · exact hkh)
    (by rw [← el]; exact hlen) hD hM hS
  rw [eb, this, vm_sum, ← el]
/-- A signed number with at most a hemisphere letter after it, on bytes. -/
private theorem dmstor_one (sg num tl : List Int) (d : ℝ) (hsg : sg = [] ∨ sg = [43] ∨ sg = [45])
    (htl : tl = [] ∨ ∃ h, tl = [h] ∧ h ∈ ([78, 110, 83, 115, 87, 119] : List Int))
    (h1 : Starts num) (hk : ∀ c ∈ sg ++ (num ++ tl), Kept c) (hlen : (sg ++ (num ++ tl)).length ≤ 63)
    (hD : Gen.dms.strtod_before_d (α := ℝ) (num ++ tl).toArray = (d, (num.length : Int))) :
    Gen.dms.dmstor_with_end (α := ℝ) (sg ++ (num ++ tl)).toArray
      = ((if (if tl = [] then decide (sg = [45]) else decide (tl ∈ ([[83], [115], [87], [119]] : List (List Int))))
            then -1 else 1) * (d * Rs.idx Gen.dms.VM 0), (((sg ++ (num ++ tl)).length : ℕ) : Int)) := by
  obtain ⟨c0, t0, e0, d0⟩ := h1
  generalize hL : sg ++ (num ++ tl) = L at hk hlen ⊢
  have c0d : c0 = 46 ∨ (48 ≤ c0 ∧ c0 ≤ 57) := by
    simp only [Rs.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at d0
    omega
  have gAt : ∀ (pre suf : List Int), L = pre ++ suf → Rs.getO L.toArray (pre.length : Int) = suf.head? := by
    intro pre suf e
    rw [getO_nat, e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.head?_eq_getElem?]
  obtain ⟨f, hf0, hf⟩ : ∃ f, Rs.getO L.toArray 0 = some f ∧ (sg = [] ∧ f = c0 ∨ sg = [f]) := by
    have z := gAt [] L rfl
    rw [List.length_nil, Nat.cast_zero] at z
    rcases hsg with h | h | h
    · exact ⟨c0, by rw [z, ← hL, h, e0]; rfl, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨43, by rw [z, ← hL, h]; rfl, Or.inr h⟩
    · exact ⟨45, by rw [z, ← hL, h]; rfl, Or.inr h⟩
  have fr : f = 43 ∨ f = 45 ∨ f = 46 ∨ (48 ≤ f ∧ f ≤ 57) := by
    rcases hf with ⟨_, rfl⟩ | h
    · omega
    · rcases hsg with h' | h' | h' <;> rw [h'] at h <;> simp at h <;> omega
  unfold Gen.dms.dmstor_with_end
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hfuel : 3 ≤ (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  have hfuel2 : L.length < (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  generalize (Rs.loopFuel - 0 + 1 - 1) / 1 = N at hfuel hfuel2 ⊢
  have hws : (forIn (List.range' 0 N) (0 : Int) (fun _ i =>
      if ¬(Option.map (fun x__ => Rs.isAsciiWs x__) (Rs.getO L.toArray i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1))) : Id Int) = pure 0 := by
    have hw : Rs.isAsciiWs f = false := by
      unfold Rs.isAsciiWs
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [List.range'_succ, List.forIn_cons, if_pos (by rw [hf0]; simp [hw])]
    rfl
  rw [hws]
  simp only [pure_bind]
  have hcopy := copy_loop L hk hlen (fun _ s =>
      if ¬(Int.ofNat s.1.size < Gen.dms.MAX_WORK (α := ℝ) - 1 ∧
          (Option.map (fun c => Rs.isGraphic c || decide (c = 194) || decide (c = 176))
            (Rs.getO L.toArray s.2)).getD false = true)
      then pure (.done (s.1, s.2)) else pure (.yield (s.1.push (Rs.idx L.toArray s.2), s.2 + 1)))
    (fun _ _ => rfl) L [] rfl (List.range' 0 N) (by simpa using hfuel2)
  rw [show (([] : List Int).toArray) = #[] from rfl] at hcopy
  simp only [List.length_nil, Nat.cast_zero] at hcopy
  rw [hcopy]
  simp only [pure_bind, hf0]
  have hs : Rs.slice L.toArray (sg.length : Int) (Int.ofNat L.toArray.size) = (num ++ tl).toArray := by
    apply Array.toList_inj.mp
    simp [Rs.slice, ← hL, List.extract_eq_take_drop]
    omega
  have g1 : Rs.getO L.toArray (sg.length : Int) = some c0 := by
    rw [gAt _ _ hL.symm, e0]; rfl
  have g2 : Rs.getO L.toArray ((sg.length : Int) + (num.length : Int)) = tl.head? := by
    have := gAt (sg ++ num) tl (by rw [← hL]; simp)
    rwa [List.length_append, Nat.cast_add] at this
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  simp only [List.range'_succ, List.forIn_cons]
  have hlast : (L.length : Int) = (sg.length : Int) + (num.length : Int) + (tl.length : Int) := by
    rw [← hL]; simp only [List.length_append]; push_cast; ring
  have z : (0.0 : ℝ) = 0 := by norm_num
  rcases hsg with h | h | h
  case inl =>
    have : f = c0 := by
      rcases hf with ⟨_, e⟩ | e
      · exact e
      · rw [h] at e; simp at e
    rw [if_neg (show ¬(f = 43 ∨ f = 45) by omega)]
    simp only [h, List.length_nil, Nat.cast_zero, zero_add] at hs g1 g2 hlast
    rw [if_neg (show ¬¬(0 : Int) < 3 by omega), if_neg (not_not.mpr (by rw [g1]; exact d0))]
    rw [hs, hD]
    simp only [zero_add, g2]
    rcases htl with ht | ⟨x, ht, hx⟩
    · subst ht
      simp only [List.head?_nil, pure_bind, g2]
      rw [hlast]
      simp [z, h]
    · subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [List.head?_cons, pure_bind, g2]
        rw [hlast]
        simp [Gen.dms.SYMBOLS, List.findIdx?_toArray, List.findIdx?_cons, z]
  all_goals
    have : f = sg.headI := by
      rcases hf with ⟨e, _⟩ | e
      · rw [h] at e; simp at e
      · rw [e]; rfl
    rw [h] at this
    simp only [List.headI_cons] at this
    subst this
    rw [if_pos (by omega)]
    simp only [h, List.length_cons, List.length_nil, zero_add, Nat.cast_one] at hs g1 g2 hlast
    rw [if_neg (show ¬¬(0 : Int) < 3 by omega), if_neg (not_not.mpr (by rw [g1]; exact d0))]
    rw [hs, hD]
    simp only [g2]
    rcases htl with ht | ⟨x, ht, hx⟩
    · subst ht
      simp only [List.head?_nil, pure_bind, g2]
      rw [hlast]
      simp [z, h]
    · subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [List.head?_cons, pure_bind, g2]
        rw [hlast]
        simp [Gen.dms.SYMBOLS, List.findIdx?_toArray, List.findIdx?_cons, z]
/-- A decimal number of degrees with an optional sign `+`/`-` and an optional hemisphere letter `NnSsWw`: the angle
in units of `DEG_TO_RAD`, every byte read. The letter, when there is one, decides the sign and the `+`/`-` is
ignored (`-74.5N` is positive). At most 63 bytes. -/
theorem dmstor_decimal (sg : List Char) (n : Num10) (tl : List Char) (hn : n.Ok)
    (hsg : sg = [] ∨ sg = ['+'] ∨ sg = ['-'])
    (htl : tl = [] ∨ ∃ h, tl = [h] ∧ h ∈ ['N', 'n', 'S', 's', 'W', 'w'])
    (hlen : (sg ++ (n.text ++ tl)).length ≤ 63) :
    Gen.dms.dmstor_with_end (α := ℝ) (bytes (sg ++ (n.text ++ tl)))
      = ((if (if tl = [] then decide (sg = ['-']) else decide (tl ∈ [['S'], ['s'], ['W'], ['w']])) then -1 else 1)
          * ((Gen.dms.DEG_TO_RAD : ℝ) * n.val), ((sg ++ (n.text ++ tl)).length : Int)) := by
  have hsg' : sg.map byte = [] ∨ sg.map byte = [43] ∨ sg.map byte = [45] := by
    rcases hsg with rfl | rfl | rfl <;> decide
  have htl' : tl.map byte = [] ∨ ∃ h, tl.map byte = [h] ∧ h ∈ ([78, 110, 83, 115, 87, 119] : List Int) := by
    rcases htl with rfl | ⟨h, rfl, hh⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨byte h, rfl, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have e : (sg ++ (n.text ++ tl)).map byte = sg.map byte ++ (n.text.map byte ++ tl.map byte) := by simp
  have hD : Gen.dms.strtod_before_d (α := ℝ) (n.text.map byte ++ tl.map byte).toArray
      = (n.val, ((n.text.map byte).length : Int)) := by
    rw [← List.map_append, List.length_map]
    refine strtod_before_d_decimal n hn tl (fun c hc => ?_)
    rcases htl with rfl | ⟨h, rfl, hh⟩
    · simp at hc
    · simp at hc; subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide⟩
  have := dmstor_one (sg.map byte) (n.text.map byte) (tl.map byte) n.val hsg' htl' (starts hn)
    (by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases hsg with rfl | rfl | rfl <;> simp [byte] at hc <;> subst hc <;> unfold Kept <;> decide
      rcases List.mem_append.mp hc with hc | hc
      · exact kept_num hn c hc
      · rcases htl with rfl | ⟨h, rfl, hh⟩
        · simp at hc
        · simp at hc; subst hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Kept <;> decide)
    (by rw [← e, List.length_map]; exact hlen) hD
  rw [bytes, e, this, ← e, List.length_map]
  have e0 : (Rs.idx Gen.dms.VM 0 : ℝ) = (Gen.dms.DEG_TO_RAD : ℝ) := rfl
  have s1 : decide (sg.map byte = [45]) = decide (sg = ['-']) := by
    rcases hsg with rfl | rfl | rfl <;> decide
  have s2 : (tl.map byte = []) = (tl = []) := by simp
  have s3 : decide (tl.map byte ∈ ([[83], [115], [87], [119]] : List (List Int)))
      = decide (tl ∈ [['S'], ['s'], ['W'], ['w']]) := by
    rcases htl with rfl | ⟨h, rfl, hh⟩
    · decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [e0, s1, s2, s3, mul_comm (n.val)]

end ProjModel.TextF2
