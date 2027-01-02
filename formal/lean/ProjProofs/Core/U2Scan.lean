import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: what its `strtod` reads of a text and what it leaves -/

namespace ProjModel.U2Scan

open ProjModel Gen.bin.cs2cs

variable {α : Type} [Num α]

/-! ## Loops -/

/-- A `while` that ends before the rounds of the model run out gives what its step leaves unchanged. -/
theorem u2_while {σ : Type} (I : σ → Prop) (μ : σ → ℕ) (g : σ → σ) (f : ℕ → σ → Id (ForInStep σ))
    (h : ∀ a s, I s → (f a s = pure (.done (g s))) ∨
      ∃ s', f a s = pure (.yield s') ∧ g s = g s' ∧ μ s' < μ s ∧ I s') (n : ℕ) (s : σ) (hs : I s) (hn : μ s < n) :
    (forIn [0:n] s f : Id σ) = pure (g s) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hl : μ s < (List.range' 0 (Std.Legacy.Range.size [0:n])).length := by
    rw [List.length_range']; simpa [Std.Legacy.Range.size] using hn
  revert hl
  generalize List.range' 0 (Std.Legacy.Range.size [0:n]) = l
  intro hl
  clear hn
  induction l generalizing s with
  | nil => simp at hl
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases h a s hs with e | ⟨s', e, e2, e3, e4⟩
    · rw [e]; rfl
    · rw [e, e2]
      exact ih s' e4 (by simp only [List.length_cons] at hl; omega)

theorem u2_idx (b : Array Int) (i : ℕ) (h : i < b.size) : b.toList.drop i = Rs.idx b i :: b.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [Rs.idx, Array.getD_eq_getD_getElem?, h]

/-- The bytes from place `i` on that pass a test, up to the first that does not. -/
def u2_run (p : Int → Bool) (b : Array Int) (i : Int) : ℕ := ((b.toList.drop i.toNat).takeWhile p).length

theorem u2_run_le (p : Int → Bool) (b : Array Int) (i : Int) (h0 : 0 ≤ i) (h : i ≤ b.size) : i + u2_run p b i ≤ b.size := by
  have := (List.takeWhile_sublist (p := p) (l := b.toList.drop i.toNat)).length_le
  rw [List.length_drop, Array.length_toList (xs := b)] at this
  unfold u2_run
  generalize (List.takeWhile p (List.drop i.toNat b.toList)).length = q at *
  omega

theorem u2_run_loop (p : Int → Bool) (b : Array Int) (hb : b.size < Rs.loopFuel) (i : Int) (h0 : 0 ≤ i)
    (f : ℕ → Int → Id (ForInStep Int))
    (hf : ∀ a i, f a i = if ¬ (i < Int.ofNat b.size ∧ p (Rs.idx b i) = true) then pure (.done i) else pure (.yield (i + 1))) :
    (forIn [0:Rs.loopFuel] i f : Id Int) = pure (i + u2_run p b i) := by
  refine u2_while (fun i => 0 ≤ i) (fun i => b.size - i.toNat) (fun i => i + u2_run p b i) f ?_ _ i h0 (by omega)
  intro a i hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rw [hf]
  by_cases h : (k : Int) < Int.ofNat b.size ∧ p (Rs.idx b k) = true
  · right
    rw [ite_eq_right (by simpa using h)]
    have hk : k < b.size := by have := h.1; simpa using this
    refine ⟨k + 1, rfl, ?_, by omega, by omega⟩
    have e : ((k : Int) + 1).toNat = k + 1 := by omega
    simp only [u2_run, Int.toNat_natCast, e]
    rw [u2_idx b k hk, List.takeWhile_cons, ite_eq_left h.2]
    simp only [List.length_cons]; push_cast; ring
  · left
    rw [ite_eq_left (by simpa using h)]
    have : u2_run p b k = 0 := by
      unfold u2_run
      rw [Int.toNat_natCast]
      by_cases hk : k < b.size
      · rw [u2_idx b k hk, List.takeWhile_cons, ite_eq_right (fun hp => h ⟨by simpa using hk, hp⟩)]; rfl
      · rw [List.drop_eq_nil_of_le (by simpa using hk)]; rfl
    rw [this]; simp

/-! ## The number at the start of a text -/

/-- The bytes an exponent takes after its `e`, the letter with them: none when no digit follows. -/
def u2_expo (l : List Int) : ℕ :=
  let sign := if l.head? = some 43 ∨ l.head? = some 45 then 1 else 0
  let digits := ((l.drop sign).takeWhile Rs.isDigit).length
  if digits = 0 then 0 else 1 + sign + digits

/-- The bytes a number takes after its sign, and whether it has a digit: digits, one point at most, and after a digit
an exponent. -/
def u2_scan (digit dot : Bool) : List Int → ℕ × Bool
  | [] => (0, digit)
  | c :: l =>
    if 48 ≤ c ∧ c ≤ 57 then ((u2_scan true dot l).1 + 1, (u2_scan true dot l).2)
    else if c = 46 ∧ dot = false then ((u2_scan digit true l).1 + 1, (u2_scan digit true l).2)
    else if (c = 101 ∨ c = 69) ∧ digit = true then (u2_expo l, digit)
    else (0, digit)

/-- The bytes the number at the start of a text takes, its sign with them: 0 when there is no digit. -/
def u2_width (b : Array Int) : ℕ :=
  let sign := if b[0]? = some 43 ∨ b[0]? = some 45 then 1 else 0
  let r := u2_scan false false (b.toList.drop sign)
  if r.2 = true then sign + r.1 else 0

/-- The same for a loop whose last state is only known by what it keeps of the first. -/
theorem u2_while_rel {σ : Type} (I : σ → Prop) (μ : σ → ℕ) (R : σ → σ → Prop) (f : ℕ → σ → Id (ForInStep σ))
    (h : ∀ a s, I s → (∃ t, f a s = pure (.done t) ∧ R s t) ∨
      ∃ s', f a s = pure (.yield s') ∧ (∀ t, R s' t → R s t) ∧ μ s' < μ s ∧ I s') (n : ℕ) (s : σ) (hs : I s) (hn : μ s < n) :
    ∃ t, (forIn [0:n] s f : Id σ) = pure t ∧ R s t := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hl : μ s < (List.range' 0 (Std.Legacy.Range.size [0:n])).length := by
    rw [List.length_range']; simpa [Std.Legacy.Range.size] using hn
  revert hl
  generalize List.range' 0 (Std.Legacy.Range.size [0:n]) = l
  intro hl
  clear hn
  induction l generalizing s with
  | nil => simp at hl
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases h a s hs with ⟨t, e, e1⟩ | ⟨s', e, e2, e3, e4⟩
    · rw [e]; exact ⟨t, rfl, e1⟩
    · rw [e]
      obtain ⟨t, e5, e6⟩ := ih s' e4 (by simp only [List.length_cons] at hl; omega)
      exact ⟨t, e5, e2 t e6⟩

theorem u2_bind {σ β : Type} {x : Id σ} {k : σ → Id β} {r : β} (R : σ → Prop) (hx : ∃ t, x = pure t ∧ R t)
    (hk : ∀ t, R t → k t = r) : (x >>= k) = r := by
  obtain ⟨t, e, h⟩ := hx
  rw [e]
  exact hk t h

private def u2_rel (b : Array Int) (s t : Int × Bool × Bool) : Prop :=
  t.1 = s.1 + (u2_scan s.2.1 s.2.2 (b.toList.drop s.1.toNat)).1 ∧ t.2.1 = (u2_scan s.2.1 s.2.2 (b.toList.drop s.1.toNat)).2

private theorem u2_head (b : Array Int) (k : ℕ) (c : Int) :
    (b.toList.drop k).head? = some c ↔ (k : Int) < Int.ofNat b.size ∧ Rs.idx b k = c := by
  by_cases h : k < b.size
  · rw [u2_idx b k h]; simp [h]
  · rw [List.drop_eq_nil_of_le (by simpa using h)]; simp [h]

private theorem u2_expo_eq (b : Array Int) (k : ℕ) :
    ((u2_expo (b.toList.drop (k + 1)) : ℕ) : Int) =
      if (k : Int) + 1 < Int.ofNat b.size ∧ (Rs.idx b (k + 1) = 43 ∨ Rs.idx b (k + 1) = 45) then
        (if (k : Int) + 1 + 1 + u2_run Rs.isDigit b (k + 1 + 1) = k + 1 + 1 then 0 else 1 + 1 + u2_run Rs.isDigit b (k + 1 + 1))
      else (if (k : Int) + 1 + u2_run Rs.isDigit b (k + 1) = k + 1 then 0 else 1 + u2_run Rs.isDigit b (k + 1)) := by
  have h1 := u2_head b (k + 1) 43
  have h2 := u2_head b (k + 1) 45
  push_cast at h1 h2
  have e1 : ((k : Int) + 1).toNat = k + 1 := by omega
  have e2 : ((k : Int) + 1 + 1).toNat = k + 1 + 1 := by omega
  unfold u2_expo u2_run
  rw [e1, e2]
  by_cases h : (k : Int) + 1 < Int.ofNat b.size ∧ (Rs.idx b (k + 1) = 43 ∨ Rs.idx b (k + 1) = 45)
  · have h3 : (b.toList.drop (k + 1)).head? = some 43 ∨ (b.toList.drop (k + 1)).head? = some 45 := by
      rw [h1, h2]; tauto
    simp only [h, h3, ite_true, List.drop_drop]
    have key : ∀ q : ℕ, ((if q = 0 then 0 else 1 + 1 + q : ℕ) : Int) =
        ((if (k : Int) + 1 + 1 + (q : Int) = k + 1 + 1 then 0 else 1 + 1 + q : ℕ) : Int) := by
      intro q; split_ifs <;> push_cast <;> omega
    exact key _
  · have h3 : ¬ ((b.toList.drop (k + 1)).head? = some 43 ∨ (b.toList.drop (k + 1)).head? = some 45) := by
      rw [h1, h2]; tauto
    simp only [h, h3, ite_false, List.drop_zero]
    have key : ∀ q : ℕ, ((if q = 0 then 0 else 1 + 0 + q : ℕ) : Int) =
        ((if (k : Int) + 1 + (q : Int) = k + 1 then 0 else 1 + q : ℕ) : Int) := by
      intro q; split_ifs <;> push_cast <;> omega
    exact key _

private theorem u2_start {σ β : Type} (c : Prop) [Decidable c] (n : ℕ) (x y : σ) {f : ℕ → σ → Id (ForInStep σ)} {k : σ → Id β}
    (r : σ → β) (h : ∀ s, s = x ∨ s = y → ((forIn [0:n] s f : Id σ) >>= k) = r s) :
    (if c then ((forIn [0:n] x f : Id σ) >>= k) else ((forIn [0:n] y f : Id σ) >>= k)) = if c then r x else r y := by
  split_ifs
  exacts [h x (.inl rfl), h y (.inr rfl)]

theorem u2_strtod_strict (text : String) (h : (Rs.bytes text).size < Rs.loopFuel) :
    strtod_strict (α := α) text =
      if u2_width (Rs.bytes text) = 0 then (0.0, 0)
      else ((Rs.parseF (Rs.sliceStr text 0 (u2_width (Rs.bytes text))) : Except Unit α).toOption.getD Num.infinity,
        (u2_width (Rs.bytes text) : Int)) := by
  have pos : ∀ l d p, d = false → (u2_scan d p l).2 = true → (u2_scan d p l).1 ≠ 0 := by
    intro l
    induction l with
    | nil => intro d p hd h; simp [u2_scan, hd] at h
    | cons c l ih =>
      intro d p hd h
      unfold u2_scan at h ⊢
      split_ifs at h ⊢ <;> simp_all
  unfold strtod_strict u2_width
  have e0 : ∀ x : Array Int, Rs.getO x 0 = x[0]? := fun _ => rfl
  have fin : ∀ (s : ℕ) (r : ℕ × Bool), (r.2 = true → r.1 ≠ 0) →
      (if ¬ r.2 = true then ((0.0, 0) : α × Int)
        else ((Rs.parseF (Rs.sliceStr text 0 ((s : Int) + r.1)) : Except Unit α).toOption.getD Num.infinity, (s : Int) + r.1)) =
      if (if r.2 = true then s + r.1 else 0) = 0 then (0.0, 0)
      else ((Rs.parseF (Rs.sliceStr text 0 ((if r.2 = true then s + r.1 else 0 : ℕ) : Int)) : Except Unit α).toOption.getD Num.infinity,
        ((if r.2 = true then s + r.1 else 0 : ℕ) : Int)) := by
    rintro s ⟨n, d⟩ hr
    cases d
    · simp only [Bool.false_eq_true, not_false_eq_true, ite_true, ite_false]
    · have : n ≠ 0 := hr rfl
      simp only [not_true_eq_false, ite_true, ite_false]
      rw [ite_eq_right (by omega)]
      push_cast; rfl
  simp only [Id.run, e0]
  generalize Rs.bytes text = b at h ⊢
  refine (u2_start _ _ _ _ (fun (s : Int × Bool × Bool) => if ¬ (u2_scan false false (b.toList.drop s.1.toNat)).2 = true then (0.0, 0) else
    ((Rs.parseF (Rs.sliceStr text 0 (s.1 + (u2_scan false false (b.toList.drop s.1.toNat)).1)) : Except Unit α).toOption.getD
      Num.infinity, s.1 + (u2_scan false false (b.toList.drop s.1.toNat)).1)) ?_).trans ?_
  · intro s0 hs0
    have hi0 : 0 ≤ s0.1 ∧ s0.2 = (false, false) := by rcases hs0 with rfl | rfl <;> simp
    obtain ⟨i0, d0, p0⟩ := s0
    obtain ⟨hi0, e0⟩ := hi0
    cases e0
    refine u2_bind (u2_rel b _) (u2_while_rel (fun s => 0 ≤ s.1) (fun s => b.size - s.1.toNat) (u2_rel b) _ ?_ _ _ hi0 (by simp only; omega)) ?_
    · rintro a ⟨i, digit, dot⟩ hi
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have ek : ((k : Int) + 1).toNat = k + 1 := by omega
      simp only
      by_cases hk : (k : Int) < Int.ofNat b.size
      swap
      · left
        rw [ite_eq_left hk]
        refine ⟨_, rfl, ?_⟩
        have : b.toList.drop k = [] := List.drop_eq_nil_of_le (by simpa using hk)
        simp [u2_rel, this, u2_scan]
      have hk' : k < b.size := by simpa using hk
      have hd := u2_idx b k hk'
      rw [ite_eq_right (not_not.mpr hk)]
      by_cases h1 : 48 ≤ Rs.idx b k ∧ Rs.idx b k ≤ 57
      · right
        rw [ite_eq_left h1]
        refine ⟨_, rfl, fun t ht => ?_, by simp only [ek]; omega, by simp only; omega⟩
        unfold u2_rel at ht ⊢
        simp only [ek, Int.toNat_natCast, hd, u2_scan, h1, and_self, ite_true] at ht ⊢
        exact ⟨by rw [ht.1]; push_cast; ring, ht.2⟩
      rw [ite_eq_right h1]
      by_cases h2 : Rs.idx b k = 46
      · cases dot
        · right
          refine ⟨((k : Int) + 1, digit, true), by simp only [h2]; rfl, fun t ht => ?_, by simp only [ek]; omega, by simp only; omega⟩
          have e46 : ∀ l, u2_scan digit false (46 :: l) = ((u2_scan digit true l).1 + 1, (u2_scan digit true l).2) := fun _ => rfl
          unfold u2_rel at ht ⊢
          simp only [ek, Int.toNat_natCast, hd, h2, e46] at ht ⊢
          exact ⟨by rw [ht.1]; push_cast; ring, ht.2⟩
        · left
          refine ⟨((k : Int), digit, true), by simp only [h2]; rfl, ?_⟩
          unfold u2_rel
          simp [hd, u2_scan, h2]
      by_cases h3 : Rs.idx b k = 101 ∨ Rs.idx b k = 69
      · left
        cases digit
        · refine ⟨((k : Int), false, dot), by rcases h3 with h3 | h3 <;> simp only [h3] <;> rfl, ?_⟩
          unfold u2_rel
          simp [hd, u2_scan, h1, h2]
        · refine ⟨((k : Int) + u2_expo (b.toList.drop (k + 1)), true, dot), ?_, ?_⟩
          · have e := u2_expo_eq b k
            rcases h3 with h3 | h3 <;> simp only [h3, ite_true] <;>
              rw [u2_run_loop Rs.isDigit b h _ (by omega) _ (fun _ _ => rfl),
                u2_run_loop Rs.isDigit b h _ (by omega) _ (fun _ _ => rfl), e] <;>
              simp only [pure_bind] <;> split_ifs <;>
              (refine congrArg pure (congrArg ForInStep.done (Prod.ext ?_ rfl)); push_cast; ring)
          · unfold u2_rel
            simp [hd, u2_scan, h1, h2, h3]
      · left
        refine ⟨((k : Int), digit, dot), ?_, ?_⟩
        · rw [not_or] at h3
          split
          · rename_i h4; exact absurd h4 h2
          · split
            · rename_i h4; exact absurd h4 h3.1
            · rename_i h4; exact absurd h4 h3.2
            · rfl
        · unfold u2_rel
          simp [hd, u2_scan, h1, h2, h3]
    · rintro ⟨i, digit, dot⟩ ⟨h3, h4⟩
      simp only at h3 h4
      subst h3 h4
      cases (u2_scan false false (List.drop i0.toNat b.toList)).2 <;> rfl
  · by_cases hs : b[0]? = some 43 ∨ b[0]? = some 45
    · simp only [hs, ite_true]
      exact fin 1 _ (pos _ _ _ rfl)
    · simp only [hs, ite_false]
      exact fin 0 _ (pos _ _ _ rfl)

private theorem u2_scan_digits (ds : List Int) (h : ∀ d ∈ ds, 48 ≤ d ∧ d ≤ 57) (dot : Bool) (r : List Int) :
    ∀ digit, u2_scan digit dot (ds ++ r) =
      (ds.length + (u2_scan (digit || !ds.isEmpty) dot r).1, (u2_scan (digit || !ds.isEmpty) dot r).2) := by
  induction ds with
  | nil => intro digit; simp
  | cons d ds ih =>
    intro digit
    have e : ∀ l, u2_scan digit dot (d :: l) = ((u2_scan true dot l).1 + 1, (u2_scan true dot l).2) := fun l => by
      rw [u2_scan, ite_eq_left (h d (by simp))]
    rw [List.cons_append, e, ih fun e he => h e (by simp [he])]
    simp only [List.isEmpty_cons, List.length_cons, Bool.true_or, Bool.not_false, Bool.or_true, Prod.mk.injEq, and_true]
    omega

/-- A sign or none, digits, a point and digits or none: the number takes them all, and stops before what cannot go on. -/
theorem u2_width_decimal (sign ds fs rest : List Int) (point : Bool) (hs : sign ∈ [[], [43], [45]])
    (hd : ∀ d ∈ ds, 48 ≤ d ∧ d ≤ 57) (hf : ∀ d ∈ fs, 48 ≤ d ∧ d ≤ 57) (hne : ds ≠ []) (hp : point = false → fs = [])
    (hr : ∀ c, rest.head? = some c → ¬ (48 ≤ c ∧ c ≤ 57) ∧ c ≠ 46 ∧ c ≠ 101 ∧ c ≠ 69) :
    u2_width (sign ++ ds ++ (if point then 46 :: fs else []) ++ rest).toArray =
      (sign ++ ds ++ (if point then 46 :: fs else [])).length := by
  have stop : ∀ digit dot, u2_scan digit dot rest = (0, digit) := by
    intro digit dot
    cases rest with
    | nil => rfl
    | cons c r =>
      obtain ⟨h1, h2, h3, h4⟩ := hr c rfl
      unfold u2_scan
      rw [ite_eq_right h1, ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h.1.elim h3 h4)]
  have body : u2_scan false false (ds ++ (if point then 46 :: fs else []) ++ rest) =
      ((ds ++ (if point then 46 :: fs else [])).length, true) := by
    have he : ds.isEmpty = false := by cases ds <;> simp_all
    rw [List.append_assoc, u2_scan_digits ds hd]
    cases point with
    | false => simp [he, stop]
    | true =>
      have e : ∀ l, u2_scan true false (46 :: l) = ((u2_scan true true l).1 + 1, (u2_scan true true l).2) := fun _ => rfl
      simp only [he, ite_true, Bool.false_or, Bool.not_false, List.cons_append, e, u2_scan_digits fs hf, Bool.true_or, stop,
        List.length_append, List.length_cons, Nat.add_zero]
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd1 := hd d (by simp)
  unfold u2_width
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · have n : ¬ (some d = some (43 : Int) ∨ some d = some 45) := by simp; omega
    simp only [List.nil_append, List.cons_append, List.getElem?_toArray, List.getElem?_cons_zero, ite_eq_right n, List.drop_zero] at body ⊢
    rw [body]; simp
  · simp only [List.cons_append, List.nil_append, List.getElem?_toArray, List.getElem?_cons_zero, true_or, ite_true, List.drop_succ_cons,
      List.drop_zero] at body ⊢
    rw [body]; simp; omega
  · simp only [List.cons_append, List.nil_append, List.getElem?_toArray, List.getElem?_cons_zero, or_true, ite_true, List.drop_succ_cons,
      List.drop_zero] at body ⊢
    rw [body]; simp; omega

theorem u2_strtod_full (text : String) (start : Int) (h0 : 0 ≤ start) (h : (Rs.bytes text).size < Rs.loopFuel) :
    let i := start + u2_run Rs.isAsciiWs (Rs.bytes text) start
    let rest := Rs.sliceStr text i (Rs.slen text)
    let read := strtod_strict (α := α) rest
    strtod_full (α := α) text start =
      if (Rs.bytes text).size ≤ i then (0.0, start, false)
      else if read.2 = 0 then match parse_inf_nan (α := α) rest with
        | some (value, width) => (value, i + width, true)
        | none => (0.0, start, false)
      else (read.1, i + read.2, true) := by
  intro i rest read
  unfold strtod_full
  simp only [Id.run]
  rw [u2_run_loop Rs.isAsciiWs (Rs.bytes text) h start h0 _ (fun _ _ => rfl)]
  simp only [pure_bind, i, rest, read]
  generalize start + (u2_run Rs.isAsciiWs (Rs.bytes text) start : Int) = i0
  have hc : i0 ≥ Int.ofNat (Rs.bytes text).size ↔ ((Rs.bytes text).size : Int) ≤ i0 := Iff.rfl
  simp only [hc]
  generalize Rs.sliceStr text i0 (Rs.slen text) = rest0
  generalize strtod_strict (α := α) rest0 = r0
  generalize parse_inf_nan (α := α) rest0 = p0
  obtain ⟨v, w⟩ := r0
  by_cases h1 : ((Rs.bytes text).size : Int) ≤ i0
  · simp only [h1, ite_true]; rfl
  · by_cases h2 : w = 0
    · simp only [h1, h2, ite_true, ite_false]
      cases p0 <;> rfl
    · simp only [h1, h2, ite_false]; rfl

/-- The sign of a text, the characters after it, and the bytes it takes. -/
def u2_sign (α : Type) [Num α] : List Char → α × List Char × Int
  | '-' :: t => (-1.0, t, 1)
  | '+' :: t => (1.0, t, 1)
  | t => (1.0, t, 0)

private theorem u2_strip (t : List Char) (p : String) :
    Rs.stripPrefix (String.ofList t) (Rs.pStr p) = if p.toList <+: t then some (String.ofList (t.drop p.length)) else none := by
  unfold Rs.stripPrefix Rs.pStr
  rw [String.toList_ofList]
  by_cases h : p.toList <+: t
  · rw [ite_eq_left h, ite_eq_left (List.isPrefixOf_iff_prefix.mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun e => h (List.isPrefixOf_iff_prefix.mp e))]; rfl

private theorem u2_starts (t : List Char) (p : String) : Rs.startsWith (String.ofList t) (Rs.pStr p) = true ↔ p.toList <+: t := by
  unfold Rs.startsWith Rs.pStr
  rw [← List.isPrefixOf_iff_prefix, String.toList_ofList]
  split <;> simp_all

theorem u2_parse_inf_nan (text : String) :
    parse_inf_nan (α := α) text =
      let r := u2_sign α (Rs.lower text).toList
      if "infinity".toList <+: r.2.1 then some (r.1 * Num.infinity, r.2.2 + 8)
      else if "inf".toList <+: r.2.1 then some (r.1 * Num.infinity, r.2.2 + 3)
      else if "nan".toList <+: r.2.1 then some (Num.nan, r.2.2 + 3)
      else none := by
  have e8 : Rs.slen "infinity" = 8 := by decide
  have finish : ∀ (σ : α) (t : List Char) (n : Int), (Id.run do
      match Rs.stripPrefix (String.ofList t) (Rs.pStr "infinity") with
      | some _ => return some (σ * (Num.infinity : α), n + (Rs.slen "infinity"))
      | _ => pure ()
      if (Rs.startsWith (String.ofList t) (Rs.pStr "inf")) = true then
        return some (σ * (Num.infinity : α), n + (3 : Int))
      if (Rs.startsWith (String.ofList t) (Rs.pStr "nan")) = true then
        return some ((Num.nan : α), n + (3 : Int))
      return none) = if "infinity".toList <+: t then some (σ * Num.infinity, n + 8)
      else if "inf".toList <+: t then some (σ * Num.infinity, n + 3)
      else if "nan".toList <+: t then some (Num.nan, n + 3)
      else none := by
    intro σ t n
    rw [u2_strip, e8]
    simp only [u2_starts, Id.run]
    split_ifs <;> rfl
  have step : ∀ (l : List Char) (c : Char), Rs.stripPrefix (String.ofList l) (Rs.pChar c) =
      match l with | [] => none | d :: t => if d = c then some (String.ofList t) else none := by
    intro l c
    unfold Rs.stripPrefix Rs.pChar Rs.pFn
    rw [String.toList_ofList]
    cases l with
    | nil => rfl
    | cons d t => by_cases hd : d = c <;> simp [hd]
  unfold parse_inf_nan
  rw [← String.ofList_toList (s := Rs.lower text)]
  generalize (Rs.lower text).toList = l
  simp only [String.toList_ofList]
  rw [step, step]
  match l with
  | [] => exact finish 1.0 [] 0
  | d :: t =>
    by_cases h1 : d = '-'
    · subst h1; exact finish (-1.0) t 1
    · by_cases h2 : d = '+'
      · subst h2; exact finish 1.0 t 1
      · simp only [h1, h2, ite_false]
        have : u2_sign α (d :: t) = (1.0, d :: t, 0) := by
          unfold u2_sign; split <;> simp_all
        rw [this]
        exact finish 1.0 (d :: t) 0

end ProjModel.U2Scan
