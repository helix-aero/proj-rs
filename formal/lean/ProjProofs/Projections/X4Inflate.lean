import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.inflate

/-! # `inflate`: the decoder reads exactly the streams of RFC 1951 -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ProjModel.X4Inflate

open Gen.projections.models.inflate LotC

variable {α : Type} [Num α]

/-! ## The bits left to read -/

/-- The bytes not read yet, as one number: the first byte has the lowest weight (RFC 1951, section 3.1.1). -/
def x4_ahead (l : List ℤ) : ℤ := l.foldr (fun b r => b + 256 * r) 0

/-- What is left to read: the bits of the accumulator, then the bytes. -/
def x4_left (s : Bits) : ℤ := s.acc + 2 ^ s.bits.toNat * x4_ahead (s.data.toList.drop s.pos.toNat)

/-- The number of bits left. -/
def x4_count (s : Bits) : ℤ := s.bits + 8 * ((s.data.size : ℤ) - s.pos)

/-- What `new` makes and `pull` keeps. -/
structure X4Ok (s : Bits) : Prop where
  pos0 : 0 ≤ s.pos
  pos1 : s.pos ≤ s.data.size
  bits0 : 0 ≤ s.bits
  acc0 : 0 ≤ s.acc
  acc1 : s.acc < 2 ^ s.bits.toNat
  bytes : ∀ b ∈ s.data, 0 ≤ b ∧ b < 256

theorem x4_new_ok (data : Array ℤ) (h : ∀ b ∈ data, 0 ≤ b ∧ b < 256) : X4Ok (Bits.new (α := α) data) :=
  ⟨le_refl _, by simp [Bits.new], le_refl _, le_refl _, by simp [Bits.new], h⟩

theorem x4_or_shl (a b : ℤ) (k : ℕ) (ha : 0 ≤ a) (ha' : a < 2 ^ k) (hb : 0 ≤ b) : Rs.bitOr a (Rs.shl b k) = a + 2 ^ k * b := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have hn : n < 2 ^ k := by exact_mod_cast ha'
  unfold Rs.bitOr Rs.shl
  have e : ((m : ℤ) * 2 ^ ((k : ℤ)).toNat).toNat = 2 ^ k * m := by
    rw [show ((m : ℤ) * 2 ^ ((k : ℤ)).toNat) = ((2 ^ k * m : ℕ) : ℤ) by push_cast; rw [Int.toNat_natCast]; ring]; rfl
  have := Nat.two_pow_add_eq_or_of_lt hn m
  rw [e, Int.toNat_natCast, Nat.or_comm, ← this, Int.ofNat_eq_natCast]
  push_cast; ring

theorem x4_bitAnd_pow (x : ℤ) (k : ℕ) (h : 0 ≤ x) : Rs.bitAnd x (2 ^ k - 1) = x % 2 ^ k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  unfold Rs.bitAnd
  have : ((2 : ℤ) ^ k - 1).toNat = 2 ^ k - 1 := by
    rw [show (2 : ℤ) ^ k - 1 = ((2 ^ k - 1 : ℕ) : ℤ) by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl]; rfl
  rw [this, Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- `pull(n)` takes the `n` lowest bits of what is left, and leaves the others: nothing is lost or read twice. It refuses only when fewer
than `n` bits are left. -/
theorem x4_pull_spec (s : Bits) (n : ℤ) (h : X4Ok s) (n0 : 0 ≤ n) (n1 : n ≤ 32) :
    if n ≤ x4_count s then
      (Bits.pull (α := α) s n).1 = some (x4_left s % 2 ^ n.toNat) ∧ x4_left (Bits.pull (α := α) s n).2 = x4_left s / 2 ^ n.toNat ∧
        x4_count (Bits.pull (α := α) s n).2 = x4_count s - n ∧ X4Ok (Bits.pull (α := α) s n).2
    else (Bits.pull (α := α) s n).1 = none := by
  unfold Bits.pull
  simp only [id_bind]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : (r.1 = none ∧ n ≤ r.2.bits ∧ X4Ok r.2 ∧ x4_left r.2 = x4_left s ∧ x4_count r.2 = x4_count s) ∨ ((∃ t, r.1 = some (none, t)) ∧ x4_count s < n) := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _ (fun r : Option (Option ℤ × Bits) × Bits => r.1 = none ∧ X4Ok r.2 ∧ x4_left r.2 = x4_left s ∧ x4_count r.2 = x4_count s)
      (fun r => (r.1 = none ∧ n ≤ r.2.bits ∧ X4Ok r.2 ∧ x4_left r.2 = x4_left s ∧ x4_count r.2 = x4_count s) ∨ ((∃ t, r.1 = some (none, t)) ∧ x4_count s < n))
      (fun r => (32 - r.2.bits).toNat) ⟨rfl, h, rfl, rfl⟩ (by have := h.bits0; simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨o, q⟩ ⟨h1, ok, h2, h3⟩
    simp only at h1 ok h2 h3
    subst h1
    by_cases c : q.bits < n
    swap
    · left
      exact ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, Or.inl ⟨rfl, not_lt.mp c, ok, h2, h3⟩⟩
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok
    by_cases d : q.pos < q.data.size
    · right
      have hd : q.pos.toNat < q.data.size := by omega
      have g : Rs.getO q.data q.pos = some (q.data[q.pos.toNat]) := by unfold Rs.getO; exact Array.getElem?_eq_getElem hd
      obtain ⟨b0, b1⟩ := o6 _ (Array.getElem_mem hd)
      obtain ⟨b, hb⟩ : ∃ b, b = q.data[q.pos.toNat] := ⟨_, rfl⟩
      rw [← hb] at g b0 b1
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le o3
      rw [hk, Int.toNat_natCast] at o5
      have e8 : (q.bits + 8).toNat = k + 8 := by omega
      have new := x4_or_shl q.acc b k o4 o5 b0
      have p8 : (2 : ℤ) ^ (k + 8) = 2 ^ k * 256 := by rw [pow_add]; norm_num
      have pk : (0 : ℤ) < 2 ^ k := by positivity
      refine ⟨_, by simp only [c, not_true, if_false, g]; rfl, ⟨rfl, ⟨by simp only; omega, by simp only; omega, by simp only; omega, ?_, ?_, o6⟩, ?_, ?_⟩, by simp only; omega⟩
      · simp only [hk, new]; positivity
      · simp only [e8]; rw [hk, new, p8]; nlinarith
      · rw [← h2]
        simp only [x4_left, e8]
        have e1 : (q.pos + 1).toNat = q.pos.toNat + 1 := by omega
        have dr : q.data.toList.drop q.pos.toNat = b :: q.data.toList.drop (q.pos.toNat + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hd), hb]; rfl
        rw [e1, dr, hk, new, p8, Int.toNat_natCast]
        simp only [x4_ahead, List.foldr_cons]
        ring
      · rw [← h3]; simp only [x4_count]; ring
    · left
      have g : Rs.getO q.data q.pos = none := by unfold Rs.getO; exact Array.getElem?_eq_none (by omega)
      refine ⟨_, by simp only [c, not_true, if_false, g]; rfl, Or.inr ⟨⟨_, rfl⟩, ?_⟩⟩
      rw [← h3]; simp only [x4_count]; omega
  rcases key with ⟨h1, h2, ok, h3, h4⟩ | ⟨⟨t, h1⟩, h2⟩
  · simp only [h1, id_run, id_pure]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok
    have hc : n ≤ x4_count s := by rw [← h4]; simp only [x4_count]; omega
    rw [if_pos hc, ← h3, ← h4]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le n0
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le o3
    have mk : m ≤ k := by omega
    have pm : (0 : ℤ) < 2 ^ m := by positivity
    have split : (2 : ℤ) ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add]; congr 1; omega
    have mask : (if n = 32 then (2 : ℤ) ^ 32 - 1 else Rs.shl 1 n - 1) = 2 ^ m - 1 := by
      split_ifs with c
      · have : m = 32 := by omega
        rw [this]
      · unfold Rs.shl; rw [hm, Int.toNat_natCast, one_mul]
    rw [mask, x4_bitAnd_pow _ _ o4, hm, Int.toNat_natCast]
    simp only [x4_left, hk, Int.toNat_natCast, Rs.shr]
    have sub : ((k : ℤ) - (m : ℤ)).toNat = k - m := by omega
    refine ⟨?_, ?_, by simp only [x4_count, hk]; ring, ⟨o1, o2, by simp only; omega, Int.ediv_nonneg o4 pm.le, ?_, o6⟩⟩
    · rw [split, mul_assoc, Int.add_mul_emod_self_left]
    · rw [sub, split, mul_assoc, Int.add_mul_ediv_left _ _ pm.ne']
    · simp only [sub]
      rw [Int.ediv_lt_iff_lt_mul pm, mul_comm, ← split]
      rwa [hk, Int.toNat_natCast] at o5
  · rw [if_neg (by omega), h1]; rfl


/-! ## The tables -/

theorem x4_pre {β σ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (P : ℕ → σ → Prop)
    (step : ∀ n a s t, l[n]? = some a → P n s → f a s = some t → ∃ s', t = .yield s' ∧ P (n + 1) s') :
    ∀ s r, P 0 s → forIn l s f = some r → P l.length r := by
  have gen : ∀ (suf : List β) (n : ℕ), (∀ i, suf[i]? = l[n + i]?) → ∀ s r, P n s → forIn suf s f = some r → P (n + suf.length) r := by
    intro suf
    induction suf with
    | nil => intro n _ s r hs h; cases h; exact hs
    | cons a suf ih =>
      intro n hn s r hs h
      rw [List.forIn_cons] at h
      obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s', rfl, h3⟩ := step n a s t (by have := hn 0; simpa using this.symm) hs h1
      have := ih (n + 1) (fun i => by have := hn (i + 1); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) s' r h3 h2
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
  intro s r hs h
  simpa using gen l 0 (by simp) s r hs h

theorem x4_bo {β γ : Type} {x : Option β} {k : β → Option γ} {r : γ} (hx : (x >>= k) = some r) : ∃ a, x = some a ∧ k a = some r :=
  Option.bind_eq_some_iff.1 hx

theorem x4_go {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hx : x = none) :
    ¬ c ∧ y = some r := by
  split at h
  · rw [hx] at h; cases h
  · exact ⟨‹_›, h⟩

/-- How many codes are shorter than `l`, those of length 0 (no code) left out. -/
def x4_below (L : List ℤ) (l : ℤ) : ℕ := L.countP fun x => decide (0 < x ∧ x < l)

theorem x4_below_one (L : List ℤ) : x4_below L 1 = 0 := by
  unfold x4_below; rw [List.countP_eq_zero]; intro a _; simp; omega

theorem x4_below_succ (L : List ℤ) (l : ℤ) (h : 0 < l) : x4_below L (l + 1) = x4_below L l + L.count l := by
  unfold x4_below
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    by_cases h1 : a = l
    · subst h1; simp [h]; omega
    · have : (0 < a ∧ a < l + 1) ↔ (0 < a ∧ a < l) := by omega
      simp only [this, beq_iff_eq, h1, ite_false]; omega

theorem x4_below_mono (L : List ℤ) {l k : ℤ} (h : l ≤ k) : x4_below L l ≤ x4_below L k := by
  unfold x4_below
  refine List.countP_mono_left fun x _ hx => ?_
  simp only [decide_eq_true_eq] at hx ⊢; omega

theorem x4_count_take_lt (L : List ℤ) (n : ℕ) (h : n < L.length) : (L.take n).count L[n] < L.count L[n] := by
  have h1 : (L.take (n + 1)).count L[n] = (L.take n).count L[n] + 1 := by
    rw [List.take_succ_eq_append_getElem h, List.count_append]; simp
  have h2 := (List.take_sublist (n + 1) L).count_le L[n]
  omega

/-- Where the code `s` is put. -/
def x4_place (L : List ℤ) (s : ℕ) (l : ℤ) : ℕ := x4_below L l + (L.take s).count l

theorem x4_place_ne (L : List ℤ) (s n : ℕ) (hs : s < n) (hn : n < L.length) (h1 : 0 < L[s]) (h2 : 0 < L[n]) :
    x4_place L s L[s] ≠ x4_place L n L[n] := by
  unfold x4_place
  have a1 := x4_count_take_lt L s (by omega)
  have a2 := x4_count_take_lt L n hn
  rcases lt_trichotomy L[s] L[n] with h | h | h
  · have := x4_below_mono L (show L[s] + 1 ≤ L[n] by omega)
    rw [x4_below_succ L _ h1] at this; omega
  · rw [h] at a1 ⊢
    have h3 : (L.take (s + 1)).count L[n] = (L.take s).count L[n] + 1 := by
      rw [List.take_succ_eq_append_getElem (by omega), List.count_append, h]; simp
    have h4 := (List.take_sublist_take_left (l := L) (show s + 1 ≤ n by omega)).count_le L[n]
    omega
  · have := x4_below_mono L (show L[n] + 1 ≤ L[s] by omega)
    rw [x4_below_succ L _ h2] at this; omega

/-! ## The bits as a list -/

/-- The `n` lowest bits of a number, the lightest first. -/
def x4_low : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => (v % 2 == 1) :: x4_low n (v / 2)

/-- The number whose bits are given, the lightest first: the order of the numbers in a stream (RFC 1951, section 3.1.1). -/
def x4_num : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * x4_num l

/-- The number whose bits are given, the heaviest first: the order of the codes of Huffman (RFC 1951, section 3.1.1). -/
def x4_heavy (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + b.toNat) 0

theorem x4_heavy_snoc (l : List Bool) (b : Bool) : x4_heavy (l ++ [b]) = 2 * x4_heavy l + b.toNat := by simp [x4_heavy]

theorem x4_low_length (n v : ℕ) : (x4_low n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [x4_low, ih]

theorem x4_low_split (n k v : ℕ) : x4_low (n + k) v = x4_low n v ++ x4_low k (v / 2 ^ n) := by
  induction n generalizing v with
  | zero => simp [x4_low]
  | succ n ih => rw [show n + 1 + k = (n + k) + 1 by ring, x4_low, ih, x4_low, Nat.div_div_eq_div_mul, pow_succ']; rfl

theorem x4_num_low (n v : ℕ) : x4_num (x4_low n v) = v % 2 ^ n := by
  induction n generalizing v with
  | zero => simp [x4_low, x4_num, Nat.mod_one]
  | succ n ih =>
    rw [x4_low, x4_num, ih, pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem x4_num_lt (l : List Bool) : x4_num l < 2 ^ l.length := by
  induction l with
  | nil => simp [x4_num]
  | cons b l ih => rw [x4_num, List.length_cons, pow_succ']; cases b <;> simp <;> omega

/-- The bits that are left to read. -/
def x4_rest (s : Bits) : List Bool := x4_low (x4_count s).toNat (x4_left s).toNat

/-- The bits of some bytes, the lightest bit of each first. -/
def x4_stream (l : List ℤ) : List Bool := l.flatMap fun b => x4_low 8 b.toNat

theorem x4_id_loop {ι σ : Type} (P Q : σ → Prop) (l : List ι) (init : σ) (f : ι → σ → Id (ForInStep σ)) (h0 : P init) (hq : ∀ s, P s → Q s)
    (step : ∀ i s, P s → (∃ s', f i s = .done s' ∧ Q s') ∨ ∃ s', f i s = .yield s' ∧ P s') : Q (Id.run (forIn l init f)) := by
  induction l generalizing init with
  | nil => exact hq _ h0
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases step a init h0 with ⟨s', h, h1⟩ | ⟨s', h, h1⟩
    · rw [h]; exact h1
    · rw [h]; exact ih s' h1

/-- What stays and what is aligned when bits are taken. -/
theorem x4_pull_keep (s : Bits) (n : ℤ) (b0 : s.bits < 8) (n0 : 0 ≤ n) :
    (Bits.pull (α := α) s n).2.data = s.data ∧ ((Bits.pull (α := α) s n).1 ≠ none → (Bits.pull (α := α) s n).2.bits < 8) := by
  unfold Bits.pull
  simp only [id_bind]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : (r.1 = none ∧ r.2.data = s.data ∧ r.2.bits < n + 8) ∨ ∃ t, r.1 = some (none, t) ∧ t.data = s.data := by
    rw [← hs, Std.Legacy.Range.forIn_eq_forIn_range']
    refine x4_id_loop (fun r : Option (Option ℤ × Bits) × Bits => r.1 = none ∧ r.2.data = s.data ∧ r.2.bits < n + 8)
      (fun r => (r.1 = none ∧ r.2.data = s.data ∧ r.2.bits < n + 8) ∨ ∃ t, r.1 = some (none, t) ∧ t.data = s.data)
      _ _ _ ⟨rfl, rfl, by simp only; omega⟩ (fun _ h => Or.inl h) ?_
    rintro - ⟨o, q⟩ ⟨h0, h1, h2⟩
    simp only at h0 h1 h2
    subst h0
    by_cases c : q.bits < n
    swap
    · exact Or.inl ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, Or.inl ⟨rfl, h1, h2⟩⟩
    · cases g : Rs.getO q.data q.pos with
      | none => exact Or.inl ⟨_, by simp only [c, not_true, if_false, g]; rfl, Or.inr ⟨_, rfl, h1⟩⟩
      | some b => exact Or.inr ⟨_, by simp only [c, not_true, if_false, g]; rfl, rfl, h1, by simp only; omega⟩
  rcases key with ⟨h1, h2, h3⟩ | ⟨t, h1, h2⟩
  · simp only [h1]; exact ⟨h2, fun _ => by simp only [id_run, id_pure]; omega⟩
  · simp only [h1]; exact ⟨h2, fun h => absurd rfl h⟩

/-- `pull` takes the first bits left and leaves the others; it answers their number, the lightest bit first. -/
theorem x4_pull (s : Bits) (n : ℕ) (h : X4Ok s) (b0 : s.bits < 8) (n1 : n ≤ 32) :
    (∃ l r, x4_rest s = l ++ r ∧ l.length = n ∧ (Bits.pull (α := α) s n).1 = some (x4_num l : ℤ) ∧ x4_rest (Bits.pull (α := α) s n).2 = r ∧
      X4Ok (Bits.pull (α := α) s n).2 ∧ (Bits.pull (α := α) s n).2.bits < 8 ∧ (Bits.pull (α := α) s n).2.data = s.data) ∨
    ((x4_rest s).length < n ∧ (Bits.pull (α := α) s n).1 = none) := by
  have sp := x4_pull_spec (α := α) s n h (by omega) (by exact_mod_cast n1)
  have kp := x4_pull_keep (α := α) s n b0 (by omega)
  have c0 : 0 ≤ x4_count s := by have := h.pos1; have := h.bits0; unfold x4_count; omega
  have l0 : 0 ≤ x4_left s := by
    unfold x4_left
    have : 0 ≤ x4_ahead (s.data.toList.drop s.pos.toNat) := by
      have hb : ∀ b ∈ s.data.toList.drop s.pos.toNat, 0 ≤ b := fun b hb => (h.bytes b (by simpa using List.mem_of_mem_drop hb)).1
      generalize s.data.toList.drop s.pos.toNat = l at hb
      induction l with
      | nil => exact le_refl _
      | cons a l ih =>
        have := ih fun b g => hb b (by simp [g])
        have := hb a (by simp)
        simp only [x4_ahead, List.foldr_cons] at *; omega
    have := h.acc0
    positivity
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le c0
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le l0
  split_ifs at sp with g
  · obtain ⟨s1, s2, s3, s4⟩ := sp
    left
    refine ⟨x4_low n v, x4_low (c - n) (v / 2 ^ n), ?_, x4_low_length _ _, ?_, ?_, s4, kp.2 (by rw [s1]; simp), kp.1⟩
    · rw [x4_rest, hc, hv, Int.toNat_natCast, Int.toNat_natCast, ← x4_low_split]; congr 1; omega
    · rw [s1, x4_num_low, hv]; push_cast; rfl
    · rw [x4_rest, s2, s3, hc, hv, Int.toNat_natCast, show ((c : ℤ) - n).toNat = c - n by omega]
      congr 1
  · right
    refine ⟨?_, sp⟩
    rw [x4_rest, x4_low_length]; omega

/-! ## One symbol -/

/-- What `construct` makes of the lengths `L`: the number of codes of each length, and the symbols in the order of RFC 1951. -/
structure X4Canon (L : List ℤ) (h : Huff) : Prop where
  size : L.length < 2 ^ 16
  small : ∀ l ∈ L, 0 ≤ l ∧ l ≤ 15
  count : ∀ l : ℕ, l ≤ 15 → Rs.idx h.count l = L.count (l : ℤ)
  order : ∀ (s : ℕ) (hs : s < L.length), L[s] ≠ 0 → h.symbol[x4_place L s L[s]]? = some (s : ℤ)

/-- `construct` makes the tables of the code that the lengths alone fix (RFC 1951, section 3.2.2). -/
theorem x4_construct (lengths : Array ℤ) (h : Huff) (h0 : ∀ l ∈ lengths, 0 ≤ l) (size : lengths.size < 2 ^ 16) (e : construct (α := α) lengths = some h) :
    X4Canon lengths.toList h := by
  obtain ⟨L⟩ := lengths
  replace h0 : ∀ l ∈ L, 0 ≤ l := by simpa using h0
  dsimp only
  unfold construct at e
  obtain ⟨⟨o, count⟩, l1, e⟩ := x4_bo e
  rw [← Array.forIn_toList] at l1
  have k1 := x4_pre L _ (fun n (s : Option Huff × Array ℤ) => s.1 = none ∧ s.2.size = 16 ∧ (∀ l ∈ L.take n, l ≤ 15) ∧
      ∀ l : ℕ, l ≤ 15 → Rs.idx s.2 l = (L.take n).count (l : ℤ)) (by
    rintro n a ⟨o, c⟩ t ha ⟨p1, p2, p3, p4⟩ e
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨q1, e⟩ := x4_go e rfl
    obtain ⟨v, q2, e⟩ := x4_bo e
    cases e
    have a0 := h0 a (by rw [← ha]; exact List.getElem_mem hn)
    have a1 : a ≤ 15 := by simpa [MAX_BITS] using q1
    have q3 : v = Rs.idx c a + 1 := by unfold Rs.checkedI at q2; split_ifs at q2; cases q2; rfl
    refine ⟨_, rfl, rfl, by simpa [Rs.setIdx] using p2, ?_, ?_⟩
    · intro l hl
      rw [List.take_succ_eq_append_getElem hn] at hl
      rcases List.mem_append.mp hl with hl | hl
      · exact p3 l hl
      · rw [List.mem_singleton.mp hl, ha]; exact a1
    · intro l hl
      have p4' := p4 l hl
      simp only at p2 p4' ⊢
      rw [List.take_succ_eq_append_getElem hn, List.count_append, List.count_singleton, ha, idx_setIdx _ _ _ _ a0 (by omega) (by omega)]
      by_cases k : a = l
      · subst k
        simp [q3, p4']
      · simp [k, p4']) (none, _) _ ⟨rfl, by simp [MAX_BITS], by simp, by
        intro l hl
        interval_cases l <;> simp [MAX_BITS, Rs.idx]⟩ l1
  obtain ⟨rfl, k2, k3, k4⟩ := k1
  simp only [List.take_length] at k3 k4
  clear l1
  simp only at e k2 k4
  rcases ite_eq_iff.mp e with ⟨c, e'⟩ | ⟨c, e'⟩
  · have z0 := k4 0 (by omega)
    have c' : L.count 0 = L.length := by
      have : ((L.count 0 : ℕ) : ℤ) = L.length := z0.symm.trans c
      omega
    cases e'
    exact ⟨size, fun l hl => ⟨h0 l hl, k3 l hl⟩, k4, fun s hs hl => absurd (List.count_eq_length.mp c' _ (List.getElem_mem hs)).symm hl⟩
  clear e
  obtain ⟨⟨o, left⟩, l2, e⟩ := x4_bo e'
  rw [← Array.forIn_toList] at l2
  clear e'
  have k5 := x4_pre _ _ (fun n (s : Option Huff × ℤ) => s.1 = none) (by
    rintro n a ⟨o, w⟩ t ha p1 e
    obtain ⟨q1, e⟩ := x4_go e rfl
    cases e
    exact ⟨_, rfl, rfl⟩) (none, _) _ rfl l2
  simp only at k5
  subst k5
  clear l2
  obtain ⟨offs, l4, e'⟩ := x4_bo e
  rw [← Array.forIn_toList] at l4
  clear e
  have k6 := x4_pre _ _ (fun n (s : Array ℤ) => s.size = 16 ∧ ∀ l : ℕ, 1 ≤ l → l ≤ n + 1 → l ≤ 15 → Rs.idx s l = x4_below L l) (by
    rintro n a c t ha ⟨p1, p2⟩ e
    cases e
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    have hn' : n < 14 := by simpa [Rs.rangeI, MAX_BITS] using hn
    have ha : a = 1 + n := by rw [← ha]; simp [Rs.rangeI]
    refine ⟨_, rfl, by simpa [Rs.setIdx] using p1, fun l l1 l2 l3 => ?_⟩
    rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega)]
    by_cases k : a + 1 = l
    · have q1 := p2 (n + 1) (by omega) (by omega) (by omega)
      have q2 := k4 (n + 1) (by omega)
      have q3 : a = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [ite_eq_left k, q3, q1, q2, ← k, q3, x4_below_succ L _ (by omega)]
      push_cast; ring
    · rw [ite_eq_right k]
      exact p2 l l1 (by omega) l3) _ _ ⟨by simp [MAX_BITS], fun l l1 l2 l3 => by
        have : l = 1 := by omega
        subst this
        rw [show ((1 : ℕ) : ℤ) = 1 from rfl, x4_below_one]; simp [MAX_BITS, Rs.idx]⟩ l4
  clear l4
  have k7 : ∀ l : ℕ, 1 ≤ l → l ≤ 15 → Rs.idx offs l = x4_below L l := fun l l1 l2 => k6.2 l l1 (by simp [Rs.rangeI, MAX_BITS]; omega) l2
  replace k6 := k6.1
  obtain ⟨⟨offs', symbol⟩, l3, e⟩ := x4_bo e'
  rw [← Array.forIn_toList, Array.toList_mapIdx] at l3
  clear e'
  cases e
  have k8 := x4_pre _ _ (fun n (s : Array ℤ × Array ℤ) => s.1.size = 16 ∧ (∀ l : ℕ, 1 ≤ l → l ≤ 15 → Rs.idx s.1 l = x4_place L n l) ∧
      ∀ i (hi : i < L.length), i < n → L[i] ≠ 0 → s.2[x4_place L i L[i]]? = some (i : ℤ)) (by
    rintro n ⟨i, a⟩ ⟨c, d⟩ t ha ⟨p1, p2, p3⟩ e
    rw [List.getElem?_mapIdx] at ha
    obtain ⟨a', ha, hb⟩ := Option.map_eq_some_iff.1 ha
    cases hb
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    have a0 := h0 a (by rw [← ha]; exact List.getElem_mem hn)
    have a1 := k3 a (by rw [← ha]; exact List.getElem_mem hn)
    have tk : ∀ l : ℤ, x4_place L (n + 1) l = x4_place L n l + if a = l then 1 else 0 := by
      intro l
      unfold x4_place
      rw [List.take_succ_eq_append_getElem hn, List.count_append, List.count_singleton, ha, Nat.add_assoc]; simp
    dsimp only at p1 p2 p3
    by_cases az : a = 0
    · have e : some (ForInStep.yield (c, d)) = some t := by simpa [az] using e
      cases e
      refine ⟨_, rfl, p1, fun l l1 l2 => ?_, fun i hi i1 i2 => ?_⟩
      · rw [tk, ite_eq_right (by omega)]; exact p2 l l1 l2
      · refine p3 i hi ?_ i2
        rcases Nat.lt_succ_iff_lt_or_eq.1 i1 with h | rfl
        · exact h
        · exact absurd (ha.trans az) i2
    · simp only [ne_eq, az, not_false_eq_true, ite_true] at e
      obtain ⟨v, q1, e⟩ := x4_bo e
      obtain ⟨w, q2, e⟩ := x4_bo e
      cases e
      have hv : v = n := by
        split_ifs at q1
        · exact (Option.some.inj q1).symm
        · cases q1
      have q3 : Rs.idx c a = x4_place L n a := by
        have := p2 a.toNat (by omega) (by omega)
        rwa [Int.toNat_of_nonneg a0] at this
      have q4 : x4_place L n a < d.size := by
        obtain ⟨h, _⟩ := Array.getElem?_eq_some_iff.1 (show d[(Rs.idx c a).toNat]? = some w from q2)
        rw [q3] at h; simpa using h
      refine ⟨_, rfl, by simpa [Rs.setIdx] using p1, fun l l1 l2 => ?_, fun i hi i1 i2 => ?_⟩
      · rw [idx_setIdx _ _ _ _ a0 (by omega) (by omega), tk]
        by_cases k : a = l
        · rw [ite_eq_left k, ite_eq_left k, q3, k]; push_cast; rfl
        · rw [ite_eq_right k, ite_eq_right k]; exact p2 l l1 l2
      · show (Rs.setIdx d (Rs.idx c a) v)[x4_place L i L[i]]? = _
        unfold Rs.setIdx
        rw [q3, Int.toNat_natCast, Array.getElem?_setIfInBounds]
        rcases Nat.lt_succ_iff_lt_or_eq.1 i1 with h | rfl
        · have h1 := h0 L[i] (List.getElem_mem hi)
          have := x4_place_ne L i n h hn (by omega) (by rw [ha]; omega)
          rw [ha] at this
          rw [ite_eq_right (by exact fun h => this h.symm)]
          exact p3 i hi h i2
        · rw [ha, ite_eq_left rfl, ite_eq_left q4, hv]) _ _ ⟨k6, fun l l1 l2 => by rw [k7 l l1 l2]; simp [x4_place], fun i _ hi => by omega⟩ l3
  exact ⟨size, fun l hl => ⟨h0 l hl, k3 l hl⟩, k4, fun s hs hl => k8.2.2 s hs (by simpa using hs) hl⟩


/-- The first code of `l` bits (RFC 1951, section 3.2.2): twice what follows the last code of the length before. -/
def x4_first (L : List ℤ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => 2 * (x4_first L l + if l = 0 then 0 else L.count (l : ℤ))

/-- The code of a symbol, from the lengths of the codes alone (RFC 1951, section 3.2.2): as many bits as its length says, which write, the
heaviest first, the first code of that length plus the number of smaller symbols that have the same length. -/
def X4Code (L : List ℤ) (s : ℕ) (code : List Bool) : Prop :=
  1 ≤ code.length ∧ L[s]? = some (code.length : ℤ) ∧ x4_heavy code = x4_first L code.length + (L.take s).count (code.length : ℤ)

theorem x4_heavy_append (l r : List Bool) : x4_heavy (l ++ r) = 2 ^ r.length * x4_heavy l + x4_heavy r := by
  induction r using List.reverseRecOn with
  | nil => simp [x4_heavy]
  | append_singleton r b ih => rw [← List.append_assoc, x4_heavy_snoc, ih, x4_heavy_snoc, List.length_append, List.length_singleton, pow_succ]; ring

theorem x4_first_le (L : List ℤ) {l m : ℕ} (hl : 1 ≤ l) (h : l < m) : 2 ^ (m - l) * (x4_first L l + L.count (l : ℤ)) ≤ x4_first L m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [x4_first]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := ih h
      rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
      nlinarith [Nat.zero_le (if m = 0 then 0 else L.count (m : ℤ))]
    · rw [if_neg (by omega), show l + 1 - l = 1 by omega, pow_one]

theorem x4_code_lt {L : List ℤ} {s : ℕ} {c : List Bool} (h : X4Code L s c) : x4_heavy c < x4_first L c.length + L.count (c.length : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := List.getElem?_eq_some_iff.mp h2
  have := x4_count_take_lt L s h4
  rw [h5] at this
  omega

/-- No code begins another one: what follows a code cannot be taken for a part of it. -/
theorem x4_prefix {L : List ℤ} {s s' : ℕ} {c c' r r' : List Bool} (h : X4Code L s c) (h' : X4Code L s' c') (e : c ++ r = c' ++ r') :
    s = s' ∧ c = c' ∧ r = r' := by
  have no : ∀ {s s' : ℕ} {c c' r r' : List Bool}, X4Code L s c → X4Code L s' c' → c ++ r = c' ++ r' → ¬ c.length < c'.length := by
    intro s s' c c' r r' h h' e lt
    obtain ⟨t, rfl⟩ : ∃ t, c' = c ++ t := by
      have : c <+: c' := List.prefix_of_prefix_length_le (l₃ := c ++ r) (List.prefix_append _ _) (by rw [e]; exact List.prefix_append _ _) lt.le
      exact ⟨_, this.choose_spec.symm⟩
    have a := x4_code_lt h
    have b := x4_first_le L h.1 lt
    have d := h'.2.2
    rw [x4_heavy_append] at d
    rw [List.length_append, Nat.add_sub_cancel_left] at b
    have t1 : x4_heavy t < 2 ^ t.length := by
      clear * -
      induction t using List.reverseRecOn with
      | nil => simp [x4_heavy]
      | append_singleton l b ih => rw [x4_heavy_snoc, List.length_append, List.length_singleton, pow_succ]; cases b <;> simp <;> omega
    rw [List.length_append] at d
    have : 2 ^ t.length * (x4_heavy c + 1) ≤ 2 ^ t.length * (x4_first L c.length + L.count (c.length : ℤ)) := Nat.mul_le_mul_left _ a
    rw [Nat.mul_add] at this
    omega
  have hl : c.length = c'.length := by
    rcases lt_trichotomy c.length c'.length with g | g | g
    · exact absurd g (no h h' e)
    · exact g
    · exact absurd g (no h' h e.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e hl
  refine ⟨?_, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨-, h2', h3'⟩ := h'
  have mono : ∀ a b : ℕ, a < b → L[a]? = some (c.length : ℤ) → (L.take a).count (c.length : ℤ) < (L.take b).count (c.length : ℤ) := by
    intro a b ab ha
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.mp ha
    have g3 : (L.take (a + 1)).count (c.length : ℤ) = (L.take a).count (c.length : ℤ) + 1 := by
      rw [List.take_succ_eq_append_getElem g1, List.count_append, g2]; simp
    have := (List.take_sublist_take_left (l := L) (show a + 1 ≤ b by omega)).count_le (c.length : ℤ)
    omega
  rcases lt_trichotomy s s' with g | g | g
  · have := mono _ _ g h2; omega
  · exact g
  · have := mono _ _ g h2'; omega

/-- The `m`-th element of some value. -/
theorem x4_nth (L : List ℤ) (l : ℤ) (m : ℕ) (h : m < L.count l) : ∃ s, L[s]? = some l ∧ (L.take s).count l = m := by
  induction L using List.reverseRecOn with
  | nil => simp at h
  | append_singleton L a ih =>
    by_cases c : m < L.count l
    · obtain ⟨s, h1, h2⟩ := ih c
      have := (List.getElem?_eq_some_iff.mp h1).1
      exact ⟨s, by rw [List.getElem?_append_left this]; exact h1, by rw [List.take_append_of_le_length this.le]; exact h2⟩
    · rw [List.count_append, List.count_singleton] at h
      by_cases e : a = l
      · subst e
        refine ⟨L.length, by simp, ?_⟩
        rw [List.take_left]; simp at h; omega
      · simp [e] at h; omega

/-- `decode` answers a symbol exactly when the stream goes on with its code, and takes that code and nothing else. -/
theorem x4_decode (s : Bits) (L : List ℤ) (h : Huff) (ok : X4Ok s) (b0 : s.bits < 8) (hc : X4Canon L h) :
    (∃ (sym : ℕ) (code : List Bool), (Bits.decode (α := α) s h).1 = some (sym : ℤ) ∧ X4Code L sym code ∧ x4_rest s = code ++ x4_rest (Bits.decode (α := α) s h).2 ∧
      X4Ok (Bits.decode (α := α) s h).2 ∧ (Bits.decode (α := α) s h).2.bits < 8 ∧ (Bits.decode (α := α) s h).2.data = s.data) ∨
    ((Bits.decode (α := α) s h).1 = none ∧ ∀ sym code r, X4Code L sym code → x4_rest s ≠ code ++ r) := by
  unfold Bits.decode
  simp only [id_bind, MAX_BITS]
  generalize hr : Id.run (forIn (Rs.rangeI 1 (15 + 1)) (none, s, (0 : ℤ), (0 : ℤ), (0 : ℤ)) _) = r
  let Q : Option (Option ℤ × Bits) × Bits × ℤ × ℤ × ℤ → Prop := fun r =>
    (∃ (sym : ℕ) (code : List Bool) (q : Bits), r.1 = some (some (sym : ℤ), q) ∧ X4Code L sym code ∧ x4_rest s = code ++ x4_rest q ∧ X4Ok q ∧ q.bits < 8 ∧ q.data = s.data) ∨
      ((r.1 = none ∨ ∃ q, r.1 = some (none, q)) ∧ ∀ sym code r, X4Code L sym code → x4_rest s ≠ code ++ r)
  have no : ∀ p t : List Bool, x4_rest s = p ++ t → (∀ k : ℕ, 1 ≤ k → k ≤ p.length → x4_first L k + L.count (k : ℤ) ≤ x4_heavy (p.take k)) →
      ∀ (sym : ℕ) (c r : List Bool), X4Code L sym c → c.length ≤ p.length → x4_rest s ≠ c ++ r := by
    intro p t h1 h2 sym c r hx hl e
    have a := x4_code_lt hx
    have b := h2 _ hx.1 hl
    have : p.take c.length = c := by
      have : (c ++ r).take c.length = c := List.take_left
      rw [← e, h1, List.take_append_of_le_length hl] at this; exact this
    rw [this] at b; omega
  have key : Q r := by
    rw [← hr]
    refine range_inv 1 (15 + 1) (by norm_num) _ _ (fun i (q : Option (Option ℤ × Bits) × Bits × ℤ × ℤ × ℤ) => q.1 = none ∧ ∃ p : List Bool, i = p.length + 1 ∧
        X4Ok q.2.1 ∧ q.2.1.bits < 8 ∧ q.2.1.data = s.data ∧ x4_rest s = p ++ x4_rest q.2.1 ∧ q.2.2.1 = 2 * (x4_heavy p : ℤ) ∧ q.2.2.2.1 = x4_first L (p.length + 1) ∧
        q.2.2.2.2 = x4_below L (p.length + 1) ∧ (∀ k : ℕ, 1 ≤ k → k ≤ p.length → x4_first L k + L.count (k : ℤ) ≤ x4_heavy (p.take k))) Q
      ⟨rfl, [], by simp, ok, b0, rfl, rfl, by simp [x4_heavy], by simp [x4_first], by simp [x4_below_one], fun k a b => by simp at b; omega⟩ ?_ ?_
    · rintro ⟨o, q, code, first, index⟩ ⟨h1, p, hp, qo, q0, q1, q2, -, -, -, e4⟩
      exact Or.inr ⟨Or.inl h1, fun sym c r hx => no p _ q2 e4 sym c r hx (by
        have := (hc.small _ (List.mem_of_getElem? hx.2.1)).2; omega)⟩
    · clear hr
      rintro i ⟨o, q, code, first, index⟩ i0 i1 ⟨h1, p, rfl, qo, q0, q1, q2, e1, e2, e3, e4⟩
      simp only at h1 qo q0 q1 q2 e1 e2 e3
      subst h1
      have cn := hc.count (p.length + 1) (by omega)
      have cs : L.count (((p.length + 1 : ℕ) : ℤ)) < 2 ^ 16 := lt_of_le_of_lt List.count_le_length hc.size
      push_cast at cn cs
      rcases x4_pull (α := α) q 1 qo q0 (by norm_num) with ⟨l, r, g1, g2, g3, g4, g5, g6, g7⟩ | ⟨g1, g2⟩
      swap
      · left
        refine ⟨_, by simp only [Nat.cast_one] at g2; simp only [g2]; rfl, Or.inr ⟨Or.inr ⟨_, rfl⟩, fun sym c r hx => ?_⟩⟩
        have z : x4_rest q = [] := List.length_eq_zero_iff.mp (by omega)
        intro hh
        refine no p _ q2 e4 sym c r hx ?_ hh
        have := congrArg List.length hh
        rw [q2, z, List.append_nil, List.length_append] at this; omega
      obtain ⟨b, rfl⟩ : ∃ b, l = [b] := by
        match l, g2 with
        | [b], _ => exact ⟨b, rfl⟩
      have g3 : (Bits.pull (α := α) q 1).1 = some ((b.toNat : ℕ) : ℤ) := by simpa [x4_num] using g3
      simp only [Nat.cast_one] at g4 g5 g6 g7
      have cc : Rs.bitOr code ((b.toNat : ℕ) : ℤ) = (x4_heavy (p ++ [b]) : ℤ) := by
        have := x4_or_shl ((b.toNat : ℕ) : ℤ) (x4_heavy p : ℤ) 1 (by positivity) (by cases b <;> simp) (by positivity)
        have cm : ∀ x y : ℤ, Rs.bitOr x y = Rs.bitOr y x := fun x y => by unfold Rs.bitOr; rw [Nat.or_comm]
        rw [cm, e1, show 2 * (x4_heavy p : ℤ) = Rs.shl (x4_heavy p : ℤ) (1 : ℕ) by unfold Rs.shl; simp; ring, this, x4_heavy_snoc]
        push_cast; ring
      have low : x4_first L (p.length + 1) ≤ x4_heavy (p ++ [b]) := by
        rw [x4_heavy_snoc, x4_first]
        by_cases z : p.length = 0
        · rw [if_pos z, z]; simp [x4_first]
        · have := e4 p.length (by omega) (le_refl _)
          rw [List.take_length] at this
          rw [if_neg z]; omega
      have q2' : x4_rest s = (p ++ [b]) ++ x4_rest (Bits.pull (α := α) q 1).2 := by rw [q2, g1, g4, List.append_assoc]
      simp only [g3, cc, e2]
      by_cases hit : (x4_heavy (p ++ [b]) : ℤ) < (x4_first L (p.length + 1) : ℤ) + Rs.idx h.count (p.length + 1)
      · left
        rw [if_pos hit, if_pos ⟨by omega, by omega⟩]
        rw [cn] at hit
        obtain ⟨sym, y1, y2⟩ := x4_nth L ((p.length + 1 : ℕ) : ℤ) (x4_heavy (p ++ [b]) - x4_first L (p.length + 1)) (by push_cast; omega)
        obtain ⟨y3, y4⟩ := List.getElem?_eq_some_iff.mp y1
        have y5 := hc.order sym y3 (by rw [y4]; omega)
        rw [y4, x4_place, y2] at y5
        have y6 : Rs.getO h.symbol (index + ((x4_heavy (p ++ [b]) : ℤ) - (x4_first L (p.length + 1) : ℤ))) = some (sym : ℤ) := by
          unfold Rs.getO
          rw [e3, ← y5]; congr 1; push_cast; omega
        refine ⟨_, by simp only [Except.toOption, y6]; rfl, Or.inl ⟨sym, p ++ [b], _, rfl, ⟨by simp, by simpa using y1, ?_⟩, q2', g5, g6, by rw [g7, q1]⟩⟩
        rw [List.length_append, List.length_singleton, y2]; omega
      · right
        rw [if_neg hit, if_pos ⟨by omega, by omega⟩]
        rw [cn] at hit
        refine ⟨_, by simp only [Except.toOption]; rfl, rfl, p ++ [b], by simp, g5, g6, by rw [g7, q1], q2', ?_, ?_, ?_, ?_⟩
        · simp only [Rs.shl]; norm_num; ring
        · rw [List.length_append, List.length_singleton, show x4_first L (p.length + 1 + 1) = 2 * (x4_first L (p.length + 1) + if p.length + 1 = 0 then 0 else L.count ((p.length + 1 : ℕ) : ℤ)) from rfl,
            if_neg (Nat.succ_ne_zero _)]
          simp only [Rs.shl, cn]; push_cast; norm_num; ring
        · simp only [cn, e3]
          rw [List.length_append, List.length_singleton]
          have := x4_below_succ L ((p.length : ℤ) + 1) (by omega)
          push_cast
          rw [this]; push_cast; ring
        · intro k k1 k2
          rw [List.length_append, List.length_singleton] at k2
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le k2) with k3 | rfl
          · rw [List.take_append_of_le_length (by omega)]; exact e4 k k1 (by omega)
          · rw [List.take_of_length_le (by simp)]; push_cast; omega
  rcases key with ⟨sym, code, q, h1, h2⟩ | ⟨h1 | ⟨q, h1⟩, h2⟩
  · simp only [h1]; exact Or.inl ⟨sym, code, rfl, h2⟩
  · simp only [h1]; exact Or.inr ⟨rfl, h2⟩
  · simp only [h1]; exact Or.inr ⟨rfl, h2⟩

/-! ## The symbols of a block -/

/-- The shortest length and the number of further bits of the symbols 257 to 285 (RFC 1951, section 3.2.5). -/
def x4_lengths : List (ℕ × ℕ) := [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 1), (13, 1), (15, 1), (17, 1), (19, 2), (23, 2),
  (27, 2), (31, 2), (35, 3), (43, 3), (51, 3), (59, 3), (67, 4), (83, 4), (99, 4), (115, 4), (131, 5), (163, 5), (195, 5), (227, 5), (258, 0)]

/-- The shortest distance and the number of further bits of the 30 symbols of distance (RFC 1951, section 3.2.5). -/
def x4_distances : List (ℕ × ℕ) := [(1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (7, 1), (9, 2), (13, 2), (17, 3), (25, 3), (33, 4), (49, 4), (65, 5), (97, 5),
  (129, 6), (193, 6), (257, 7), (385, 7), (513, 8), (769, 8), (1025, 9), (1537, 9), (2049, 10), (3073, 10), (4097, 11), (6145, 11), (8193, 12),
  (12289, 12), (16385, 13), (24577, 13)]

/-- `len` bytes taken `dist` bytes back; they start again from there when `len` is greater than `dist` (RFC 1951, section 3.2.3). -/
def x4_copy (out : List ℤ) (dist len : ℕ) : List ℤ := (List.range len).map fun k => out.getD (out.length - dist + k % dist) 0

/-- What the symbols of a block write after `out`, up to its end code: `X4Text L D out bits out' rest` reads `bits`, ends with the text `out'` and
leaves `rest`. `L` and `D` are the lengths of the codes of the bytes and lengths, and of the distances (RFC 1951, section 3.2.5). -/
inductive X4Text (L D : List ℤ) : List ℤ → List Bool → List ℤ → List Bool → Prop
  | byte (out b c bits out' rest) : b < 256 → X4Code L b c → X4Text L D (out ++ [(b : ℤ)]) bits out' rest → X4Text L D out (c ++ bits) out' rest
  | stop (out c rest) : X4Code L 256 c → X4Text L D out (c ++ rest) out rest
  | copy (out i j c e c' e' b x b' x' bits out' rest) : X4Code L (257 + i) c → x4_lengths[i]? = some (b, x) → e.length = x → X4Code D j c' →
      x4_distances[j]? = some (b', x') → e'.length = x' → b' + x4_num e' ≤ out.length →
      X4Text L D (out ++ x4_copy out (b' + x4_num e') (b + x4_num e)) bits out' rest → X4Text L D out (c ++ (e ++ (c' ++ (e' ++ bits)))) out' rest

theorem x4_text_grows {L D : List ℤ} {out out' : List ℤ} {bits rest : List Bool} (h : X4Text L D out bits out' rest) : ∃ t, out' = out ++ t := by
  induction h with
  | byte _ _ _ _ _ _ _ _ _ ih => obtain ⟨t, rfl⟩ := ih; exact ⟨_, List.append_assoc _ _ _⟩
  | stop => exact ⟨[], by simp⟩
  | copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => obtain ⟨t, rfl⟩ := ih; exact ⟨_, List.append_assoc _ _ _⟩

theorem x4_len_table (i : ℤ) (h : 0 ≤ i) : Rs.getO (LEN_BASE (α := α)) i = (x4_lengths[i.toNat]?).map (fun p => (p.1 : ℤ)) ∧
    Rs.getO (LEN_EXTRA (α := α)) i = (x4_lengths[i.toNat]?).map (fun p => (p.2 : ℤ)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  unfold Rs.getO LEN_BASE LEN_EXTRA
  rw [Int.toNat_natCast]
  by_cases c : n < 29
  · interval_cases n <;> exact ⟨rfl, rfl⟩
  · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [x4_lengths]; omega)]; exact ⟨rfl, rfl⟩

theorem x4_dist_table (i : ℤ) (h : 0 ≤ i) : Rs.getO (DIST_BASE (α := α)) i = (x4_distances[i.toNat]?).map (fun p => (p.1 : ℤ)) ∧
    Rs.getO (DIST_EXTRA (α := α)) i = (x4_distances[i.toNat]?).map (fun p => (p.2 : ℤ)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  unfold Rs.getO DIST_BASE DIST_EXTRA
  rw [Int.toNat_natCast]
  by_cases c : n < 30
  · interval_cases n <;> exact ⟨rfl, rfl⟩
  · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [x4_distances]; omega)]; exact ⟨rfl, rfl⟩

theorem x4_len_small : ∀ p ∈ x4_lengths, 3 ≤ p.1 ∧ p.1 ≤ 258 ∧ p.2 ≤ 5 := by decide

theorem x4_dist_small : ∀ p ∈ x4_distances, 1 ≤ p.1 ∧ p.1 ≤ 24577 ∧ p.2 ≤ 13 := by decide

theorem x4_copy_get (out : List ℤ) (dist n : ℕ) (d0 : 0 < dist) (d1 : dist ≤ out.length) :
    (out ++ x4_copy out dist n)[out.length + n - dist]? = some (out.getD (out.length - dist + n % dist) 0) := by
  by_cases c : n < dist
  · rw [List.getElem?_append_left (by omega), Nat.mod_eq_of_lt c, show out.length + n - dist = out.length - dist + n by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_append_right (by omega), x4_copy, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
    congr 3
    rw [show out.length + n - dist - out.length = n - dist by omega]
    exact (Nat.mod_eq_sub_mod (by omega)).symm

theorem x4_copy_succ (out : List ℤ) (dist n : ℕ) : x4_copy out dist (n + 1) = x4_copy out dist n ++ [out.getD (out.length - dist + n % dist) 0] := by
  simp [x4_copy, List.range_succ]

theorem x4_text_iff {L D out o : List ℤ} {bits t r c : List Bool} {sym : ℕ} (e : bits = c ++ t) (hc : X4Code L sym c) :
    X4Text L D out bits o r ↔ (sym < 256 ∧ X4Text L D (out ++ [(sym : ℤ)]) t o r) ∨ (sym = 256 ∧ o = out ∧ r = t) ∨
      ∃ i j e c' e' b x b' x' t', sym = 257 + i ∧ t = e ++ (c' ++ (e' ++ t')) ∧ x4_lengths[i]? = some (b, x) ∧ e.length = x ∧ X4Code D j c' ∧
        x4_distances[j]? = some (b', x') ∧ e'.length = x' ∧ b' + x4_num e' ≤ out.length ∧
        X4Text L D (out ++ x4_copy out (b' + x4_num e') (b + x4_num e)) t' o r := by
  constructor
  · intro h
    cases h with
    | byte _ b c1 b1 _ _ h1 h2 h3 => obtain ⟨rfl, rfl, rfl⟩ := x4_prefix hc h2 e.symm; exact Or.inl ⟨h1, h3⟩
    | stop _ c1 _ h1 => obtain ⟨rfl, rfl, rfl⟩ := x4_prefix hc h1 e.symm; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | copy _ i j c1 e1 c' e' b x b' x' b1 _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
      obtain ⟨rfl, rfl, rfl⟩ := x4_prefix hc h1 e.symm
      exact Or.inr (Or.inr ⟨i, j, e1, c', e', b, x, b', x', b1, rfl, rfl, h2, h3, h4, h5, h6, h7, h8⟩)
  · subst e
    rintro (⟨h1, h2⟩ | ⟨rfl, rfl, rfl⟩ | ⟨i, j, e1, c', e', b, x, b', x', b1, rfl, rfl, h2, h3, h4, h5, h6, h7, h8⟩)
    · exact .byte _ _ _ _ _ _ h1 hc h2
    · exact .stop _ _ _ hc
    · exact .copy _ i j c e1 c' e' b x b' x' b1 _ _ hc h2 h3 h4 h5 h6 h7 h8

theorem x4_text_code {L D out o : List ℤ} {bits r : List Bool} (h : X4Text L D out bits o r) : ∃ sym c t, X4Code L sym c ∧ bits = c ++ t := by
  cases h with
  | byte _ b c1 b1 _ _ h1 h2 h3 => exact ⟨_, _, _, h2, rfl⟩
  | stop _ c1 _ h1 => exact ⟨_, _, _, h1, rfl⟩
  | copy _ i j c1 e1 c' e' b x b' x' b1 _ _ h1 h2 h3 h4 h5 h6 h7 h8 => exact ⟨_, _, _, h1, rfl⟩

/-- The loop that copies bytes already written. -/
theorem x4_copy_loop (acc : Array ℤ) (d n : ℕ) (d0 : 0 < d) (d1 : d ≤ acc.size) (n0 : 0 < n) (E : Array ℤ → Option Unit × Bits × Array ℤ) (hE : ∀ a, (E a).1 = none) (r)
    (hr : Id.run (forIn (Rs.rangeI 0 (n : ℤ)) ((none : Option (Option Unit × Bits × Array ℤ)), acc) fun x __s =>
      match Rs.getO __s.2 (Int.ofNat __s.2.size - (d : ℤ)) with
      | some b => if Int.ofNat (__s.2.push b).size > MAX_OUT (α := α) then pure (ForInStep.done (some (E (__s.2.push b)), __s.2.push b)) else pure (ForInStep.yield (none, __s.2.push b))
      | _ => pure (ForInStep.done (some (E __s.2), __s.2))) = r) :
    (acc.size + n ≤ 33554432 ∧ r.1 = none ∧ r.2.toList = acc.toList ++ x4_copy acc.toList d n) ∨ (33554432 < acc.size + n ∧ ∃ v, r.1 = some v ∧ v.1 = none) := by
  rw [← hr]
  refine range_inv 0 n (by omega) _ _ (fun i (q : Option (Option Unit × Bits × Array ℤ) × Array ℤ) => ∃ m : ℕ, i = m ∧ (acc.size + m ≤ 33554432 ∨ m = 0) ∧ q.1 = none ∧ q.2.toList = acc.toList ++ x4_copy acc.toList d m)
    (fun r => (acc.size + n ≤ 33554432 ∧ r.1 = none ∧ r.2.toList = acc.toList ++ x4_copy acc.toList d n) ∨ (33554432 < acc.size + n ∧ ∃ v, r.1 = some v ∧ v.1 = none))
    ⟨0, rfl, Or.inr rfl, rfl, by simp [x4_copy]⟩ ?_ ?_
  · rintro q ⟨m, h1, h2, h3, h4⟩
    obtain rfl : m = n := by omega
    exact Or.inl ⟨by omega, h3, h4⟩
  · rintro i ⟨o, q⟩ i0 i1 ⟨m, rfl, h2, h3, h4⟩
    simp only at h3 h4
    subst h3
    have sz : q.size = acc.size + m := by rw [← Array.length_toList, h4]; simp [x4_copy]
    have g := x4_copy_get acc.toList d m d0 (by simpa using d1)
    rw [← h4, Array.length_toList] at g
    have g' : Rs.getO q (Int.ofNat q.size - (d : ℤ)) = some (acc.toList.getD (acc.size - d + m % d) 0) := by
      unfold Rs.getO
      rw [← g, Array.getElem?_toList]; congr 1; simp only [Int.ofNat_eq_natCast]; omega
    simp only [g']
    by_cases big : Int.ofNat (q.push (acc.toList.getD (acc.size - d + m % d) 0)).size > MAX_OUT (α := α)
    · left
      refine ⟨_, by rw [if_pos big]; rfl, Or.inr ⟨?_, _, rfl, hE _⟩⟩
      simp only [Array.size_push, MAX_OUT, Int.ofNat_eq_natCast] at big; omega
    · right
      refine ⟨_, by rw [if_neg big]; rfl, m + 1, by push_cast; rfl, Or.inl ?_, rfl, ?_⟩
      · simp only [Array.size_push, MAX_OUT, Int.ofNat_eq_natCast] at big; omega
      · simp only [Array.toList_push]
        rw [h4, x4_copy_succ, List.append_assoc, Array.length_toList]

/-- `inflate_codes` ends well exactly on the symbols of RFC 1951 up to an end code, and writes what they say: for a text of at most 32 MiB,
the bound of the reader, and under a million bits left. -/
theorem x4_codes (s : Bits) (L D : List ℤ) (lit dist : Huff) (out : Array ℤ) (ok : X4Ok s) (b0 : s.bits < 8) (hl : X4Canon L lit) (hd : X4Canon D dist) :
    (∀ s' o, inflate_codes (α := α) s lit dist out = (some (), s', o) →
      X4Text L D out.toList (x4_rest s) o.toList (x4_rest s') ∧ X4Ok s' ∧ s'.bits < 8 ∧ s'.data = s.data) ∧
    ∀ o r, X4Text L D out.toList (x4_rest s) o r → o.length ≤ 33554432 → (x4_rest s).length < 1000000 →
      ∃ s' o', inflate_codes (α := α) s lit dist out = (some (), s', o') ∧ o'.toList = o ∧ x4_rest s' = r := by
  unfold inflate_codes
  simp only [id_bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  generalize hf : (fun (x : ℕ) (__s : Option (Option Unit × Bits × Array ℤ) × Bits × Array ℤ) => (_ : Id (ForInStep (Option (Option Unit × Bits × Array ℤ) × Bits × Array ℤ)))) = f
  have step : ∀ (a : ℕ) (q : Bits) (acc : Array ℤ), X4Ok q → q.bits < 8 → 
      (∃ v q' acc', f a (none, q, acc) = .done (some v, q', acc') ∧ v.1 = none ∧ ∀ o r, X4Text L D acc.toList (x4_rest q) o r → ¬ o.length ≤ 33554432) ∨
      (∃ q' q'' acc', f a (none, q, acc) = .done (some (some (), q', acc), q'', acc') ∧ X4Ok q' ∧ q'.bits < 8 ∧ q'.data = q.data ∧
        ∀ o r, X4Text L D acc.toList (x4_rest q) o r ↔ o = acc.toList ∧ r = x4_rest q') ∨
      (∃ q' acc', f a (none, q, acc) = .yield (none, q', acc') ∧ X4Ok q' ∧ q'.bits < 8 ∧ q'.data = q.data ∧ (x4_rest q').length < (x4_rest q).length ∧
        ∀ o r, X4Text L D acc.toList (x4_rest q) o r ↔ X4Text L D acc'.toList (x4_rest q') o r) := by
    intro a q acc qo q0
    have dec := x4_decode (α := α) q L lit qo q0 hl
    rcases hd1 : Bits.decode (α := α) q lit with ⟨o1, q1⟩
    rw [hd1] at dec
    simp only at dec
    rcases dec with ⟨sym, c, rfl, g2, g3, g4, g5, g6⟩ | ⟨rfl, g2⟩
    swap
    · left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1]; rfl, rfl, fun o r h => ?_⟩
      obtain ⟨sym, c, t, h1, h2⟩ := x4_text_code h
      exact absurd h2 (g2 _ _ _ h1)
    have iff := fun o r => x4_text_iff (D := D) (out := acc.toList) (o := o) (r := r) g3 g2
    have c0 := g2.1
    have shorter : (x4_rest q1).length < (x4_rest q).length := by rw [g3, List.length_append]; omega
    by_cases s1 : sym < 256
    · have iff1 : ∀ o r, X4Text L D acc.toList (x4_rest q) o r ↔ X4Text L D (acc.push (sym : ℤ)).toList (x4_rest q1) o r := by
        intro o r
        rw [iff, Array.toList_push]
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨i, j, e, c', e', b, x, b', x', t', h, -⟩)
          · exact h
          · omega
          · omega
        · exact fun h => Or.inl ⟨s1, h⟩
      by_cases big : ((acc.push (sym : ℤ)).size : ℤ) > 33554432
      · left
        refine ⟨_, _, _, by
          rw [← hf]; simp only [hd1]
          rw [if_pos (by omega), if_pos ⟨by omega, by omega⟩]
          simp only [Except.toOption]
          rw [if_pos (show Int.ofNat (acc.push (sym : ℤ)).size > MAX_OUT (α := α) from big)]; rfl, rfl, fun o r h => ?_⟩
        obtain ⟨t, rfl⟩ := x4_text_grows ((iff1 o r).mp h)
        rw [List.length_append, Array.length_toList]; omega
      · right; right
        refine ⟨_, _, by
          rw [← hf]; simp only [hd1]
          rw [if_pos (by omega), if_pos ⟨by omega, by omega⟩]
          simp only [Except.toOption]
          rw [if_neg (show ¬ Int.ofNat (acc.push (sym : ℤ)).size > MAX_OUT (α := α) from big)]; rfl, g4, g5, g6, shorter, iff1⟩
    by_cases s2 : sym = 256
    · subst s2
      right; left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1]; rw [if_neg (by omega), if_pos (by omega)]; rfl, g4, g5, g6, fun o r => ?_⟩
      rw [iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨i, j, e, c', e', b, x, b', x', t', h, -⟩)
        · omega
        · exact h
        · omega
      · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
    obtain ⟨i, rfl⟩ : ∃ i, sym = 257 + i := ⟨sym - 257, by omega⟩
    have iff2 : ∀ o r, X4Text L D acc.toList (x4_rest q) o r ↔ ∃ j e c' e' b x b' x' t', x4_rest q1 = e ++ (c' ++ (e' ++ t')) ∧ x4_lengths[i]? = some (b, x) ∧ e.length = x ∧ X4Code D j c' ∧
        x4_distances[j]? = some (b', x') ∧ e'.length = x' ∧ b' + x4_num e' ≤ acc.toList.length ∧
        X4Text L D (acc.toList ++ x4_copy acc.toList (b' + x4_num e') (b + x4_num e)) t' o r := by
      intro o r
      rw [iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨i', j, e, c', e', b, x, b', x', t', h, h'⟩)
        · omega
        · omega
        · obtain rfl : i' = i := by omega
          exact ⟨j, e, c', e', b, x, b', x', t', h'⟩
      · rintro ⟨j, e, c', e', b, x, b', x', t', h'⟩
        exact Or.inr (Or.inr ⟨i, j, e, c', e', b, x, b', x', t', rfl, h'⟩)
    clear iff
    have n1 : ¬ ((257 + i : ℕ) : ℤ) < 256 := by omega
    have n2 : ¬ ((257 + i : ℕ) : ℤ) = 256 := by omega
    obtain ⟨tb1, tb2⟩ := x4_len_table (α := α) (((257 + i : ℕ) : ℤ) - 257) (by omega)
    rw [show ((((257 + i : ℕ) : ℤ) - 257)).toNat = i by omega] at tb1 tb2
    cases hi : x4_lengths[i]? with
    | none =>
      left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1, if_neg n1, if_neg n2, tb1, hi, Option.map_none]; rfl, rfl, fun o r h => ?_⟩
      obtain ⟨j, e, c', e', b, x, b', x', t', -, h, -⟩ := (iff2 _ _).mp h
      rw [hi] at h; cases h
    | some p =>
    obtain ⟨b, x⟩ := p
    rw [hi] at tb1 tb2
    simp only [Option.map_some] at tb1 tb2
    obtain ⟨m1, m2, m3⟩ := x4_len_small _ (List.mem_of_getElem? hi)
    simp only at m1 m2 m3
    have pl := x4_pull (α := α) q1 x g4 g5 (by omega)
    rcases hp1 : Bits.pull (α := α) q1 x with ⟨o2, q2⟩
    rw [hp1] at pl
    simp only at pl
    rcases pl with ⟨e, r2, k1, k2, rfl, rfl, k4, k5, k6⟩ | ⟨k1, rfl⟩
    swap
    · left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1, if_neg n1, if_neg n2, tb1, tb2, hp1]; rfl, rfl, fun o r h => ?_⟩
      obtain ⟨j, e, c', e', b1, x1, b', x', t', h1, h2, h3, -⟩ := (iff2 _ _).mp h
      rw [hi] at h2; cases h2
      rw [h1, List.length_append] at k1; omega
    have u1 := x4_num_lt e
    have u2 : 2 ^ e.length ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have w1 : (0 : ℤ) ≤ (x4_num e : ℤ) ∧ (x4_num e : ℤ) ≤ 2 ^ 64 - 1 := by constructor <;> omega
    have dec := x4_decode (α := α) q2 D dist k4 k5 hd
    rcases hd2 : Bits.decode (α := α) q2 dist with ⟨o3, q3⟩
    rw [hd2] at dec
    simp only at dec
    rcases dec with ⟨j, c', rfl, y2, y3, y4, y5, y6⟩ | ⟨rfl, y2⟩
    swap
    · left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1, if_neg n1, if_neg n2, tb1, tb2, hp1, if_pos w1, Except.toOption, hd2]; rfl, rfl, fun o r h => ?_⟩
      obtain ⟨j, e1, c', e', b1, x1, b', x', t', h1, h2, h3, h4, -⟩ := (iff2 _ _).mp h
      rw [hi] at h2; cases h2
      obtain ⟨rfl, h1'⟩ := List.append_inj (k1.symm.trans h1) (by omega)
      exact absurd h1' (y2 _ _ _ h4)
    obtain ⟨tb3, tb4⟩ := x4_dist_table (α := α) (j : ℤ) (by omega)
    rw [Int.toNat_natCast] at tb3 tb4
    cases hj : x4_distances[j]? with
    | none =>
      left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1, if_neg n1, if_neg n2, tb1, tb2, hp1, if_pos w1, Except.toOption, hd2, tb3, hj, Option.map_none]; rfl, rfl, fun o r h => ?_⟩
      obtain ⟨j', e1, c1, e', b1, x1, b', x', t', h1, h2, h3, h4, h5, -⟩ := (iff2 _ _).mp h
      rw [hi] at h2; cases h2
      obtain ⟨rfl, h1'⟩ := List.append_inj (k1.symm.trans h1) (by omega)
      obtain ⟨rfl, rfl, h1''⟩ := x4_prefix y2 h4 (y3.symm.trans h1')
      rw [hj] at h5; cases h5
    | some p =>
    obtain ⟨b', x'⟩ := p
    rw [hj] at tb3 tb4
    simp only [Option.map_some] at tb3 tb4
    obtain ⟨m4, m5, m6⟩ := x4_dist_small _ (List.mem_of_getElem? hj)
    simp only at m4 m5 m6
    have pl := x4_pull (α := α) q3 x' y4 y5 (by omega)
    rcases hp2 : Bits.pull (α := α) q3 x' with ⟨o4, q4⟩
    rw [hp2] at pl
    simp only at pl
    rcases pl with ⟨e', r4, z1, z2, rfl, rfl, z4, z5, z6⟩ | ⟨z1, rfl⟩
    swap
    · left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1, if_neg n1, if_neg n2, tb1, tb2, hp1, if_pos w1, Except.toOption, hd2, tb3, tb4, hp2]; rfl, rfl, fun o r h => ?_⟩
      obtain ⟨j', e1, c1, e', b1, x1, b2, x2, t', h1, h2, h3, h4, h5, h6, -⟩ := (iff2 _ _).mp h
      rw [hi] at h2; cases h2
      obtain ⟨rfl, h1'⟩ := List.append_inj (k1.symm.trans h1) (by omega)
      obtain ⟨rfl, rfl, h1''⟩ := x4_prefix y2 h4 (y3.symm.trans h1')
      rw [hj] at h5; cases h5
      rw [h1'', List.length_append] at z1; omega
    have u3 := x4_num_lt e'
    have u4 : 2 ^ e'.length ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have w2 : (0 : ℤ) ≤ (x4_num e' : ℤ) ∧ (x4_num e' : ℤ) ≤ 2 ^ 64 - 1 := by constructor <;> omega
    have iff3 : ∀ o r, X4Text L D acc.toList (x4_rest q) o r ↔ b' + x4_num e' ≤ acc.size ∧
        X4Text L D (acc.toList ++ x4_copy acc.toList (b' + x4_num e') (b + x4_num e)) (x4_rest q4) o r := by
      intro o r
      rw [iff2, ← Array.length_toList]
      constructor
      · rintro ⟨j', e1, c1, e2, b1, x1, b2, x2, t', h1, h2, h3, h4, h5, h6, h7, h8⟩
        rw [hi] at h2; cases h2
        obtain ⟨rfl, h1'⟩ := List.append_inj (k1.symm.trans h1) (by omega)
        obtain ⟨rfl, rfl, h1''⟩ := x4_prefix y2 h4 (y3.symm.trans h1')
        rw [hj] at h5; cases h5
        obtain ⟨rfl, rfl⟩ := List.append_inj (z1.symm.trans h1'') (by omega)
        exact ⟨h7, h8⟩
      · rintro ⟨h7, h8⟩
        exact ⟨j, e, c', e', b, x, b', x', _, by rw [k1, y3, z1], hi, k2, y2, hj, z2, h7, h8⟩
    by_cases far : (b' : ℤ) + (x4_num e' : ℤ) = 0 ∨ (b' : ℤ) + (x4_num e' : ℤ) > Int.ofNat acc.size
    · left
      refine ⟨_, _, _, by rw [← hf]; simp only [hd1, if_neg n1, if_neg n2, tb1, tb2, hp1, if_pos w1, Except.toOption, hd2, tb3, tb4, hp2, if_pos w2, if_pos far]; rfl, rfl, fun o r h => ?_⟩
      have := ((iff3 _ _).mp h).1
      simp only [Int.ofNat_eq_natCast] at far; omega
    have far' := far
    simp only [Int.ofNat_eq_natCast] at far'
    have fs : f a (none, q, acc) = _ := (congrFun (congrFun hf.symm a) (none, q, acc))
    simp only [hd1, if_neg n1, if_neg n2, tb1, tb2, hp1, if_pos w1, Except.toOption, hd2, tb3, tb4, hp2, if_pos w2, if_neg far] at fs
    generalize hz : Id.run (forIn (Rs.rangeI 0 ((b : ℤ) + (x4_num e : ℤ))) _ _) = z at fs
    have cp := x4_copy_loop (α := α) acc (b' + x4_num e') (b + x4_num e) (by omega) (by omega) (by omega) (fun a => (none, q4, a)) (fun _ => rfl) z (by
      push_cast; exact hz)
    rcases cp with ⟨a1, a2, a3⟩ | ⟨a1, v, a2, a3⟩
    · right; right
      have small : ¬ Int.ofNat z.2.size > MAX_OUT (α := α) := by
        show ¬ ((z.2.size : ℕ) : ℤ) > 33554432
        rw [← Array.length_toList, a3]; simp [x4_copy]; omega
      simp only [a2, if_neg small] at fs
      refine ⟨_, _, fs, z4, z5, by rw [z6, y6, k6, g6], ?_, ?_⟩
      · rw [g3, k1, y3, z1]; simp only [List.length_append]; omega
      · intro o r
        rw [iff3, a3]
        exact and_iff_right (by omega)
    · left
      simp only [a2] at fs
      refine ⟨v, _, _, fs, a3, fun o r h => ?_⟩
      obtain ⟨t, rfl⟩ := x4_text_grows ((iff3 _ _).mp h).2
      simp only [List.length_append, x4_copy, List.length_map, List.length_range, Array.length_toList]; omega
  clear hf
  have run : ∀ (l : List ℕ) (q : Bits) (acc : Array ℤ), X4Ok q → q.bits < 8 → ∀ z, Id.run (forIn l ((none : Option (Option Unit × Bits × Array ℤ)), q, acc) f) = z →
      (∀ s' o, z.1 = some (some (), s', o) → X4Text L D acc.toList (x4_rest q) o.toList (x4_rest s') ∧ X4Ok s' ∧ s'.bits < 8 ∧ s'.data = q.data) ∧
      ∀ o r, X4Text L D acc.toList (x4_rest q) o r → o.length ≤ 33554432 → (x4_rest q).length < l.length →
        ∃ s' o', z.1 = some (some (), s', o') ∧ o'.toList = o ∧ x4_rest s' = r := by
    intro l
    induction l with
    | nil => rintro q acc qo q0 z rfl; exact ⟨fun _ _ h => absurd (show none = _ from h) (by simp), fun o r _ _ h => by simp at h⟩
    | cons a l ih =>
      rintro q acc qo q0 z rfl
      rw [List.forIn_cons]
      rcases step a q acc qo q0 with ⟨v, q', acc', h1, h2, h3⟩ | ⟨q', q'', acc', h1, h2, h3, h4, h5⟩ | ⟨q', acc', h1, h2, h3, h4, h5, h6⟩
      · rw [h1]
        refine ⟨fun s' o h => ?_, fun o r h h' _ => absurd h' (h3 o r h)⟩
        obtain rfl : v = (some (), s', o) := Option.some.inj h
        cases h2
      · rw [h1]
        refine ⟨fun s' o h => ?_, fun o r h h' _ => ?_⟩
        · obtain ⟨rfl, rfl⟩ : q' = s' ∧ acc = o := by simpa using (Option.some.inj h)
          exact ⟨(h5 _ _).mpr ⟨rfl, rfl⟩, h2, h3, h4⟩
        · obtain ⟨rfl, rfl⟩ := (h5 _ _).mp h
          exact ⟨q', acc, rfl, rfl, rfl⟩
      · rw [h1]
        obtain ⟨i1, i2⟩ := ih q' acc' h2 h3 _ rfl
        refine ⟨fun s' o h => ?_, fun o r h h' h'' => ?_⟩
        · obtain ⟨j1, j2, j3, j4⟩ := i1 s' o h
          exact ⟨(h6 _ _).mpr j1, j2, j3, j4.trans h4⟩
        · exact i2 o r ((h6 _ _).mp h) h' (by simp only [List.length_cons] at h''; omega)
  obtain ⟨i1, i2⟩ := run (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)) s out ok b0 _ rfl
  constructor
  · intro s' o h
    refine i1 s' o ?_
    cases hz : (Id.run (forIn (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)) ((none : Option (Option Unit × Bits × Array ℤ)), s, out) f)).1 with
    | none => simp only [hz] at h; cases h
    | some v => simp only [hz] at h; exact congrArg some h
  · intro o r h h' h''
    obtain ⟨s', o', j1, j2⟩ := i2 o r h h' (by simpa [Rs.loopFuel] using h'')
    refine ⟨s', o', ?_, j2⟩
    simp only [j1]; rfl

/-! ## The tables that `construct` accepts -/

/-- The codes of each length fit in that length, 15 bits at most: no code is missing and none begins another one. -/
def X4Fits (L : List ℤ) : Prop := (∀ l ∈ L, 0 ≤ l ∧ l ≤ 15) ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 15 → x4_first L m + L.count (m : ℤ) ≤ 2 ^ m

theorem x4_run {β σ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (P : ℕ → σ → Prop)
    (step : ∀ n a s, l[n]? = some a → P n s → ∃ s', f a s = some (.yield s') ∧ P (n + 1) s') (s : σ) (h : P 0 s) :
    ∃ r, forIn l s f = some r ∧ P l.length r := by
  have gen : ∀ (suf : List β) (n : ℕ), (∀ i, suf[i]? = l[n + i]?) → ∀ s, P n s → ∃ r, forIn suf s f = some r ∧ P (n + suf.length) r := by
    intro suf
    induction suf with
    | nil => intro n _ s hs; exact ⟨s, rfl, hs⟩
    | cons a suf ih =>
      intro n hn s hs
      obtain ⟨s', h1, h3⟩ := step n a s (by have := hn 0; simpa using this.symm) hs
      obtain ⟨r, h4, h5⟩ := ih (n + 1) (fun i => by have := hn (i + 1); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) s' h3
      exact ⟨r, by rw [List.forIn_cons, h1]; exact h4, by simpa [Nat.add_assoc, Nat.add_comm 1] using h5⟩
  simpa using gen l 0 (by simp) s h

theorem x4_run_bind {β σ γ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (K : σ → Option γ) (P : ℕ → σ → Prop)
    (step : ∀ n a s, l[n]? = some a → P n s → ∃ s', f a s = some (.yield s') ∧ P (n + 1) s') (s : σ) (h : P 0 s)
    (hk : ∀ r, P l.length r → ∃ v, K r = some v) : ∃ v, (forIn l s f >>= K) = some v := by
  obtain ⟨r, h1, h2⟩ := x4_run l f P step s h
  obtain ⟨v, h3⟩ := hk r h2
  exact ⟨v, by rw [h1]; exact h3⟩

theorem x4_place_lt (L : List ℤ) (n : ℕ) (h : n < L.length) (h1 : 0 < L[n]) : x4_place L n L[n] + L.count 0 < L.length := by
  have a := x4_count_take_lt L n h
  have b : x4_below L (L[n] + 1) + L.count 0 ≤ L.length := by
    clear a
    generalize L[n] + 1 = l
    clear h1 h
    unfold x4_below
    have gen : ∀ p : ℤ → Bool, p 0 = false → L.countP p + L.count 0 ≤ L.length := by
      intro p hp
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.countP_cons, List.count_cons, List.length_cons]
        by_cases c : a = 0
        · subst c; simp [hp]; omega
        · simp only [beq_iff_eq, c, if_false]; split_ifs <;> omega
    exact gen _ (by simp)
  rw [x4_below_succ L _ h1] at b
  unfold x4_place; omega

theorem x4_construct_fits (lengths : Array ℤ) (h : Huff) (h0 : ∀ l ∈ lengths, 0 ≤ l) (size : lengths.size < 2 ^ 16) (e : construct (α := α) lengths = some h) :
    X4Fits lengths.toList := by
  have can := x4_construct (α := α) lengths h h0 size e
  refine ⟨can.small, ?_⟩
  obtain ⟨L⟩ := lengths
  replace h0 : ∀ l ∈ L, 0 ≤ l := by simpa using h0
  dsimp only at can ⊢
  unfold construct at e
  obtain ⟨⟨o, count⟩, l1, e⟩ := x4_bo e
  rw [← Array.forIn_toList] at l1
  have k1 := x4_pre L _ (fun n (s : Option Huff × Array ℤ) => s.1 = none) (by
    rintro n a ⟨o, c⟩ t ha p1 e
    obtain ⟨q1, e⟩ := x4_go e rfl
    obtain ⟨v, q2, e⟩ := x4_bo e
    cases e
    exact ⟨_, rfl, rfl⟩) (none, _) _ rfl l1
  simp only at k1
  subst k1
  simp only at e
  have cnt : ∀ l : ℕ, l ≤ 15 → Rs.idx count l = L.count (l : ℤ) := by
    have hc : h.count = count := by
      rcases ite_eq_iff.mp e with ⟨c, e'⟩ | ⟨c, e'⟩
      · cases e'; rfl
      · obtain ⟨⟨o, left⟩, l2, e⟩ := x4_bo e'
        rw [← Array.forIn_toList] at l2
        have k5 := x4_pre _ _ (fun n (s : Option Huff × ℤ) => s.1 = none) (by
          rintro n a ⟨o, w⟩ t ha p1 e
          obtain ⟨q1, e⟩ := x4_go e rfl
          cases e
          exact ⟨_, rfl, rfl⟩) (none, _) _ rfl l2
        simp only at k5
        subst k5
        obtain ⟨offs, l4, e'⟩ := x4_bo e
        obtain ⟨⟨offs', symbol⟩, l3, e⟩ := x4_bo e'
        cases e; rfl
    rw [← hc]; exact can.count
  rcases ite_eq_iff.mp e with ⟨c, e'⟩ | ⟨c, e'⟩
  · have z0 := cnt 0 (by omega)
    have c' : L.count 0 = L.length := by
      have : ((L.count 0 : ℕ) : ℤ) = L.length := z0.symm.trans c
      omega
    have z : ∀ m : ℕ, 1 ≤ m → L.count (m : ℤ) = 0 := fun m hm => List.count_eq_zero_of_not_mem fun hh => by
      have := List.count_eq_length.mp c' _ hh; omega
    have zf : ∀ m, x4_first L m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [x4_first, ih]; split_ifs with g; rfl; rw [z m (by omega)]
    intro m m1 m2
    rw [zf, z m m1]; positivity
  · obtain ⟨⟨o, left⟩, l2, -⟩ := x4_bo e'
    rw [← Array.forIn_toList] at l2
    have k5 := x4_pre _ _ (fun n (s : Option Huff × ℤ) => s.1 = none ∧ (n = 0 ∧ s.2 = 1 ∨ 0 < n ∧ s.2 = 2 ^ n - ((x4_first L n + L.count (n : ℤ) : ℕ) : ℤ)) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ n → x4_first L m + L.count (m : ℤ) ≤ 2 ^ m) (by
      rintro n a ⟨o, w⟩ t ha ⟨p1, p2, p3⟩ e
      obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
      have hn' : n < 15 := by simpa [Rs.rangeI, MAX_BITS] using hn
      have ha : a = ((n + 1 : ℕ) : ℤ) := by rw [← ha]; simp [Rs.rangeI]; ring
      obtain ⟨q1, e⟩ := x4_go e rfl
      cases e
      have val : Rs.shl w 1 - Rs.idx count a = 2 ^ (n + 1) - ((x4_first L (n + 1) + L.count ((n + 1 : ℕ) : ℤ) : ℕ) : ℤ) := by
        rw [ha, cnt (n + 1) (by omega), x4_first]
        unfold Rs.shl
        rcases p2 with ⟨rfl, p2⟩ | ⟨p0, p2⟩
        · simp only at p2; rw [p2]; simp [x4_first]
        · simp only at p2; rw [p2, if_neg (by omega), pow_succ]; push_cast; norm_num; ring
      simp only at q1 val
      rw [val] at q1
      refine ⟨_, rfl, rfl, Or.inr ⟨by omega, val⟩, fun m m1 m2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le m2) with g | rfl
      · exact p3 m m1 (by omega)
      · have : ((x4_first L (n + 1) + L.count ((n + 1 : ℕ) : ℤ) : ℕ) : ℤ) ≤ ((2 ^ (n + 1) : ℕ) : ℤ) := by push_cast at q1 ⊢; omega
        exact_mod_cast this) (none, _) _ ⟨rfl, Or.inl ⟨rfl, rfl⟩, fun m a b => by omega⟩ l2
    exact fun m m1 m2 => k5.2.2 m m1 (by simp [Rs.rangeI, MAX_BITS]; omega)

theorem x4_construct_some (lengths : Array ℤ) (size : lengths.size < 2 ^ 16) (fit : X4Fits lengths.toList) :
    ∃ h, construct (α := α) lengths = some h ∧ X4Canon lengths.toList h := by
  suffices ∃ h, construct (α := α) lengths = some h by
    obtain ⟨h, e⟩ := this
    exact ⟨h, e, x4_construct _ _ (fun l hl => (fit.1 l (by simpa using hl)).1) size e⟩
  obtain ⟨L⟩ := lengths
  obtain ⟨sm, fit⟩ := fit
  dsimp only at sm fit
  have size : L.length < 2 ^ 16 := size
  unfold construct
  dsimp only
  rw [← Array.forIn_toList]
  refine x4_run_bind L _ _ (fun n (s : Option Huff × Array ℤ) => s.1 = none ∧ s.2.size = 16 ∧ ∀ l : ℕ, l ≤ 15 → Rs.idx s.2 l = (L.take n).count (l : ℤ)) ?_
    (none, Array.replicate (Int.toNat (MAX_BITS (α := α) + 1)) 0) ⟨rfl, by simp [MAX_BITS], by
      intro l hl
      interval_cases l <;> simp [MAX_BITS, Rs.idx]⟩ ?_
  · rintro n a ⟨o, c⟩ ha ⟨p1, p2, p4⟩
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨a0, a1⟩ := sm a (by rw [← ha]; exact List.getElem_mem hn)
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le a0
    have pm := p4 m (by omega)
    simp only at pm p2
    have lt : (L.take n).count (m : ℤ) ≤ n := le_trans List.count_le_length (by simp)
    refine ⟨_, by
      rw [if_neg (by simp only [MAX_BITS]; omega), Rs.checkedI, if_pos (by rw [pm]; constructor <;> omega)]; rfl, rfl, by simpa [Rs.setIdx] using p2, ?_⟩
    intro l hl
    have p4' := p4 l hl
    simp only at p4' ⊢
    rw [List.take_succ_eq_append_getElem hn, List.count_append, List.count_singleton, ha, idx_setIdx _ _ _ _ a0 (by omega) (by omega)]
    by_cases k : m = l
    · subst k
      simp [p4']
    · simp [k, p4']
  rintro ⟨o, count⟩ ⟨rfl, k2, k4⟩
  simp only [List.take_length] at k4 k2
  simp only
  by_cases c : Rs.idx count 0 = Int.ofNat ({ toList := L } : Array ℤ).size
  · rw [if_pos c]; exact ⟨_, rfl⟩
  rw [if_neg c, ← Array.forIn_toList]
  have m15 : (Rs.rangeI 1 (MAX_BITS (α := α) + 1)).toList.length = 15 := by simp [Rs.rangeI, MAX_BITS]
  refine x4_run_bind _ _ _ (fun n (s : Option Huff × ℤ) => s.1 = none ∧ (n = 0 ∧ s.2 = 1 ∨ 0 < n ∧ s.2 = 2 ^ n - ((x4_first L n + L.count (n : ℤ) : ℕ) : ℤ))) ?_
    (none, 1) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ?_
  · rintro n a ⟨o, w⟩ ha ⟨p1, p2⟩
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    have hn' : n < 15 := by simpa [Rs.rangeI, MAX_BITS] using hn
    have ha : a = ((n + 1 : ℕ) : ℤ) := by rw [← ha]; simp [Rs.rangeI]; ring
    have val : Rs.shl w 1 - Rs.idx count a = 2 ^ (n + 1) - ((x4_first L (n + 1) + L.count ((n + 1 : ℕ) : ℤ) : ℕ) : ℤ) := by
      rw [ha, k4 (n + 1) (by omega), x4_first]
      unfold Rs.shl
      rcases p2 with ⟨rfl, p2⟩ | ⟨p0, p2⟩
      · simp only at p2; rw [p2]; simp [x4_first]
      · simp only at p2; rw [p2, if_neg (by omega), pow_succ]; push_cast; ring
    have ft := fit (n + 1) (by omega) (by omega)
    have ft' : ((x4_first L (n + 1) + L.count ((n + 1 : ℕ) : ℤ) : ℕ) : ℤ) ≤ 2 ^ (n + 1) := by exact_mod_cast ft
    refine ⟨(none, 2 ^ (n + 1) - ((x4_first L (n + 1) + L.count ((n + 1 : ℕ) : ℤ) : ℕ) : ℤ)), ?_, rfl, Or.inr ⟨by omega, rfl⟩⟩
    simp only [val]; rw [if_neg (by omega)]; rfl
  rintro ⟨o, left⟩ ⟨rfl, -⟩
  simp only
  rw [← Array.forIn_toList]
  refine x4_run_bind _ _ _ (fun n (s : Array ℤ) => s.size = 16 ∧ ∀ l : ℕ, 1 ≤ l → l ≤ n + 1 → l ≤ 15 → Rs.idx s l = x4_below L l) ?_
    _ ⟨by simp [MAX_BITS], fun l l1 l2 l3 => by
        have : l = 1 := by omega
        subst this
        rw [show ((1 : ℕ) : ℤ) = 1 from rfl, x4_below_one]; simp [MAX_BITS, Rs.idx]⟩ ?_
  · rintro n a c ha ⟨p1, p2⟩
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    have hn' : n < 14 := by simpa [Rs.rangeI, MAX_BITS] using hn
    have ha : a = 1 + n := by rw [← ha]; simp [Rs.rangeI]
    refine ⟨_, rfl, by simpa [Rs.setIdx] using p1, fun l l1 l2 l3 => ?_⟩
    rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega)]
    by_cases k : a + 1 = l
    · have q1 := p2 (n + 1) (by omega) (by omega) (by omega)
      have q2 := k4 (n + 1) (by omega)
      have q3 : a = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [ite_eq_left k, q3, q1, q2, ← k, q3, x4_below_succ L _ (by omega)]
      push_cast; ring
    · rw [ite_eq_right k]
      exact p2 l l1 (by omega) l3
  rintro offs ⟨k6, k7⟩
  have k7 : ∀ l : ℕ, 1 ≤ l → l ≤ 15 → Rs.idx offs l = x4_below L l := fun l l1 l2 => k7 l l1 (by simp [Rs.rangeI, MAX_BITS]; omega) l2
  rw [← Array.forIn_toList, Array.toList_mapIdx]
  have z0 := k4 0 (by omega)
  simp only [Nat.cast_zero] at z0
  have cz : L.count 0 ≤ L.length := List.count_le_length
  refine x4_run_bind _ _ _ (fun n (s : Array ℤ × Array ℤ) => s.1.size = 16 ∧ s.2.size + L.count 0 = L.length ∧ ∀ l : ℕ, 1 ≤ l → l ≤ 15 → Rs.idx s.1 l = x4_place L n l) ?_
    _ ⟨k6, by simp only [Array.size_replicate, z0, Int.ofNat_eq_natCast, List.size_toArray]; omega, fun l l1 l2 => by simp only; rw [k7 l l1 l2]; simp [x4_place]⟩ ?_
  · rintro n ⟨i, a⟩ ⟨c, d⟩ ha ⟨p1, p2, p3⟩
    rw [List.getElem?_mapIdx] at ha
    obtain ⟨a', ha, hb⟩ := Option.map_eq_some_iff.1 ha
    cases hb
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    have hn : n < L.length := hn
    have ha : L[n] = a := ha
    obtain ⟨a0, a1⟩ := sm a (by rw [← ha]; exact List.getElem_mem hn)
    have tk : ∀ l : ℤ, x4_place L (n + 1) l = x4_place L n l + if a = l then 1 else 0 := by
      intro l
      unfold x4_place
      rw [List.take_succ_eq_append_getElem hn, List.count_append, List.count_singleton, ha, Nat.add_assoc]; simp
    dsimp only at p1 p2 p3
    by_cases az : a = 0
    · refine ⟨(c, d), by simp [az], p1, p2, fun l l1 l2 => ?_⟩
      rw [tk, ite_eq_right (by omega)]; exact p3 l l1 l2
    · have q3 : Rs.idx c a = x4_place L n a := by
        have := p3 a.toNat (by omega) (by omega)
        rwa [Int.toNat_of_nonneg a0] at this
      have q4 := x4_place_lt L n hn (by rw [ha]; omega)
      rw [ha] at q4
      have q5 : Rs.getO d (Rs.idx c a) = some d[x4_place L n a] := by
        unfold Rs.getO; rw [q3, Int.toNat_natCast]; exact Array.getElem?_eq_getElem (by omega)
      refine ⟨_, by
        simp only [ne_eq, az, not_false_eq_true, ite_true]
        rw [if_pos (by constructor <;> omega), q5]; rfl, by simpa [Rs.setIdx] using p1, by simpa [Rs.setIdx] using p2, fun l l1 l2 => ?_⟩
      rw [idx_setIdx _ _ _ _ a0 (by omega) (by omega), tk]
      by_cases k : a = l
      · rw [ite_eq_left k, ite_eq_left k, q3, k]; push_cast; rfl
      · rw [ite_eq_right k, ite_eq_right k]; exact p3 l l1 l2
  · rintro ⟨a, b⟩ -
    exact ⟨_, rfl⟩

/-! ## The tables written in a block -/

/-- The order of the 19 lengths of the code of the lengths (RFC 1951, section 3.2.7). -/
def x4_order : List ℕ := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- The lengths of the codes of the symbols 0 to 18, from the numbers written in the order of the format; those not written are 0. -/
def x4_code_lengths (vs : List ℕ) : List ℤ := (List.range 19).map fun s => ((vs.getD (x4_order.idxOf s) 0 : ℕ) : ℤ)

/-- `n` lengths written with the code of the lengths `C`, after those of `acc` (RFC 1951, section 3.2.7): a symbol below 16 is a length, 16 repeats
the last one 3 to 6 times, 17 is 3 to 10 zeros and 18 is 11 to 138 zeros; the last symbol ends at `n` exactly. -/
inductive X4Lens (C : List ℤ) (n : ℕ) : List ℤ → List Bool → List ℤ → List Bool → Prop
  | stop (acc rest) : acc.length = n → X4Lens C n acc rest acc rest
  | one (acc v c bits o rest) : acc.length < n → v ≤ 15 → X4Code C v c → X4Lens C n (acc ++ [(v : ℤ)]) bits o rest → X4Lens C n acc (c ++ bits) o rest
  | again (acc p c e bits o rest) : acc.length < n → X4Code C 16 c → acc.getLast? = some p → e.length = 2 →
      X4Lens C n (acc ++ List.replicate (x4_num e + 3) p) bits o rest → X4Lens C n acc (c ++ (e ++ bits)) o rest
  | zeros (acc c e bits o rest) : acc.length < n → X4Code C 17 c → e.length = 3 →
      X4Lens C n (acc ++ List.replicate (x4_num e + 3) 0) bits o rest → X4Lens C n acc (c ++ (e ++ bits)) o rest
  | more (acc c e bits o rest) : acc.length < n → X4Code C 18 c → e.length = 7 →
      X4Lens C n (acc ++ List.replicate (x4_num e + 11) 0) bits o rest → X4Lens C n acc (c ++ (e ++ bits)) o rest

theorem x4_lens_le {C : List ℤ} {n : ℕ} {acc o : List ℤ} {bits rest : List Bool} (h : X4Lens C n acc bits o rest) : acc.length ≤ n := by
  cases h <;> omega

theorem x4_lens_iff {C : List ℤ} {n : ℕ} {acc o : List ℤ} {bits t r c : List Bool} {sym : ℕ} (lt : acc.length < n) (e : bits = c ++ t) (hc : X4Code C sym c) :
    X4Lens C n acc bits o r ↔ (sym ≤ 15 ∧ X4Lens C n (acc ++ [(sym : ℤ)]) t o r) ∨
      (∃ p e t', sym = 16 ∧ acc.getLast? = some p ∧ t = e ++ t' ∧ e.length = 2 ∧ X4Lens C n (acc ++ List.replicate (x4_num e + 3) p) t' o r) ∨
      (∃ e t', sym = 17 ∧ t = e ++ t' ∧ e.length = 3 ∧ X4Lens C n (acc ++ List.replicate (x4_num e + 3) 0) t' o r) ∨
      (∃ e t', sym = 18 ∧ t = e ++ t' ∧ e.length = 7 ∧ X4Lens C n (acc ++ List.replicate (x4_num e + 11) 0) t' o r) := by
  constructor
  · intro h
    cases h with
    | stop _ _ h => omega
    | one _ v c1 b1 _ _ h1 h2 h3 h4 => obtain ⟨rfl, rfl, rfl⟩ := x4_prefix hc h3 e.symm; exact Or.inl ⟨h2, h4⟩
    | again _ p c1 e1 b1 _ _ h1 h2 h3 h4 h5 => obtain ⟨rfl, rfl, rfl⟩ := x4_prefix hc h2 e.symm; exact Or.inr (Or.inl ⟨p, e1, b1, rfl, h3, rfl, h4, h5⟩)
    | zeros _ c1 e1 b1 _ _ h1 h2 h3 h4 => obtain ⟨rfl, rfl, rfl⟩ := x4_prefix hc h2 e.symm; exact Or.inr (Or.inr (Or.inl ⟨e1, b1, rfl, rfl, h3, h4⟩))
    | more _ c1 e1 b1 _ _ h1 h2 h3 h4 => obtain ⟨rfl, rfl, rfl⟩ := x4_prefix hc h2 e.symm; exact Or.inr (Or.inr (Or.inr ⟨e1, b1, rfl, rfl, h3, h4⟩))
  · subst e
    rintro (⟨h1, h2⟩ | ⟨p, e, t', rfl, h1, rfl, h2, h3⟩ | ⟨e, t', rfl, rfl, h2, h3⟩ | ⟨e, t', rfl, rfl, h2, h3⟩)
    · exact .one _ _ _ _ _ _ lt h1 hc h2
    · exact .again _ _ _ _ _ _ _ lt hc h1 h2 h3
    · exact .zeros _ _ _ _ _ _ lt hc h2 h3
    · exact .more _ _ _ _ _ _ lt hc h2 h3

theorem x4_lens_code {C : List ℤ} {n : ℕ} {acc o : List ℤ} {bits r : List Bool} (lt : acc.length < n) (h : X4Lens C n acc bits o r) :
    ∃ sym c t, X4Code C sym c ∧ bits = c ++ t := by
  cases h with
  | stop _ _ h => omega
  | one _ v c1 b1 _ _ h1 h2 h3 h4 => exact ⟨_, _, _, h3, rfl⟩
  | again _ p c1 e1 b1 _ _ h1 h2 h3 h4 h5 => exact ⟨_, _, _, h2, rfl⟩
  | zeros _ c1 e1 b1 _ _ h1 h2 h3 h4 => exact ⟨_, _, _, h2, rfl⟩
  | more _ c1 e1 b1 _ _ h1 h2 h3 h4 => exact ⟨_, _, _, h2, rfl⟩

/-- The two lists of lengths at the head of a block with its own codes (RFC 1951, section 3.2.7). -/
inductive X4Header (L D : List ℤ) (bits rest : List Bool) : Prop
  | mk (a b : ℕ) (vs : List ℕ) (ls : List ℤ) (t : List Bool) : a ≤ 29 → b ≤ 29 → 4 ≤ vs.length → vs.length ≤ 19 → (∀ v ∈ vs, v < 8) → X4Fits (x4_code_lengths vs) →
      X4Lens (x4_code_lengths vs) (a + 257 + (b + 1)) [] t ls rest → L = ls.take (a + 257) → D = ls.drop (a + 257) → X4Fits L → X4Fits D →
      bits = x4_low 5 a ++ (x4_low 5 b ++ (x4_low 4 (vs.length - 4) ++ (vs.flatMap (x4_low 3) ++ t))) → X4Header L D bits rest

theorem x4_low_num (l : List Bool) : x4_low l.length (x4_num l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, x4_low, x4_num, show (b.toNat + 2 * x4_num l) / 2 = x4_num l by cases b <;> simp <;> omega, ih]
    cases b <;> simp

theorem x4_low_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : x4_low n a = x4_low n b) : a = b := by
  have := congrArg x4_num h
  rwa [x4_num_low, x4_num_low, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Two states agree on a number read first. -/
theorem x4_low_front {n a : ℕ} {l r t : List Bool} (h : l ++ r = x4_low n a ++ t) (hl : l.length = n) (ha : a < 2 ^ n) : a = x4_num l ∧ r = t := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [x4_low_length]; exact hl)
  exact ⟨by rw [h1, x4_num_low, Nat.mod_eq_of_lt ha], h2⟩


theorem x4_put (acc : List ℤ) (m : ℕ) (v : ℤ) (h : acc.length < m) : Rs.setIdx (acc ++ List.replicate (m - acc.length) 0).toArray (acc.length : ℤ) v =
    ((acc ++ [v]) ++ List.replicate (m - (acc ++ [v]).length) 0).toArray := by
  apply Array.toList_inj.1
  simp only [Rs.setIdx, Array.toList_setIfInBounds, Int.toNat_natCast]
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, show m - acc.length = m - (acc ++ [v]).length + 1 by simp; omega, List.replicate_succ, List.set_cons_zero]
  simp

theorem x4_checked {x n v : ℤ} (h : (if 0 ≤ x ∧ x ≤ n then Except.ok x else Except.error () : Except Unit ℤ).toOption = some v) : v = x := by
  split_ifs at h
  · cases h; rfl
  · cases h

theorem x4_unchecked {x n : ℤ} (h : ∀ v, (if 0 ≤ x ∧ x ≤ n then Except.ok x else Except.error () : Except Unit ℤ).toOption = some v → False) : ¬ (0 ≤ x ∧ x ≤ n) :=
  fun c => h x (by rw [if_pos c]; rfl)

theorem x4_order_idx : ∀ i < 19, ∀ j < 19, (x4_order.idxOf j = i ↔ x4_order.getD i 0 = j) := by decide

theorem x4_order_get (i : ℕ) (h : i < 19) : Rs.idx (ORDER (α := α)) (i : ℤ) = (x4_order.getD i 0 : ℕ) ∧ x4_order.getD i 0 < 19 := by
  interval_cases i <;> exact ⟨rfl, by decide⟩

theorem x4_code_lengths_snoc (vs : List ℕ) (v : ℕ) (h : vs.length < 19) :
    x4_code_lengths (vs ++ [v]) = (x4_code_lengths vs).set (x4_order.getD vs.length 0) (v : ℤ) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  by_cases hj : j < 19
  · have k := x4_order_idx vs.length h j hj
    simp only [x4_code_lengths, List.getElem?_map, List.getElem?_range hj, Option.map_some, List.length_map, List.length_range]
    by_cases c : x4_order.getD vs.length 0 = j
    · rw [if_pos c, if_pos (by omega), k.mpr c]
      simp [List.getD_eq_getElem?_getD]
    · rw [if_neg c]
      have c' : x4_order.idxOf j ≠ vs.length := fun e => c (k.mp e)
      congr 2
      simp only [List.getD_eq_getElem?_getD]
      by_cases g : x4_order.idxOf j < vs.length
      · rw [List.getElem?_append_left g]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · rw [List.getElem?_eq_none (by simp [x4_code_lengths]; omega)]
    split_ifs with c1 c2
    · simp only [x4_code_lengths, List.length_map, List.length_range] at c2; omega
    · rfl
    · rw [List.getElem?_eq_none (by simp [x4_code_lengths]; omega)]

theorem x4_bindP {β γ : Type} {P : β → Prop} {Q : γ → Prop} (x : Id β) (K : β → Id γ) (h : P (Id.run x)) (hK : ∀ z, P z → Q (K z)) : Q (x >>= K) := hK _ h

/-- What the loop that reads the lengths of the codes of the lengths has to give. -/
def X4TriplesRun (q : Bits) (n : ℕ) (z : Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ) : Prop :=
  (∃ v, z.1 = some v ∧ v.1 = none ∧ ∀ (vs : List ℕ) t, vs.length = n → x4_rest q ≠ vs.flatMap (x4_low 3) ++ t) ∨
    (z.1 = none ∧ ∃ vs : List ℕ, vs.length = n ∧ (∀ v ∈ vs, v < 8) ∧ x4_rest q = vs.flatMap (x4_low 3) ++ x4_rest z.2.1 ∧ X4Ok z.2.1 ∧ z.2.1.bits < 8 ∧
      z.2.1.data = q.data ∧ z.2.2.toList = x4_code_lengths vs)

/-- The loop that reads the lengths of the codes of the lengths. -/
theorem x4_triples (q : Bits) (ok : X4Ok q) (b0 : q.bits < 8) (n : ℕ) (hn : n ≤ 19)
    (g : ℤ → Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ → Id (ForInStep (Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ)))
    (hg1 : ∀ i st, (Bits.pull (α := α) st.2.1 3).1 = none → ∃ v z, g i st = .done (some v, z) ∧ v.1 = none)
    (hg2 : ∀ i st t, (Bits.pull (α := α) st.2.1 3).1 = some t → 0 ≤ t ∧ t ≤ 2 ^ 16 - 1 →
      g i st = .yield (none, (Bits.pull (α := α) st.2.1 3).2, Rs.setIdx st.2.2 (Rs.idx (ORDER (α := α)) i) t)) :
    X4TriplesRun q n
      (Id.run (forIn (Rs.rangeI 0 (n : ℤ)) (none, q, Array.replicate (Int.toNat 19) (0 : ℤ)) g)) := by
  have len : ∀ vs : List ℕ, (vs.flatMap (x4_low 3)).length = 3 * vs.length := by
    intro vs; induction vs with
    | nil => rfl
    | cons a vs ih => rw [List.flatMap_cons, List.length_append, ih, x4_low_length, List.length_cons]; ring
  refine range_inv 0 n (by omega) _ _ (fun i (z : Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ) => z.1 = none ∧ ∃ vs : List ℕ, (vs.length : ℤ) = i ∧ (∀ v ∈ vs, v < 8) ∧
      x4_rest q = vs.flatMap (x4_low 3) ++ x4_rest z.2.1 ∧ X4Ok z.2.1 ∧ z.2.1.bits < 8 ∧ z.2.1.data = q.data ∧ z.2.2.toList = x4_code_lengths vs) (X4TriplesRun q n)
    ⟨rfl, [], rfl, by simp, by simp, ok, b0, rfl, by simp [x4_code_lengths, List.range_succ]⟩ ?_ ?_
  · rintro z ⟨h1, vs, h2, h3⟩
    exact Or.inr ⟨h1, vs, by omega, h3⟩
  · rintro i ⟨o, b, a⟩ i0 i1 ⟨h1, vs, rfl, h3, h4, h5, h6, h7, h8⟩
    simp only at h1 h4 h5 h6 h7 h8
    subst h1
    have p := x4_pull (α := α) b 3 h5 h6 (by norm_num)
    simp only [Nat.cast_ofNat] at p
    rcases p with ⟨l, r, e1, e2, e3, e4, k1, k2, k3⟩ | ⟨e1, e2⟩
    · right
      have n1 := x4_num_lt l
      rw [e2] at n1
      norm_num at n1
      have w : (0 : ℤ) ≤ (x4_num l : ℤ) ∧ (x4_num l : ℤ) ≤ 2 ^ 16 - 1 := by constructor <;> omega
      refine ⟨(none, (Bits.pull (α := α) b 3).2, Rs.setIdx a (Rs.idx (ORDER (α := α)) (vs.length : ℤ)) (x4_num l)), hg2 _ (none, b, a) _ e3 w, rfl, vs ++ [x4_num l], by simp, ?_, ?_, k1, k2, by rw [k3, h7], ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h3 v hv
        · rw [List.mem_singleton.mp hv]; exact n1
      · rw [h4, e1, List.flatMap_append, List.append_assoc, ← e4]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← e2, x4_low_num]
      · obtain ⟨o1, o2⟩ := x4_order_get (α := α) vs.length (by omega)
        rw [x4_code_lengths_snoc _ _ (by omega), ← h8, o1]
        simp [Rs.setIdx]
    · left
      obtain ⟨v, z, y1, y2⟩ := hg1 (vs.length : ℤ) (none, b, a) e2
      refine ⟨_, y1, Or.inl ⟨_, rfl, y2, fun vs' t hl hh => ?_⟩⟩
      have := congrArg List.length (h4.symm.trans hh)
      rw [List.length_append, List.length_append, len, len] at this
      omega

/-- What the loop that repeats a length has to give. -/
def X4RepeatRun (acc : List ℤ) (n run : ℕ) (p : ℤ) (z : Option (Option (Huff × Huff) × Bits) × Array ℤ × ℤ) : Prop :=
  (∃ v, z.1 = some v ∧ v.1 = none ∧ n < acc.length + run) ∨
    (z.1 = none ∧ acc.length + run ≤ n ∧ z.2.1.toList = (acc ++ List.replicate run p) ++ List.replicate (n - (acc.length + run)) 0 ∧ z.2.2 = acc.length + run)

/-- The loop that repeats a length. -/
theorem x4_repeat (acc : List ℤ) (n run : ℕ) (p : ℤ) (hn : acc.length ≤ n)
    (g : ℤ → Option (Option (Huff × Huff) × Bits) × Array ℤ × ℤ → Id (ForInStep (Option (Option (Huff × Huff) × Bits) × Array ℤ × ℤ)))
    (hg1 : ∀ i st, Rs.getO st.2.1 st.2.2 = none → ∃ v z, g i st = .done (some v, z) ∧ v.1 = none)
    (hg2 : ∀ i st x, Rs.getO st.2.1 st.2.2 = some x → g i st = .yield (none, Rs.setIdx st.2.1 st.2.2 p, st.2.2 + 1)) :
    X4RepeatRun acc n run p
      (Id.run (forIn (Rs.rangeI 0 (run : ℤ)) (none, (acc ++ List.replicate (n - acc.length) 0).toArray, (acc.length : ℤ)) g)) := by
  refine range_inv 0 run (by omega) (none, (acc ++ List.replicate (n - acc.length) 0).toArray, (acc.length : ℤ)) g (fun i (z : Option (Option (Huff × Huff) × Bits) × Array ℤ × ℤ) => z.1 = none ∧ ∃ m : ℕ, (m : ℤ) = i ∧ acc.length + m ≤ n ∧
      z.2.1.toList = (acc ++ List.replicate m p) ++ List.replicate (n - (acc.length + m)) 0 ∧ z.2.2 = acc.length + m)
    (X4RepeatRun acc n run p) ⟨rfl, 0, rfl, by omega, by simp, by simp⟩ ?_ ?_
  · rintro z ⟨h1, m, h2, h3⟩
    obtain rfl : m = run := by omega
    exact Or.inr ⟨h1, h3⟩
  · rintro i ⟨o, a, k⟩ i0 i1 ⟨h1, m, rfl, h2, h3, h4⟩
    simp only at h1 h3 h4
    subst h1 h4
    have sz : a.size = n := by rw [← Array.length_toList, h3]; simp; omega
    by_cases c : acc.length + m < n
    · right
      have g1 : Rs.getO a ((acc.length : ℤ) + m) = some a[acc.length + m] := by
        unfold Rs.getO; rw [show ((acc.length : ℤ) + m).toNat = acc.length + m by omega]; exact Array.getElem?_eq_getElem (by omega)
      refine ⟨_, hg2 _ (none, a, _) _ g1, rfl, m + 1, by push_cast; rfl, by omega, ?_, by push_cast; ring⟩
      simp only [Rs.setIdx, Array.toList_setIfInBounds]
      rw [h3, show ((acc.length : ℤ) + m).toNat = (acc ++ List.replicate m p).length by simp; omega, List.set_append_right _ _ (le_refl _), Nat.sub_self,
        show n - (acc.length + m) = n - (acc.length + (m + 1)) + 1 by omega, List.replicate_succ, List.set_cons_zero, List.replicate_succ' (n := m)]
      simp
    · left
      have g1 : Rs.getO a ((acc.length : ℤ) + m) = none := by
        unfold Rs.getO; exact Array.getElem?_eq_none (by omega)
      obtain ⟨v, z, y1, y2⟩ := hg1 (m : ℤ) (none, a, _) g1
      exact ⟨_, y1, Or.inl ⟨_, rfl, y2, by omega⟩⟩

theorem x4_low_flat (m : ℕ) : ∀ (vs ws : List ℕ) (t t' : List Bool), vs.length = ws.length → (∀ v ∈ vs, v < 2 ^ m) → (∀ v ∈ ws, v < 2 ^ m) →
    vs.flatMap (x4_low m) ++ t = ws.flatMap (x4_low m) ++ t' → vs = ws ∧ t = t' := by
  intro vs
  induction vs with
  | nil => intro ws t t' h _ _ e; rw [List.length_eq_zero_iff.mp h.symm] at e ⊢; exact ⟨rfl, by simpa using e⟩
  | cons a vs ih =>
    intro ws t t' h h1 h2 e
    cases ws with
    | nil => simp at h
    | cons b ws =>
      simp only [List.flatMap_cons, List.append_assoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [x4_low_length, x4_low_length])
      obtain rfl := x4_low_inj (h1 a (by simp)) (h2 b (by simp)) e1
      obtain ⟨rfl, rfl⟩ := ih ws t t' (by simpa using h) (fun v hv => h1 v (by simp [hv])) (fun v hv => h2 v (by simp [hv])) e2
      exact ⟨rfl, rfl⟩

/-- What the loop that reads the lengths has to give. -/
def X4LensRun (C : List ℤ) (n : ℕ) (acc : List ℤ) (q : Bits) (z : Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ × ℤ) : Prop :=
  (((∃ v, z.1 = some v ∧ v.1 = none) ∨ (z.1 = none ∧ z.2.2.1.size = n ∧ z.2.2.2 ≠ n)) ∧ ∀ o r, ¬ X4Lens C n acc (x4_rest q) o r) ∨
    (z.1 = none ∧ z.2.2.1.size = n ∧ z.2.2.2 = n ∧ X4Ok z.2.1 ∧ z.2.1.bits < 8 ∧ z.2.1.data = q.data ∧
      ∀ o r, X4Lens C n acc (x4_rest q) o r ↔ o = z.2.2.1.toList ∧ r = x4_rest z.2.1)

/-- What one round of the loop that reads the lengths has to give. -/
def X4LensStep (C : List ℤ) (n : ℕ) (acc : List ℤ) (b : Bits) : ForInStep (Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ × ℤ) → Prop
  | .done z => (∃ v, z.1 = some v ∧ v.1 = none) ∧ ∀ o r, ¬ X4Lens C n acc (x4_rest b) o r
  | .yield z => z.1 = none ∧ ((z.2.2.1.size = n ∧ (n : ℤ) < z.2.2.2 ∧ ∀ o r, ¬ X4Lens C n acc (x4_rest b) o r) ∨
      ∃ acc', z.2.2.1 = (acc' ++ List.replicate (n - acc'.length) 0).toArray ∧ z.2.2.2 = acc'.length ∧ acc.length < acc'.length ∧ acc'.length ≤ n ∧ X4Ok z.2.1 ∧
        z.2.1.bits < 8 ∧ z.2.1.data = b.data ∧ ∀ o r, X4Lens C n acc (x4_rest b) o r ↔ X4Lens C n acc' (x4_rest z.2.1) o r)

theorem x4_lens_loop (C : List ℤ) (n : ℕ)
    (f : ℕ → Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ × ℤ → Id (ForInStep (Option (Option (Huff × Huff) × Bits) × Bits × Array ℤ × ℤ)))
    (fin : ∀ i st, ¬ st.2.2.2 < Int.ofNat st.2.2.1.size → f i st = .done (none, st.2.1, st.2.2.1, st.2.2.2))
    (step : ∀ i st acc, X4Ok st.2.1 → st.2.1.bits < 8 → acc.length < n → st.2.2.1 = (acc ++ List.replicate (n - acc.length) 0).toArray → st.2.2.2 = (acc.length : ℤ) →
      X4LensStep C n acc st.2.1 (f i st)) :
    ∀ (l : List ℕ) (q : Bits) (acc : List ℤ), X4Ok q → q.bits < 8 → acc.length ≤ n → n - acc.length + 1 < l.length →
      X4LensRun C n acc q (Id.run (forIn l (none, q, (acc ++ List.replicate (n - acc.length) 0).toArray, (acc.length : ℤ)) f)) := by
  have size : ∀ acc : List ℤ, acc.length ≤ n → (acc ++ List.replicate (n - acc.length) 0).toArray.size = n := by intro acc h; simp; omega
  intro l
  induction l with
  | nil => intro q acc _ _ _ h; simp at h
  | cons a l ih =>
    intro q acc ok b0 hle hl
    rw [List.forIn_cons]
    by_cases c : acc.length < n
    swap
    · obtain rfl : acc.length = n := by omega
      rw [fin _ _ (by show ¬ (acc.length : ℤ) < Int.ofNat _; rw [size acc (le_refl _)]; simp)]
      refine Or.inr ⟨rfl, size acc (le_refl _), rfl, ok, b0, rfl, fun o r => ?_⟩
      constructor
      · intro h
        show o = acc ++ List.replicate (acc.length - acc.length) 0 ∧ r = x4_rest q
        generalize x4_rest q = B at h ⊢
        cases h with
        | stop => exact ⟨by simp, rfl⟩
        | one => omega
        | again => omega
        | zeros => omega
        | more => omega
      · intro h
        obtain ⟨rfl, rfl⟩ : o = acc ++ List.replicate (acc.length - acc.length) 0 ∧ r = x4_rest q := h
        simpa using X4Lens.stop (C := C) (n := acc.length) acc (x4_rest q) rfl
    have st := step a (none, q, (acc ++ List.replicate (n - acc.length) 0).toArray, (acc.length : ℤ)) acc ok b0 c rfl rfl
    generalize f a _ = w at st
    rcases w with ⟨_, z⟩ | ⟨o, b', a', k'⟩
    · obtain ⟨⟨v, h1, h2⟩, h3⟩ := st
      exact Or.inl ⟨Or.inl ⟨v, h1, h2⟩, h3⟩
    obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨acc', h1', h1'', h2, h3, h4, h5, h6, h7⟩⟩ := st
    · simp only at h1 h2 h3
      subst h1
      cases l with
      | nil => simp at hl
      | cons a2 l =>
        show X4LensRun C n acc q (Id.run (forIn (a2 :: l) (none, b', a', k') f))
        rw [List.forIn_cons, fin _ _ (by show ¬ k' < Int.ofNat a'.size; rw [h2]; simp only [Int.ofNat_eq_natCast]; omega)]
        exact Or.inl ⟨Or.inr ⟨rfl, h2, by show k' ≠ n; omega⟩, h4⟩
    · simp only at h1 h1' h1'' h4 h5 h6 h7
      subst h1 h1' h1''
      have := ih b' acc' h4 h5 h3 (by simp only [List.length_cons] at hl; omega)
      show X4LensRun C n acc q (Id.run (forIn l _ f))
      rcases this with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4, g5, g6, g7⟩
      · exact Or.inl ⟨g1, fun o r h => g2 o r ((h7 o r).mp h)⟩
      · exact Or.inr ⟨g1, g2, g3, g4, g5, g6.trans h6, fun o r => (h7 o r).trans (g7 o r)⟩

theorem x4_lens_nonneg {C : List ℤ} {n : ℕ} {acc o : List ℤ} {bits rest : List Bool} (h : X4Lens C n acc bits o rest) (h0 : ∀ x ∈ acc, 0 ≤ x) : ∀ x ∈ o, 0 ≤ x := by
  induction h with
  | stop => exact h0
  | one acc v c bits o rest _ _ _ _ ih =>
    refine ih fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact h0 x hx
    · rw [List.mem_singleton.mp hx]; positivity
  | again acc p c e bits o rest _ _ hp _ _ ih =>
    refine ih fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact h0 x hx
    · rw [(List.mem_replicate.mp hx).2]; exact h0 p (List.mem_of_getLast? hp)
  | zeros acc c e bits o rest _ _ _ _ ih =>
    refine ih fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact h0 x hx
    · rw [(List.mem_replicate.mp hx).2]
  | more acc c e bits o rest _ _ _ _ ih =>
    refine ih fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact h0 x hx
    · rw [(List.mem_replicate.mp hx).2]

/-- What a reader of the head of a block has to give. -/
def X4Heads (s : Bits) (z : Option (Huff × Huff) × Bits) : Prop :=
  (z.1 = none ∧ ∀ L D r, ¬ X4Header L D (x4_rest s) r) ∨
    ∃ L D lit dist, z.1 = some (lit, dist) ∧ X4Canon L lit ∧ X4Canon D dist ∧ X4Ok z.2 ∧ z.2.bits < 8 ∧ z.2.data = s.data ∧
      ∀ L' D' r, X4Header L' D' (x4_rest s) r ↔ L' = L ∧ D' = D ∧ r = x4_rest z.2

set_option maxRecDepth 4000 in
/-- The tables written at the head of a block are read exactly when they are those of RFC 1951, section 3.2.7. -/
theorem x4_dynamic (s : Bits) (ok : X4Ok s) (b0 : s.bits < 8) : X4Heads s (dynamic_pair (α := α) s) := by
  unfold dynamic_pair
  dsimp only
  have p1 := x4_pull (α := α) s 5 ok b0 (by norm_num)
  simp only [Nat.cast_ofNat] at p1
  split
  swap
  · rename_i h1
    rcases p1 with ⟨l1, r1, e1, e2, e3, -⟩ | ⟨e1, -⟩
    · exact absurd e3 (h1 _)
    refine Or.inl ⟨rfl, ?_⟩
    rintro L D r ⟨a, b, vs, ls, t, -, -, -, -, -, -, -, -, -, -, -, h⟩
    rw [h, List.length_append, x4_low_length] at e1; omega
  rename_i v1 h1
  rcases p1 with ⟨l1, r1, e1, e2, e3, e4, k1, k2, k3⟩ | ⟨-, e1⟩
  swap
  · rw [h1] at e1; cases e1
  obtain rfl : v1 = (x4_num l1 : ℤ) := Option.some.inj (h1.symm.trans e3)
  clear h1 e3
  generalize (Bits.pull (α := α) s 5).2 = q1 at *
  subst e4
  have n1 := x4_num_lt l1
  rw [e2] at n1
  norm_num at n1
  split
  swap
  · rename_i h2; exact absurd (by constructor <;> omega) (x4_unchecked h2)
  rename_i N1 g1
  have g1 := x4_checked g1
  have p2 := x4_pull (α := α) q1 5 k1 k2 (by norm_num)
  simp only [Nat.cast_ofNat] at p2
  split
  swap
  · rename_i h2
    rcases p2 with ⟨l2, r2, f1, f2, f3, -⟩ | ⟨f1, -⟩
    · exact absurd f3 (h2 _)
    refine Or.inl ⟨rfl, ?_⟩
    rintro L D r ⟨a, b, vs, ls, t, a1, -, -, -, -, -, -, -, -, -, -, h⟩
    obtain ⟨-, g⟩ := x4_low_front (e1.symm.trans h) e2 (by norm_num; omega)
    rw [g, List.length_append, x4_low_length] at f1; omega
  rename_i v2 h2
  rcases p2 with ⟨l2, r2, f1, f2, f3, f4, k4, k5, k6⟩ | ⟨-, f1⟩
  swap
  · rw [h2] at f1; cases f1
  obtain rfl : v2 = (x4_num l2 : ℤ) := Option.some.inj (h2.symm.trans f3)
  clear h2 f3
  generalize (Bits.pull (α := α) q1 5).2 = q2 at *
  subst f4
  have n2 := x4_num_lt l2
  rw [f2] at n2
  norm_num at n2
  split
  swap
  · rename_i h3; exact absurd (by constructor <;> omega) (x4_unchecked h3)
  rename_i N2 g2
  have g2 := x4_checked g2
  have p3 := x4_pull (α := α) q2 4 k4 k5 (by norm_num)
  simp only [Nat.cast_ofNat] at p3
  split
  swap
  · rename_i h3
    rcases p3 with ⟨l3, r3, y1, y2, y3, -⟩ | ⟨y1, -⟩
    · exact absurd y3 (h3 _)
    refine Or.inl ⟨rfl, ?_⟩
    rintro L D r ⟨a, b, vs, ls, t, a1, a2, -, -, -, -, -, -, -, -, -, h⟩
    obtain ⟨-, g⟩ := x4_low_front (e1.symm.trans h) e2 (by norm_num; omega)
    obtain ⟨-, g⟩ := x4_low_front (f1.symm.trans g) f2 (by norm_num; omega)
    rw [g, List.length_append, x4_low_length] at y1; omega
  rename_i v3 h3
  rcases p3 with ⟨l3, r3, y1, y2, y3, y4, k7, k8, k9⟩ | ⟨-, y1⟩
  swap
  · rw [h3] at y1; cases y1
  obtain rfl : v3 = (x4_num l3 : ℤ) := Option.some.inj (h3.symm.trans y3)
  clear h3 y3
  generalize (Bits.pull (α := α) q2 4).2 = q3 at *
  subst y4
  have n3 := x4_num_lt l3
  rw [y2] at n3
  norm_num at n3
  split
  swap
  · rename_i h4; exact absurd (by constructor <;> omega) (x4_unchecked h4)
  rename_i N3 g3
  have g3 := x4_checked g3
  have front : ∀ {a b : ℕ} {vs : List ℕ} {t : List Bool}, a ≤ 29 → b ≤ 29 → 4 ≤ vs.length → vs.length ≤ 19 →
      x4_rest s = x4_low 5 a ++ (x4_low 5 b ++ (x4_low 4 (vs.length - 4) ++ (vs.flatMap (x4_low 3) ++ t))) →
      a = x4_num l1 ∧ b = x4_num l2 ∧ vs.length = x4_num l3 + 4 ∧ x4_rest q3 = vs.flatMap (x4_low 3) ++ t := by
    intro a b vs t a1 a2 a3 a4 h
    obtain ⟨u1, g⟩ := x4_low_front (e1.symm.trans h) e2 (by norm_num; omega)
    obtain ⟨u2, g⟩ := x4_low_front (f1.symm.trans g) f2 (by norm_num; omega)
    obtain ⟨u3, g⟩ := x4_low_front (y1.symm.trans g) y2 (by norm_num; omega)
    exact ⟨u1, u2, by omega, g⟩
  split
  · rename_i big
    refine Or.inl ⟨rfl, ?_⟩
    rintro L D r ⟨a, b, vs, ls, t, a1, a2, a3, a4, -, -, -, -, -, -, -, h⟩
    obtain ⟨u1, u2, u3, -⟩ := front a1 a2 a3 a4 h
    omega
  rename_i small
  have ex : ∃ n : ℕ, N3 = n ∧ n ≤ 19 := ⟨x4_num l3 + 4, by rw [g3]; push_cast; rfl, by omega⟩
  obtain ⟨n, hn, hn19⟩ := ex
  rw [hn] at g3 small ⊢
  refine x4_bindP _ _ (x4_triples (α := α) q3 k7 k8 n hn19 _ ?_ ?_) ?_
  · intro i st h
    split
    · rename_i h'; rw [h] at h'; cases h'
    · exact ⟨_, _, rfl, rfl⟩
  · intro i st t h w
    split
    swap
    · rename_i h'; exact absurd h (h' _)
    rename_i t' h'
    obtain rfl : t' = t := Option.some.inj (h'.symm.trans h)
    split
    swap
    · rename_i h''; exact absurd w (x4_unchecked h'')
    rename_i N hN
    rw [x4_checked hN]; rfl
  rintro ⟨o4, q4, cl⟩ (⟨v, h4, h5, h6⟩ | ⟨h4, vs, h5, h6, h7, h8, h9, h10, h11⟩)
  · simp only at h4
    subst h4
    refine Or.inl ⟨h5, ?_⟩
    rintro L D r ⟨a, b, vs, ls, t, a1, a2, a3, a4, -, -, -, -, -, -, -, h⟩
    obtain ⟨u1, u2, u3, u4⟩ := front a1 a2 a3 a4 h
    exact h6 vs t (by omega) u4
  simp only at h4 h7 h8 h9 h10 h11
  subst h4
  have csz : cl.size = 19 := by rw [← Array.length_toList, h11]; simp [x4_code_lengths]
  have cnn : ∀ l ∈ cl, 0 ≤ l := by
    intro l hl
    rw [← Array.mem_toList_iff, h11, x4_code_lengths] at hl
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hl
    positivity
  have same : ∀ {ws : List ℕ} {t : List Bool}, ws.length = x4_num l3 + 4 → (∀ v ∈ ws, v < 8) → x4_rest q3 = ws.flatMap (x4_low 3) ++ t → ws = vs ∧ t = x4_rest q4 := by
    intro ws t w1 w2 w3
    exact x4_low_flat 3 ws vs t _ (by omega) w2 h6 (w3.symm.trans h7)
  split
  · rename_i h; cases h
  split
  swap
  · rename_i h12
    refine Or.inl ⟨rfl, ?_⟩
    rintro L D r ⟨a, b, ws, ls, t, a1, a2, a3, a4, a5, a6, -, -, -, -, -, h⟩
    obtain ⟨u1, u2, u3, u4⟩ := front a1 a2 a3 a4 h
    obtain ⟨rfl, -⟩ := same u3 a5 u4
    obtain ⟨coder, u5, -⟩ := x4_construct_some (α := α) cl (by omega) (by rw [h11]; exact a6)
    exact h12 _ u5
  rename_i coder h12
  have can := x4_construct (α := α) cl coder cnn (by omega) h12
  have fits := x4_construct_fits (α := α) cl coder cnn (by omega) h12
  rw [h11] at can fits
  obtain ⟨m, hm, hm1⟩ : ∃ m : ℕ, (N1 + N2).toNat = m ∧ m = x4_num l1 + 257 + (x4_num l2 + 1) := ⟨_, rfl, by omega⟩
  rw [hm, Std.Legacy.Range.forIn_eq_forIn_range']
  have loop := x4_lens_loop (x4_code_lengths vs) m
  refine x4_bindP _ _ (loop _ ?_ ?_ _ q4 [] h8 h9 (by simp) (by simp only [Std.Legacy.Range.size, List.length_range', List.length_nil, Rs.loopFuel]; omega)) ?_
  · intro i st hk
    rw [if_pos hk]
    rfl
  · intro i st acc bo bb lt ha hk
    have asz : st.2.2.1.size = m := by rw [ha]; simp; omega
    have lt' : st.2.2.2 < Int.ofNat st.2.2.1.size := by rw [asz, hk]; simp only [Int.ofNat_eq_natCast]; omega
    rw [if_neg (not_not.mpr lt')]
    generalize st.2.1 = b at *
    generalize st.2.2.1 = arr at *
    generalize st.2.2.2 = idx at *
    subst hk
    clear lt'
    have dec := x4_decode (α := α) b _ coder bo bb can
    generalize (Bits.decode (α := α) b coder).2 = b1 at dec ⊢
    generalize (Bits.decode (α := α) b coder).1 = o1 at dec ⊢
    rcases dec with ⟨sym, c, c1, c2, c3, c4, c5, c6⟩ | ⟨c1, c2⟩
    swap
    · split
      · cases c1
      · exact ⟨⟨_, rfl, rfl⟩, fun o r h => by obtain ⟨sym, c, t, u1, u2⟩ := x4_lens_code lt h; exact c2 _ _ _ u1 u2⟩
    have s19 : sym < 19 := by
      have := (List.getElem?_eq_some_iff.mp c2.2.1).1
      simpa [x4_code_lengths] using this
    have iff := fun o r => x4_lens_iff (n := m) (o := o) (r := r) lt c3 c2
    split
    swap
    · rename_i h; exact absurd c1 (h _)
    rename_i vs1
    obtain rfl : vs1 = (sym : ℤ) := Option.some.inj c1
    clear c1
    by_cases s15 : sym ≤ 15
    · rw [if_pos (by omega)]
      refine ⟨rfl, Or.inr ⟨acc ++ [(sym : ℤ)], ?_, by simp, by simp, by simp; omega, c4, c5, c6, fun o r => ?_⟩⟩
      · simp only [ha]; exact x4_put acc m sym lt
      · rw [iff]
        constructor
        · rintro (⟨-, h⟩ | ⟨p, e, t', h, -⟩ | ⟨e, t', h, -⟩ | ⟨e, t', h, -⟩)
          · exact h
          · omega
          · omega
          · omega
        · exact fun h => Or.inl ⟨s15, h⟩
    rw [if_neg (by omega)]
    have m320 : m ≤ 400 := by omega
    have fill : ∀ (e : List Bool) (t' : List Bool) (k : ℕ), (∀ o r, X4Lens (x4_code_lengths vs) m acc (x4_rest b) o r ↔ X4Lens (x4_code_lengths vs) m (acc ++ List.replicate k 0) t' o r) →
        0 < k → ∀ b2, x4_rest b2 = t' → X4Ok b2 → b2.bits < 8 → b2.data = b1.data →
        X4LensStep (x4_code_lengths vs) m acc b (.yield (none, b2, arr, (acc.length : ℤ) + k)) := by
      rintro e t' k h k0 b2 rfl u1 u2 u3
      refine ⟨rfl, ?_⟩
      by_cases g : acc.length + k ≤ m
      · right
        refine ⟨acc ++ List.replicate k 0, ?_, by simp, by simp; omega, by simp; omega, u1, u2, u3.trans c6, h⟩
        simp only [ha, List.append_assoc, List.length_append, List.length_replicate]
        rw [show m - acc.length = k + (m - (acc.length + k)) by omega, List.replicate_add]
      · left
        refine ⟨asz, by simp only; omega, fun o r hh => ?_⟩
        have := x4_lens_le ((h o r).mp hh)
        simp at this; omega
    clear * - iff c2 c3 c4 c5 c6 lt fill asz ha m320 s15 s19
    split
    · rename_i h16
      obtain rfl : sym = 16 := by omega
      split
      · refine ⟨⟨_, rfl, rfl⟩, fun o r h => ?_⟩
        rcases (iff o r).mp h with ⟨h, -⟩ | ⟨p, e, t', -, h, -⟩ | ⟨e, t', h, -⟩ | ⟨e, t', h, -⟩
        · omega
        · rw [List.length_eq_zero_iff.mp (by omega : acc.length = 0)] at h; cases h
        · omega
        · omega
      rename_i ne
      have p := x4_pull (α := α) b1 2 c4 c5 (by norm_num)
      simp only [Nat.cast_ofNat] at p
      generalize (Bits.pull (α := α) b1 2).2 = b2 at p ⊢
      generalize (Bits.pull (α := α) b1 2).1 = o2 at p ⊢
      rcases p with ⟨e, r2, u1, u2, v1, v2, u3, u4, u5⟩ | ⟨u1, v1⟩
      swap
      · split
        · cases v1
        refine ⟨⟨_, rfl, rfl⟩, fun o r h => ?_⟩
        rcases (iff o r).mp h with ⟨h, -⟩ | ⟨p, e, t', -, -, h, h', -⟩ | ⟨e, t', h, -⟩ | ⟨e, t', h, -⟩
        · omega
        · rw [h, List.length_append] at u1; omega
        · omega
        · omega
      split
      swap
      · rename_i h; exact absurd v1 (h _)
      rename_i t
      obtain rfl : t = (x4_num e : ℤ) := Option.some.inj v1
      clear v1
      subst v2
      have n5 := x4_num_lt e
      rw [u2] at n5
      norm_num at n5
      have w5 : (0 : ℤ) ≤ (x4_num e : ℤ) + 3 ∧ (x4_num e : ℤ) + 3 ≤ 2 ^ 64 - 1 := by constructor <;> omega
      split
      swap
      · rename_i h; exact absurd w5 (x4_unchecked h)
      rename_i N hN
      have hN := x4_checked hN
      obtain ⟨q, hq⟩ : ∃ q, acc.getLast? = some q := by
        cases h : acc.getLast? with
        | none => rw [List.getLast?_eq_none_iff] at h; rw [h] at ne; simp at ne
        | some q => exact ⟨q, rfl⟩
      have pos : 0 < acc.length := by omega
      have hp : Rs.idx arr ((acc.length : ℤ) - 1) = q := by
        rw [idx_eq _ _ (by rw [asz]; omega)]
        rw [List.getLast?_eq_getElem?] at hq
        obtain ⟨_, hq⟩ := List.getElem?_eq_some_iff.mp hq
        simp only [ha, List.getElem_toArray, show ((acc.length : ℤ) - 1).toNat = acc.length - 1 by omega]
        rw [List.getElem_append_left (by omega)]; exact hq
      have iff' : ∀ o r, X4Lens (x4_code_lengths vs) m acc (x4_rest b) o r ↔ X4Lens (x4_code_lengths vs) m (acc ++ List.replicate (x4_num e + 3) q) (x4_rest b2) o r := by
        intro o r
        rw [iff]
        constructor
        · rintro (⟨h, -⟩ | ⟨p, e', t', -, h0, h, h', h''⟩ | ⟨e, t', h, -⟩ | ⟨e, t', h, -⟩)
          · omega
          · obtain ⟨rfl, rfl⟩ := List.append_inj (u1.symm.trans h) (by omega)
            rw [hq] at h0; cases h0; exact h''
          · omega
          · omega
        · exact fun h => Or.inr (Or.inl ⟨q, e, _, rfl, hq, u1, u2, h⟩)
      rw [hp, show N = ((x4_num e + 3 : ℕ) : ℤ) by rw [hN]; push_cast; rfl, ha]
      refine x4_bindP _ _ (x4_repeat acc m (x4_num e + 3) q lt.le _ ?_ ?_) ?_
      · intro i st h
        split
        · rename_i h'; rw [h] at h'; cases h'
        · exact ⟨_, _, rfl, rfl⟩
      · intro i st x h
        split
        · rfl
        · rename_i h'; exact absurd h (h' _)
      · rintro ⟨o3, a3, k3⟩ (⟨v, y1, y2, y3⟩ | ⟨y1, y2, y3, y4⟩)
        · simp only at y1
          subst y1
          refine ⟨⟨_, rfl, y2⟩, fun o r h => ?_⟩
          have := x4_lens_le ((iff' o r).mp h)
          simp at this; omega
        · simp only at y1 y3 y4
          subst y1
          refine ⟨rfl, Or.inr ⟨acc ++ List.replicate (x4_num e + 3) q, ?_, by simp only; rw [y4]; simp, by simp, by simp; omega, u3, u4, u5.trans c6, iff'⟩⟩
          apply Array.toList_inj.1
          simp only
          rw [y3]; simp
    · rename_i h16
      obtain rfl : sym = 17 := by omega
      have p := x4_pull (α := α) b1 3 c4 c5 (by norm_num)
      simp only [Nat.cast_ofNat] at p
      generalize (Bits.pull (α := α) b1 3).2 = b2 at p ⊢
      generalize (Bits.pull (α := α) b1 3).1 = o2 at p ⊢
      rcases p with ⟨e, r2, u1, u2, v1, v2, u3, u4, u5⟩ | ⟨u1, v1⟩
      swap
      · split
        · cases v1
        refine ⟨⟨_, rfl, rfl⟩, fun o r h => ?_⟩
        rcases (iff o r).mp h with ⟨h, -⟩ | ⟨p, e, t', h, -⟩ | ⟨e, t', -, h, h', -⟩ | ⟨e, t', h, -⟩
        · omega
        · omega
        · rw [h, List.length_append] at u1; omega
        · omega
      split
      swap
      · rename_i h; exact absurd v1 (h _)
      rename_i t
      obtain rfl : t = (x4_num e : ℤ) := Option.some.inj v1
      clear v1
      subst v2
      have n5 := x4_num_lt e
      rw [u2] at n5
      norm_num at n5
      have w5 : (0 : ℤ) ≤ (x4_num e : ℤ) + 3 ∧ (x4_num e : ℤ) + 3 ≤ 2 ^ 64 - 1 := by constructor <;> omega
      have w6 : (0 : ℤ) ≤ (acc.length : ℤ) + ((x4_num e : ℤ) + 3) ∧ (acc.length : ℤ) + ((x4_num e : ℤ) + 3) ≤ 2 ^ 64 - 1 := by constructor <;> omega
      split
      swap
      · rename_i h; exact absurd w5 (x4_unchecked h)
      rename_i N hN
      have hN := x4_checked hN
      rw [← hN] at w6
      split
      swap
      · rename_i h; exact absurd (by unfold Rs.checkedI; rw [if_pos w6]) (h ((acc.length : ℤ) + N))
      rename_i K hK
      obtain rfl : K = (acc.length : ℤ) + N := by unfold Rs.checkedI at hK; rw [if_pos w6] at hK; exact (Option.some.inj hK).symm
      have := fill e _ (x4_num e + 3) (fun o r => ?_) (by omega) b2 rfl u3 u4 u5
      · rw [show (acc.length : ℤ) + N = (acc.length : ℤ) + ((_ : ℕ) : ℤ) by rw [hN]; push_cast; rfl]; exact this
      · rw [iff]
        constructor
        · rintro (⟨h, -⟩ | ⟨p, e, t', h, -⟩ | ⟨e', t', -, h, h', h''⟩ | ⟨e, t', h, -⟩)
          · omega
          · omega
          · obtain ⟨rfl, rfl⟩ := List.append_inj (u1.symm.trans h) (by omega); exact h''
          · omega
        · exact fun h => Or.inr (Or.inr (Or.inl ⟨e, _, rfl, u1, u2, h⟩))
    · rename_i h16
      obtain rfl : sym = 18 := by omega
      have p := x4_pull (α := α) b1 7 c4 c5 (by norm_num)
      simp only [Nat.cast_ofNat] at p
      generalize (Bits.pull (α := α) b1 7).2 = b2 at p ⊢
      generalize (Bits.pull (α := α) b1 7).1 = o2 at p ⊢
      rcases p with ⟨e, r2, u1, u2, v1, v2, u3, u4, u5⟩ | ⟨u1, v1⟩
      swap
      · split
        · cases v1
        refine ⟨⟨_, rfl, rfl⟩, fun o r h => ?_⟩
        rcases (iff o r).mp h with ⟨h, -⟩ | ⟨p, e, t', h, -⟩ | ⟨e, t', h, -⟩ | ⟨e, t', -, h, h', -⟩
        · omega
        · omega
        · omega
        · rw [h, List.length_append] at u1; omega
      split
      swap
      · rename_i h; exact absurd v1 (h _)
      rename_i t
      obtain rfl : t = (x4_num e : ℤ) := Option.some.inj v1
      clear v1
      subst v2
      have n5 := x4_num_lt e
      rw [u2] at n5
      norm_num at n5
      have w5 : (0 : ℤ) ≤ (x4_num e : ℤ) + 11 ∧ (x4_num e : ℤ) + 11 ≤ 2 ^ 64 - 1 := by constructor <;> omega
      have w6 : (0 : ℤ) ≤ (acc.length : ℤ) + ((x4_num e : ℤ) + 11) ∧ (acc.length : ℤ) + ((x4_num e : ℤ) + 11) ≤ 2 ^ 64 - 1 := by constructor <;> omega
      split
      swap
      · rename_i h; exact absurd w5 (x4_unchecked h)
      rename_i N hN
      have hN := x4_checked hN
      rw [← hN] at w6
      split
      swap
      · rename_i h; exact absurd (by unfold Rs.checkedI; rw [if_pos w6]) (h ((acc.length : ℤ) + N))
      rename_i K hK
      obtain rfl : K = (acc.length : ℤ) + N := by unfold Rs.checkedI at hK; rw [if_pos w6] at hK; exact (Option.some.inj hK).symm
      have := fill e _ (x4_num e + 11) (fun o r => ?_) (by omega) b2 rfl u3 u4 u5
      · rw [show (acc.length : ℤ) + N = (acc.length : ℤ) + ((_ : ℕ) : ℤ) by rw [hN]; push_cast; rfl]; exact this
      · rw [iff]
        constructor
        · rintro (⟨h, -⟩ | ⟨p, e, t', h, -⟩ | ⟨e, t', h, -⟩ | ⟨e', t', -, h, h', h''⟩)
          · omega
          · omega
          · omega
          · obtain ⟨rfl, rfl⟩ := List.append_inj (u1.symm.trans h) (by omega); exact h''
        · exact fun h => Or.inr (Or.inr (Or.inr ⟨e, _, rfl, u1, u2, h⟩))
    · rename_i a1 a2 a3
      have : sym ≠ 16 := fun h => a1 (by rw [h]; rfl)
      have : sym ≠ 17 := fun h => a2 (by rw [h]; rfl)
      have : sym ≠ 18 := fun h => a3 (by rw [h]; rfl)
      omega
  have hr0 : x4_rest s = l1 ++ (l2 ++ (l3 ++ x4_rest q3)) := by rw [e1, f1, y1]
  have hdr : ∀ L D r, X4Header L D (x4_rest s) r ↔ ∃ ls, X4Lens (x4_code_lengths vs) m [] (x4_rest q4) ls r ∧ L = ls.take (x4_num l1 + 257) ∧
      D = ls.drop (x4_num l1 + 257) ∧ X4Fits L ∧ X4Fits D := by
    intro L D r
    constructor
    · rintro ⟨a, b, ws, ls, t, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, h⟩
      obtain ⟨rfl, rfl, u3, u4⟩ := front a1 a2 a3 a4 h
      obtain ⟨rfl, rfl⟩ := same u3 a5 u4
      exact ⟨ls, by rw [hm1]; exact a7, a8, a9, a10, a11⟩
    · rintro ⟨ls, u1, u2, u3, u4, u5⟩
      refine ⟨x4_num l1, x4_num l2, vs, ls, _, by omega, by omega, by omega, by omega, h6, fits, by rw [← hm1]; exact u1, u2, u3, u4, u5, ?_⟩
      rw [hr0, h7]
      have w1 := x4_low_num l1
      have w2 := x4_low_num l2
      have w3 := x4_low_num l3
      rw [e2] at w1; rw [f2] at w2; rw [y2] at w3
      rw [w1, w2, show vs.length - 4 = x4_num l3 by omega, w3]
  rintro z (⟨⟨v, z1, z2⟩ | ⟨z1, z2, z3⟩, z4⟩ | ⟨z1, z2, z3, z4, z5, z6, z7⟩)
  · split
    · rename_i v' h; rw [z1] at h; cases h
      exact Or.inl ⟨z2, fun L D r h => by obtain ⟨ls, u, -⟩ := (hdr L D r).mp h; exact z4 _ _ u⟩
    · rename_i h; exact absurd z1 (by rw [h]; simp)
  · split
    · rename_i v' h; rw [z1] at h; cases h
    · rw [if_pos (by rw [z2]; exact z3)]
      exact Or.inl ⟨rfl, fun L D r h => by obtain ⟨ls, u, -⟩ := (hdr L D r).mp h; exact z4 _ _ u⟩
  split
  · rename_i v' h; rw [z1] at h; cases h
  rw [if_neg (by rw [z2, z3]; simp)]
  have hdr' : ∀ L D r, X4Header L D (x4_rest s) r ↔ (r = x4_rest z.2.1 ∧ L = z.2.2.1.toList.take (x4_num l1 + 257) ∧
      D = z.2.2.1.toList.drop (x4_num l1 + 257) ∧ X4Fits L ∧ X4Fits D) := by
    intro L D r
    rw [hdr]
    constructor
    · rintro ⟨ls, u1, u2⟩
      obtain ⟨rfl, rfl⟩ := (z7 _ _).mp u1
      exact ⟨rfl, u2⟩
    · rintro ⟨rfl, u2⟩
      exact ⟨_, (z7 _ _).mpr ⟨rfl, rfl⟩, u2⟩
  have nn : (Rs.slice z.2.2.1 0 N1).toList = z.2.2.1.toList.take (x4_num l1 + 257) := by
    rw [g1]
    simp [Rs.slice, List.extract_eq_take_drop]
    congr 1
  have dd : (Rs.slice z.2.2.1 N1 (Int.ofNat z.2.2.1.size)).toList = z.2.2.1.toList.drop (x4_num l1 + 257) := by
    rw [g1]
    simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop, Int.ofNat_eq_natCast, Int.toNat_natCast]
    rw [show ((x4_num l1 : ℤ) + 257).toNat = x4_num l1 + 257 by omega]
    exact List.take_of_length_le (by simp)
  have s1 : (Rs.slice z.2.2.1 0 N1).size < 2 ^ 16 := by simp only [Rs.slice, Array.size_extract]; omega
  have s2 : (Rs.slice z.2.2.1 N1 (Int.ofNat z.2.2.1.size)).size < 2 ^ 16 := by simp only [Rs.slice, Array.size_extract]; omega
  have pos : ∀ x ∈ z.2.2.1, 0 ≤ x := by
    have lz : X4Lens (x4_code_lengths vs) m [] (x4_rest q4) z.2.2.1.toList (x4_rest z.2.1) := (z7 _ _).mpr ⟨rfl, rfl⟩
    intro x hx
    exact x4_lens_nonneg lz (by simp) x (by simpa using hx)
  have cut : ∀ lo hi : ℤ, ∀ x ∈ Rs.slice z.2.2.1 lo hi, 0 ≤ x := fun lo hi x hx => by
    obtain ⟨i, _, e⟩ := Array.mem_extract_iff_getElem.mp hx
    exact e ▸ pos _ (Array.getElem_mem _)
  split
  swap
  · rename_i h
    refine Or.inl ⟨rfl, fun L D r hh => ?_⟩
    obtain ⟨-, u1, -, u2, -⟩ := (hdr' L D r).mp hh
    obtain ⟨t, u3, -⟩ := x4_construct_some (α := α) _ s1 (by rw [nn, ← u1]; exact u2)
    exact h _ u3
  rename_i lit hl
  split
  swap
  · rename_i h
    refine Or.inl ⟨rfl, fun L D r hh => ?_⟩
    obtain ⟨-, -, u1, -, u2⟩ := (hdr' L D r).mp hh
    obtain ⟨t, u3, -⟩ := x4_construct_some (α := α) _ s2 (by rw [dd, ← u1]; exact u2)
    exact h _ u3
  rename_i dist hd
  have c1 := x4_construct (α := α) _ _ (cut _ _) s1 hl
  have c2 := x4_construct (α := α) _ _ (cut _ _) s2 hd
  have f1' := x4_construct_fits (α := α) _ _ (cut _ _) s1 hl
  have f2' := x4_construct_fits (α := α) _ _ (cut _ _) s2 hd
  rw [nn] at c1 f1'
  rw [dd] at c2 f2'
  refine Or.inr ⟨_, _, lit, dist, rfl, c1, c2, z4, z5, by show z.2.1.data = _; rw [z6, h10, k9, k6, k3], fun L D r => ?_⟩
  rw [hdr']
  constructor
  · rintro ⟨u1, u2, u3, -⟩; exact ⟨u2, u3, u1⟩
  · rintro ⟨rfl, rfl, u1⟩; exact ⟨u1, rfl, rfl, f1', f2'⟩


/-! ## The blocks -/

/-- The lengths of the fixed codes (RFC 1951, section 3.2.6): 8 bits for the symbols 0 to 143, 9 up to 255, 7 up to 279 and 8 up to 287; 5 for
the distances. -/
def x4_fixed : List ℤ := List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8

def x4_fixed_distances : List ℤ := List.replicate 30 5

theorem x4_fixed_length : x4_fixed.length = 288 := by simp only [x4_fixed, List.length_append, List.length_replicate]

theorem x4_fixed_fits : X4Fits x4_fixed ∧ X4Fits x4_fixed_distances := by
  have c1 : ∀ v : ℤ, x4_fixed.count v = (if (8 : ℤ) = v then 144 else 0) + (if (9 : ℤ) = v then 112 else 0) + (if (7 : ℤ) = v then 24 else 0) + (if (8 : ℤ) = v then 8 else 0) := by
    intro v; simp only [x4_fixed, List.count_append, List.count_replicate, beq_iff_eq]
  have c2 : ∀ v : ℤ, x4_fixed_distances.count v = if (5 : ℤ) = v then 30 else 0 := by
    intro v; simp only [x4_fixed_distances, List.count_replicate, beq_iff_eq]
  constructor
  · refine ⟨fun l hl => ?_, fun m h1 h2 => ?_⟩
    · simp only [x4_fixed, List.mem_append, List.mem_replicate] at hl; omega
    · interval_cases m <;> simp only [x4_first, c1] <;> norm_num
  · refine ⟨fun l hl => ?_, fun m h1 h2 => ?_⟩
    · simp only [x4_fixed_distances, List.mem_replicate] at hl; omega
    · interval_cases m <;> simp only [x4_first, c2] <;> norm_num

theorem x4_run_eq {β σ γ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (K : σ → Option γ) (v : Option γ) (P : ℕ → σ → Prop)
    (step : ∀ n a s, l[n]? = some a → P n s → ∃ s', f a s = some (.yield s') ∧ P (n + 1) s') (s : σ) (h : P 0 s)
    (hk : ∀ r, P l.length r → K r = v) : (forIn l s f >>= K) = v := by
  obtain ⟨r, h1, h2⟩ := x4_run l f P step s h
  rw [h1]; exact hk r h2

theorem x4_fixed_pair : ∃ lit dist, fixed_pair (α := α) = some (lit, dist) ∧ X4Canon x4_fixed lit ∧ X4Canon x4_fixed_distances dist := by
  obtain ⟨lit, h1, h2⟩ := x4_construct_some (α := α) x4_fixed.toArray (by rw [List.size_toArray, x4_fixed_length]; norm_num) x4_fixed_fits.1
  obtain ⟨dist, h3, h4⟩ := x4_construct_some (α := α) (Array.replicate (Int.toNat 30) 5) (by simp) (by rw [Array.toList_replicate]; exact x4_fixed_fits.2)
  refine ⟨lit, dist, ?_, h2, by rw [Array.toList_replicate] at h4; exact h4⟩
  unfold fixed_pair
  dsimp only
  rw [← Array.forIn_toList]
  refine x4_run_eq _ _ _ _ (fun n (s : Array ℤ) => s.size = 288 ∧ ∀ k, k < n → s.toList[k]? = x4_fixed[k]?) ?_ _ ⟨by simp, fun k hk => by omega⟩ ?_
  · rintro n a s ha ⟨p1, p2⟩
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    have hn' : n < 288 := by simpa [Rs.rangeI] using hn
    have ha : a = n := by rw [← ha]; simp [Rs.rangeI]
    refine ⟨_, rfl, by simpa [Rs.setIdx] using p1, fun k hk => ?_⟩
    simp only [Rs.setIdx, Array.toList_setIfInBounds, ha, Int.toNat_natCast, List.getElem?_set, Array.length_toList, p1]
    by_cases c : n = k
    · subst c
      rw [if_pos rfl, if_pos hn']
      simp only [x4_fixed, List.getElem?_append, List.getElem?_replicate, List.length_append, List.length_replicate]
      split_ifs <;> first | rfl | omega
    · rw [if_neg c]; exact p2 k (by omega)
  · rintro r ⟨e2, e3⟩
    have e4 : r = x4_fixed.toArray := by
      apply Array.toList_inj.1
      apply List.ext_getElem?
      intro k
      by_cases c : k < 288
      · exact e3 k (by simpa [Rs.rangeI] using c)
      · rw [List.getElem?_eq_none (by simp [e2]; omega), List.getElem?_eq_none (by rw [x4_fixed_length]; omega)]
    rw [e4, h1]
    simp only [Option.bind_eq_bind, Option.bind_some, h3]

theorem x4_text_fun {L D out o o' : List ℤ} {bits r r' : List Bool} (h : X4Text L D out bits o r) (h' : X4Text L D out bits o' r') : o = o' ∧ r = r' := by
  induction h with
  | byte out b c bits o rest h1 h2 h3 ih =>
    rcases (x4_text_iff rfl h2).mp h' with ⟨-, h⟩ | ⟨h, -⟩ | ⟨i, j, e, c', e', b', x, b'', x', t', h, -⟩
    · exact ih h
    · omega
    · omega
  | stop out c rest h1 =>
    rcases (x4_text_iff rfl h1).mp h' with ⟨h, -⟩ | ⟨-, h, h2⟩ | ⟨i, j, e, c', e', b', x, b'', x', t', h, -⟩
    · omega
    · exact ⟨h.symm, h2.symm⟩
    · omega
  | copy out i j c e c' e' b x b' x' bits o rest h1 h2 h3 h4 h5 h6 h7 h8 ih =>
    rcases (x4_text_iff rfl h1).mp h' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨i1, j1, e1, c1, e1', b1, x1, b1', x1', t', g, g0, g1, g2, g3, g4, g5, g6, g7⟩
    · omega
    · omega
    · obtain rfl : i = i1 := by omega
      rw [h2] at g1; cases g1
      obtain ⟨rfl, k0⟩ := List.append_inj g0 (by omega)
      obtain ⟨rfl, rfl, k1⟩ := x4_prefix h4 g3 k0
      rw [h5] at g4; cases g4
      obtain ⟨rfl, rfl⟩ := List.append_inj k1 (by omega)
      exact ih g7

/-- What a block writes after `out` (RFC 1951, sections 3.2.3 to 3.2.7): bytes as they are, from the next byte of the stream on; or symbols with the
fixed codes; or symbols with the codes written at its head. -/
inductive X4Block (out : List ℤ) (bits : List Bool) (o : List ℤ) (rest : List Bool) : Prop
  | stored (pad : List Bool) (d : List ℤ) : pad.length < 8 → rest.length % 8 = 0 → d.length < 65536 → (∀ b ∈ d, 0 ≤ b ∧ b < 256) → o = out ++ d →
      bits = false :: false :: (pad ++ (x4_low 16 d.length ++ (x4_low 16 (65535 - d.length) ++ (x4_stream d ++ rest)))) → X4Block out bits o rest
  | fixed (t : List Bool) : bits = true :: false :: t → X4Text x4_fixed x4_fixed_distances out t o rest → X4Block out bits o rest
  | dynamic (L D : List ℤ) (t t' : List Bool) : bits = false :: true :: t → X4Header L D t t' → X4Text L D out t' o rest → X4Block out bits o rest

/-- The blocks of a stream, up to the one that is marked as the last (RFC 1951, section 3.2.3). -/
inductive X4Deflate : List ℤ → List Bool → List ℤ → List Bool → Prop
  | last (out bits o rest) : X4Block out bits o rest → X4Deflate out (true :: bits) o rest
  | more (out bits m t o rest) : X4Block out bits m t → X4Deflate m t o rest → X4Deflate out (false :: bits) o rest

theorem x4_block_grows {out o : List ℤ} {bits rest : List Bool} (h : X4Block out bits o rest) : ∃ t, o = out ++ t := by
  cases h with
  | stored pad d _ _ _ _ h _ => exact ⟨d, h⟩
  | fixed t _ h => exact x4_text_grows h
  | dynamic L D t t' _ _ h => exact x4_text_grows h

theorem x4_deflate_grows {out o : List ℤ} {bits rest : List Bool} (h : X4Deflate out bits o rest) : ∃ t, o = out ++ t := by
  induction h with
  | last _ _ _ _ h => exact x4_block_grows h
  | more _ _ _ _ _ _ h _ ih =>
    obtain ⟨a, rfl⟩ := x4_block_grows h
    obtain ⟨b, rfl⟩ := ih
    exact ⟨_, List.append_assoc _ _ _⟩

theorem x4_xor (n : ℕ) (h : n < 65536) : Rs.bitXor (n : ℤ) 65535 = ((65535 - n : ℕ) : ℤ) := by
  unfold Rs.bitXor
  rw [Int.toNat_natCast, show (65535 : ℤ).toNat = 65535 from rfl, Int.ofNat_eq_natCast]
  congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, show 65535 - n = 2 ^ 16 - (n + 1) by omega, Nat.testBit_two_pow_sub_succ (by norm_num; omega), show 65535 = 2 ^ 16 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  by_cases c : i < 16
  · simp [c]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (by rw [show 65536 = 2 ^ 16 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [c]

/-! ## Bytes as they are -/

theorem x4_stream_length (l : List ℤ) : (x4_stream l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [x4_stream, List.flatMap_cons, List.length_append, x4_low_length, List.length_cons] at *; omega

theorem x4_stream_append (l r : List ℤ) : x4_stream (l ++ r) = x4_stream l ++ x4_stream r := by simp [x4_stream]

theorem x4_stream_inj : ∀ (l r : List ℤ) (t t' : List Bool), l.length = r.length → (∀ b ∈ l, 0 ≤ b ∧ b < 256) → (∀ b ∈ r, 0 ≤ b ∧ b < 256) →
    x4_stream l ++ t = x4_stream r ++ t' → l = r ∧ t = t' := by
  intro l
  induction l with
  | nil => intro r t t' h _ _ e; rw [List.length_eq_zero_iff.mp h.symm] at e ⊢; exact ⟨rfl, by simpa [x4_stream] using e⟩
  | cons a l ih =>
    intro r t t' h h1 h2 e
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [x4_stream, List.flatMap_cons, List.append_assoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [x4_low_length, x4_low_length])
      have ha := h1 a (by simp)
      have hb := h2 b (by simp)
      have := x4_low_inj (n := 8) (by norm_num; omega) (by norm_num; omega) e1
      obtain ⟨rfl, rfl⟩ := ih r t t' (by simpa using h) (fun v hv => h1 v (by simp [hv])) (fun v hv => h2 v (by simp [hv])) e2
      exact ⟨by rw [show a = b by omega], rfl⟩

theorem x4_rest_length (s : Bits) (ok : X4Ok s) : ((x4_rest s).length : ℤ) = s.bits + 8 * ((s.data.size : ℤ) - s.pos) := by
  have := ok.pos1; have := ok.bits0
  rw [x4_rest, x4_low_length, x4_count]; omega

theorem x4_align (s : Bits) (ok : X4Ok s) (b0 : s.bits < 8) : s.bits = (((x4_rest s).length % 8 : ℕ) : ℤ) := by
  have := x4_rest_length s ok; have := ok.bits0
  omega

theorem x4_ahead_nonneg (l : List ℤ) (h : ∀ b ∈ l, 0 ≤ b) : 0 ≤ x4_ahead l := by
  induction l with
  | nil => exact le_refl _
  | cons b l ih =>
    have := ih fun c hc => h c (by simp [hc])
    have := h b (by simp)
    simp only [x4_ahead, List.foldr_cons] at *; omega

theorem x4_rest_bytes (s : Bits) (ok : X4Ok s) (h : s.bits = 0) : x4_rest s = x4_stream (s.data.toList.drop s.pos.toNat) := by
  have a0 : s.acc = 0 := by have := ok.acc0; have := ok.acc1; rw [h] at this; simp at this; omega
  have p0 := ok.pos0; have p1 := ok.pos1
  unfold x4_rest x4_count x4_left
  rw [h, a0]
  simp only [Int.toNat_zero, pow_zero, zero_add, one_mul]
  have hb : ∀ b ∈ s.data.toList.drop s.pos.toNat, 0 ≤ b ∧ b < 256 := fun b hb => ok.bytes b (by simpa using List.mem_of_mem_drop hb)
  have hl : (8 * ((s.data.size : ℤ) - s.pos)).toNat = 8 * (s.data.toList.drop s.pos.toNat).length := by rw [List.length_drop, Array.length_toList]; omega
  rw [hl]
  generalize s.data.toList.drop s.pos.toNat = l at hb
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hb a (by simp)
    have ih := ih fun b h => hb b (by simp [h])
    have nn : 0 ≤ x4_ahead l := x4_ahead_nonneg l fun b h => (hb b (by simp [h])).1
    rw [List.length_cons, show 8 * (l.length + 1) = 8 + 8 * l.length by ring, x4_low_split, x4_stream, List.flatMap_cons]
    have e : (x4_ahead (a :: l)).toNat = a.toNat + 256 * (x4_ahead l).toNat := by
      have : x4_ahead (a :: l) = a + 256 * x4_ahead l := rfl
      omega
    have low : ∀ (k u v : ℕ), x4_low k (u + 2 ^ k * v) = x4_low k u := by
      intro k
      induction k with
      | zero => intro u v; rfl
      | succ k ih =>
        intro u v
        have e1 : (u + 2 ^ (k + 1) * v) / 2 = u / 2 + 2 ^ k * v := by rw [pow_succ', mul_assoc]; omega
        have e2 : (u + 2 ^ (k + 1) * v) % 2 = u % 2 := by rw [pow_succ', mul_assoc]; omega
        rw [x4_low, x4_low, e1, e2, ih]
    rw [e, show 256 = 2 ^ 8 by norm_num, low, show (a.toNat + 2 ^ 8 * (x4_ahead l).toNat) / 2 ^ 8 = (x4_ahead l).toNat by norm_num; omega, ih]
    rfl

theorem x4_text_le {L D out o : List ℤ} {bits r : List Bool} (h : X4Text L D out bits o r) : r.length ≤ bits.length := by
  induction h with
  | byte _ _ _ _ _ _ _ _ _ ih => rw [List.length_append]; omega
  | stop => rw [List.length_append]; omega
  | copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => simp only [List.length_append]; omega

theorem x4_lens_shrink {C : List ℤ} {n : ℕ} {acc o : List ℤ} {bits r : List Bool} (h : X4Lens C n acc bits o r) : r.length ≤ bits.length := by
  induction h with
  | stop => exact le_refl _
  | one _ _ _ _ _ _ _ _ _ _ ih => rw [List.length_append]; omega
  | again _ _ _ _ _ _ _ _ _ _ _ _ ih => simp only [List.length_append]; omega
  | zeros _ _ _ _ _ _ _ _ _ _ ih => simp only [List.length_append]; omega
  | more _ _ _ _ _ _ _ _ _ _ ih => simp only [List.length_append]; omega

theorem x4_text_ge {L D out o : List ℤ} {bits r : List Bool} (h : X4Text L D out bits o r) (h0 : ∀ b ∈ out, 0 ≤ b) : ∀ b ∈ o, 0 ≤ b := by
  induction h with
  | byte out b _ _ _ _ _ _ _ ih =>
    refine ih fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact h0 x hx
    · rw [List.mem_singleton.mp hx]; positivity
  | stop => exact h0
  | copy out _ _ _ _ _ _ b _ b' _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    refine ih fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact h0 x hx
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      rw [List.getD_eq_getElem?_getD]
      cases h : out[out.length - _ + k % _]? with
      | none => simp
      | some v => exact h0 v (List.mem_of_getElem? h)

theorem x4_deflate_ge {out o : List ℤ} {bits r : List Bool} (h : X4Deflate out bits o r) (h0 : ∀ b ∈ out, 0 ≤ b) : ∀ b ∈ o, 0 ≤ b := by
  have blk : ∀ {out o : List ℤ} {bits r : List Bool}, X4Block out bits o r → (∀ b ∈ out, 0 ≤ b) → ∀ b ∈ o, 0 ≤ b := by
    intro out o bits r h h0
    cases h with
    | stored pad d _ _ _ h1 h2 _ =>
      rw [h2]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h0 x hx
      · exact (h1 x hx).1
    | fixed _ _ h => exact x4_text_ge h h0
    | dynamic _ _ _ _ _ _ h => exact x4_text_ge h h0
  induction h with
  | last _ _ _ _ h => exact blk h h0
  | more _ _ _ _ _ _ h _ ih => exact ih (blk h h0)

theorem x4_header_le {L D : List ℤ} {bits r : List Bool} (h : X4Header L D bits r) : r.length ≤ bits.length := by
  obtain ⟨a, b, vs, ls, u, _, _, _, _, _, _, k, _, _, _, _, e⟩ := h
  have := x4_lens_shrink k
  rw [e]; simp only [List.length_append]; omega

theorem x4_block_le {out o : List ℤ} {bits r : List Bool} (h : X4Block out bits o r) : r.length ≤ bits.length := by
  cases h with
  | stored pad d _ _ _ _ _ h => rw [h]; simp only [List.length_append, List.length_cons]; omega
  | fixed t h g => rw [h]; have := x4_text_le g; simp only [List.length_cons]; omega
  | dynamic L D t t' h g g' =>
    rw [h]
    have := x4_text_le g'
    have := x4_header_le g
    simp only [List.length_cons]; omega

/-- What the loop over the blocks has to give. -/
def X4Whole (data : Array ℤ) (acc : List ℤ) (q : Bits) (z : Option (Array ℤ × ℤ)) : Prop :=
  (∀ out used, z = some (out, used) → ∃ q', used = q'.pos ∧ X4Ok q' ∧ q'.bits < 8 ∧ q'.data = data ∧ X4Deflate acc (x4_rest q) out.toList (x4_rest q')) ∧
    ∀ o r, X4Deflate acc (x4_rest q) o r → o.length ≤ 33554432 → ∃ o' q', o'.toList = o ∧ x4_rest q' = r ∧ X4Ok q' ∧ q'.bits < 8 ∧ q'.data = data ∧ z = some (o', q'.pos)

theorem x4_ok (x n : ℤ) (h : 0 ≤ x ∧ x ≤ n) : (if 0 ≤ x ∧ x ≤ n then Except.ok x else Except.error () : Except Unit ℤ).toOption = some x := by
  rw [if_pos h]; rfl

/-- What one round over the blocks has to give. -/
def X4Round (data : Array ℤ) (q : Bits) (acc : List ℤ) (w : Option (ForInStep (Option (Array ℤ × ℤ) × Bits × Array ℤ))) : Prop :=
  (∀ t, w = some t →
      (∃ o q' z bits, t = .done (some (o, q'.pos), z) ∧ X4Ok q' ∧ q'.bits < 8 ∧ q'.data = data ∧ x4_rest q = true :: bits ∧ X4Block acc bits o.toList (x4_rest q')) ∨
      (∃ o q' bits, t = .yield (none, q', o) ∧ X4Ok q' ∧ q'.bits < 8 ∧ q'.data = data ∧ x4_rest q = false :: bits ∧ X4Block acc bits o.toList (x4_rest q'))) ∧
    ∀ b bits o r, x4_rest q = b :: bits → X4Block acc bits o r → o.length ≤ 33554432 → ∃ o' q', o'.toList = o ∧ x4_rest q' = r ∧ X4Ok q' ∧ q'.bits < 8 ∧ q'.data = data ∧
        ((b = true ∧ ∃ z, w = some (.done (some (o', q'.pos), z))) ∨ (b = false ∧ w = some (.yield (none, q', o'))))

theorem x4_round_none {data : Array ℤ} {q : Bits} {acc : List ℤ} (h : ∀ b bits o r, x4_rest q = b :: bits → X4Block acc bits o r → ¬ o.length ≤ 33554432) :
    X4Round data q acc none :=
  ⟨fun _ h => (by cases h), fun b bits o r h1 h2 h3 => absurd h3 (h b bits o r h1 h2)⟩

theorem x4_round_some {data : Array ℤ} {q q' : Bits} {acc : List ℤ} {o' : Array ℤ} {b : Bool} {bits : List Bool} (h0 : x4_rest q = b :: bits)
    (h1 : X4Block acc bits o'.toList (x4_rest q')) (ok : X4Ok q') (b0 : q'.bits < 8) (hd : q'.data = data)
    (h2 : ∀ o r, X4Block acc bits o r → o.length ≤ 33554432 → o = o'.toList ∧ r = x4_rest q') (z) (w : Option (ForInStep (Option (Array ℤ × ℤ) × Bits × Array ℤ)))
    (hw : w = if ((b.toNat : ℕ) : ℤ) = 1 then some (.done (some (o', q'.pos), z)) else some (.yield (none, q', o'))) : X4Round data q acc w := by
  constructor
  · intro t ht
    cases b
    · rw [if_neg (by simp)] at hw
      rw [hw] at ht; cases ht
      exact Or.inr ⟨o', q', bits, rfl, ok, b0, hd, h0, h1⟩
    · rw [if_pos (by simp)] at hw
      rw [hw] at ht; cases ht
      exact Or.inl ⟨o', q', z, bits, rfl, ok, b0, hd, h0, h1⟩
  · intro b1 bits1 o r e1 e2 e3
    rw [h0] at e1
    cases e1
    obtain ⟨rfl, rfl⟩ := h2 o r e2 e3
    refine ⟨o', q', rfl, rfl, ok, b0, hd, ?_⟩
    cases b
    · rw [if_neg (by simp)] at hw; exact Or.inr ⟨rfl, hw⟩
    · rw [if_pos (by simp)] at hw; exact Or.inl ⟨rfl, z, hw⟩

theorem x4_some_bind {β γ : Type} (a : β) (k : β → Option γ) : (some a >>= k) = k a := rfl

/-- The loop over the blocks, from what one round does. -/
theorem x4_blocks_loop (data : Array ℤ) (f : ℕ → Option (Array ℤ × ℤ) × Bits × Array ℤ → Option (ForInStep (Option (Array ℤ × ℤ) × Bits × Array ℤ)))
    (K : Option (Array ℤ × ℤ) × Bits × Array ℤ → Option (Array ℤ × ℤ)) (hK : ∀ v z, K (some v, z) = some v)
    (round : ∀ a st, X4Ok st.2.1 → st.2.1.bits < 8 → st.2.1.data = data → (x4_rest st.2.1).length < 1000000 → X4Round data st.2.1 st.2.2.toList (f a st)) :
    ∀ (l : List ℕ) (q : Bits) (acc : Array ℤ), X4Ok q → q.bits < 8 → q.data = data → (x4_rest q).length < l.length → (x4_rest q).length < 1000000 →
      X4Whole data acc.toList q (forIn l (none, q, acc) f >>= K) := by
  intro l
  induction l with
  | nil => intro q acc _ _ _ h; simp at h
  | cons a l ih =>
    intro q acc ok b0 hd hl small
    obtain ⟨sound, complete⟩ := round a (none, q, acc) ok b0 hd small
    constructor
    · intro out used h
      rw [List.forIn_cons] at h
      obtain ⟨w, h1, h2⟩ := x4_bo h
      obtain ⟨t, h3, h4⟩ := x4_bo h1
      rcases sound t h3 with ⟨o, q', z, bits, rfl, g1, g2, g3, g4, g5⟩ | ⟨o, q', bits, rfl, g1, g2, g3, g4, g5⟩
      · cases h4
        rw [hK] at h2
        cases h2
        exact ⟨q', rfl, g1, g2, g3, by rw [show x4_rest q = _ from g4]; exact .last _ _ _ _ g5⟩
      · have le := x4_block_le g5
        have e : (x4_rest q).length = bits.length + 1 := by rw [show x4_rest q = _ from g4]; rfl
        have := (ih q' o g1 g2 g3 (by simp only [List.length_cons] at hl; omega) (by omega)).1 out used (by
          have h4 : forIn l (none, q', o) f = some w := h4
          rw [h4]; exact h2)
        obtain ⟨q'', k1, k2, k3, k4, k5⟩ := this
        exact ⟨q'', k1, k2, k3, k4, by rw [show x4_rest q = _ from g4]; exact .more _ _ _ _ _ _ g5 k5⟩
    · intro o r h ho
      generalize hB : x4_rest q = B at h
      cases h with
      | last _ bits _ _ h =>
        obtain ⟨o', q', g1, g2, g3, g4, g5, ⟨-, z, g6⟩ | ⟨g6, -⟩⟩ := complete true bits o r hB h ho
        · exact ⟨o', q', g1, g2, g3, g4, g5, by rw [List.forIn_cons, g6]; exact hK _ _⟩
        · cases g6
      | more _ bits m t _ _ h h' =>
        obtain ⟨w, rfl⟩ := x4_deflate_grows h'
        obtain ⟨o', q', g1, g2, g3, g4, g5, ⟨g6, -⟩ | ⟨-, g6⟩⟩ := complete false bits m t hB h (by rw [List.length_append] at ho; omega)
        · cases g6
        · have le := x4_block_le h
          rw [hB] at hl small
          simp only [List.length_cons] at hl small
          have := (ih q' o' g3 g4 g5 (by rw [g2]; omega) (by rw [g2]; omega)).2 (m ++ w) r (by rw [g1, g2]; exact h') ho
          obtain ⟨o'', q'', k1, k2, k3, k4, k5, k6⟩ := this
          exact ⟨o'', q'', k1, k2, k3, k4, k5, by rw [List.forIn_cons, g6]; exact k6⟩

/-- After the bits that end a byte, a block of bytes as they are is its length, the length with its bits turned, and the bytes. -/
theorem x4_stored_front {acc o : List ℤ} {r pad : List Bool} {q1 q2 q3 : Bits} (w1 : x4_rest q1 = false :: false :: x4_rest q2) (hp : x4_rest q2 = pad ++ x4_rest q3)
    (hl : pad.length = (x4_rest q2).length % 8) (h : X4Block acc (x4_rest q1) o r) :
    ∃ d : List ℤ, d.length < 65536 ∧ (∀ b ∈ d, 0 ≤ b ∧ b < 256) ∧ o = acc ++ d ∧ r.length % 8 = 0 ∧
      x4_rest q3 = x4_low 16 d.length ++ (x4_low 16 (65535 - d.length) ++ (x4_stream d ++ r)) := by
  cases h with
  | fixed _ e => rw [e] at w1; cases w1
  | dynamic _ _ _ _ e => rw [e] at w1; cases w1
  | stored pad' d h1 h2 h3 h4 h5 e =>
    rw [e] at w1
    have w1 := (List.cons.inj (List.cons.inj w1).2).2
    refine ⟨d, h3, h4, h5, h2, ?_⟩
    rw [hp] at w1 hl
    have g := congrArg List.length w1
    simp only [List.length_append, x4_low_length, x4_stream_length] at g hl
    exact (List.append_inj w1 (by omega)).2.symm

theorem x4_inflate (data : Array ℤ) (bytes : ∀ b ∈ data, 0 ≤ b ∧ b < 256) (small : data.size < 125000) :
    (∀ out used, inflate_blocks (α := α) data = some (out, used) → ∃ rest, X4Deflate [] (x4_stream data.toList) out.toList rest ∧ used = data.size - (rest.length / 8 : ℕ)) ∧
    ∀ o rest, X4Deflate [] (x4_stream data.toList) o rest → o.length ≤ 33554432 → inflate_blocks (α := α) data = some (o.toArray, (data.size : ℤ) - (rest.length / 8 : ℕ)) := by
  obtain ⟨lit, dist, fx, cl, cd⟩ := x4_fixed_pair (α := α)
  have new := x4_new_ok (α := α) data bytes
  have r0 : x4_rest (Bits.new (α := α) data) = x4_stream data.toList := by rw [x4_rest_bytes _ new rfl]; simp [Bits.new]
  have pos : ∀ q : Bits, X4Ok q → q.bits < 8 → q.data = data → q.pos = data.size - (((x4_rest q).length / 8 : ℕ) : ℤ) := by
    intro q ok b0 hd
    have h1 := x4_rest_length q ok; have h2 := ok.bits0
    rw [hd] at h1; omega
  suffices X4Whole data [] (Bits.new (α := α) data) (inflate_blocks (α := α) data) by
    obtain ⟨h1, h2⟩ := this
    rw [r0] at h1 h2
    constructor
    · intro out used h
      obtain ⟨q', k1, k2, k3, k4, k5⟩ := h1 out used h
      exact ⟨_, k5, by rw [k1]; exact pos q' k2 k3 k4⟩
    · intro o r h ho
      obtain ⟨o', q', rfl, k1, k2, k3, k4, k5⟩ := h2 o r h ho
      rw [k5, pos q' k2 k3 k4, k1]
  unfold inflate_blocks
  rw [fx, x4_some_bind]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine x4_blocks_loop data _ _ ?_ ?_ (List.range' [:Rs.loopFuel].start [:Rs.loopFuel].size [:Rs.loopFuel].step) (Bits.new (α := α) data) #[] new (by simp [Bits.new]) rfl
    (by rw [r0, x4_stream_length, List.length_range', Array.length_toList]; simp only [Std.Legacy.Range.size, Rs.loopFuel]; omega)
    (by rw [r0, x4_stream_length, Array.length_toList]; omega)
  · intro v z
    rfl
  · intro a st ok b0 hd hm
    generalize st.2.1 = q at *
    generalize st.2.2 = acc at *
    have p := x4_pull (α := α) q 1 ok b0 (by norm_num)
    simp only [Nat.cast_one] at p
    generalize (Bits.pull (α := α) q 1).2 = q1 at p ⊢
    generalize (Bits.pull (α := α) q 1).1 = o1 at p ⊢
    rcases p with ⟨l, r, u1, u2, v1, v2, u3, u4, u5⟩ | ⟨u1, v1⟩
    swap
    · split
      · cases v1
      · refine x4_round_none fun b bits o r h _ => ?_
        rw [h] at u1; simp at u1
    split
    swap
    · rename_i h; exact absurd v1 (h _)
    rename_i last
    obtain ⟨b, rfl⟩ : ∃ b, l = [b] := by
      match l, u2 with
      | [b], _ => exact ⟨b, rfl⟩
    obtain rfl : last = ((b.toNat : ℕ) : ℤ) := by have := Option.some.inj v1; simpa [x4_num] using this
    subst v2
    clear v1 u2
    have u1 : x4_rest q = b :: x4_rest q1 := u1
    rw [hd] at u5
    have p := x4_pull (α := α) q1 2 u3 u4 (by norm_num)
    simp only [Nat.cast_ofNat] at p
    generalize (Bits.pull (α := α) q1 2).2 = q2 at p ⊢
    generalize (Bits.pull (α := α) q1 2).1 = o2 at p ⊢
    have front : ∀ {b1 bits o r}, x4_rest q = b1 :: bits → X4Block acc.toList bits o r → X4Block acc.toList (x4_rest q1) o r := by
      intro b1 bits o r h1 h2
      rw [u1] at h1; cases h1; exact h2
    rcases p with ⟨l, r, w1, w2, v1, v2, w3, w4, w5⟩ | ⟨w1, v1⟩
    swap
    · split
      · cases v1
      · refine x4_round_none fun b bits o r h h' => ?_
        cases front h h' with
        | stored _ _ _ _ _ _ _ e => rw [e] at w1; simp at w1
        | fixed _ e => rw [e] at w1; simp at w1
        | dynamic _ _ _ _ e => rw [e] at w1; simp at w1
    split
    swap
    · rename_i h; exact absurd v1 (h _)
    rename_i kind
    obtain ⟨k0, k1, rfl⟩ : ∃ k0 k1, l = [k0, k1] := by
      match l, w2 with
      | [k0, k1], _ => exact ⟨k0, k1, rfl⟩
    obtain rfl : kind = ((x4_num [k0, k1] : ℕ) : ℤ) := Option.some.inj v1
    subst v2
    clear v1 w2
    have w1 : x4_rest q1 = k0 :: k1 :: x4_rest q2 := w1
    rw [u5] at w5
    cases k0 <;> cases k1
    · split
      swap
      · rename_i h; simp [x4_num] at h
      swap
      · rename_i h; simp [x4_num] at h
      swap
      · rename_i h _ _; exact absurd rfl h
      have al := x4_align q2 w3 w4
      have tm : Int.tmod q2.bits 8 = (((x4_rest q2).length % 8 : ℕ) : ℤ) := by rw [al, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
      rw [tm]
      by_cases left : (((x4_rest q2).length % 8 : ℕ) : ℤ) ≠ 0
      · rw [if_pos left]
        have p := x4_pull (α := α) q2 ((x4_rest q2).length % 8) w3 w4 (by omega)
        generalize (Bits.pull (α := α) q2 (((x4_rest q2).length % 8 : ℕ) : ℤ)).2 = q3 at p ⊢
        generalize (Bits.pull (α := α) q2 (((x4_rest q2).length % 8 : ℕ) : ℤ)).1 = o3 at p ⊢
        rcases p with ⟨pad, r, p1, p2, v1, v2, p3, p4, p5⟩ | ⟨p1, v1⟩
        swap
        · omega
        split
        swap
        · rename_i h; exact absurd v1 (h _)
        subst v2
        clear v1
        rw [w5] at p5
        have sf := fun {o r} h => x4_stored_front (acc := acc.toList) (o := o) (r := r) w1 p1 p2 h
        have b3 : q3.bits = 0 := by
          have := x4_align q3 p3 p4
          have g := congrArg List.length p1
          rw [List.length_append] at g; omega
        have p := x4_pull (α := α) q3 16 p3 p4 (by norm_num)
        simp only [Nat.cast_ofNat] at p
        generalize (Bits.pull (α := α) q3 16).2 = q4 at p ⊢
        generalize (Bits.pull (α := α) q3 16).1 = o4 at p ⊢
        rcases p with ⟨n1, r, y1, y2, v1, v2, y3, y4, y5⟩ | ⟨y1, v1⟩
        swap
        · split
          · cases v1
          · refine x4_round_none fun b bits o r e1 e2 e3 => ?_
            obtain ⟨d, _, _, _, _, k⟩ := sf (front e1 e2)
            rw [k] at y1; simp only [List.length_append, x4_low_length] at y1; omega
        split
        swap
        · rename_i h; exact absurd v1 (h _)
        rename_i t1
        obtain rfl : t1 = (x4_num n1 : ℤ) := Option.some.inj v1
        subst v2
        clear v1
        have p := x4_pull (α := α) q4 16 y3 y4 (by norm_num)
        simp only [Nat.cast_ofNat] at p
        generalize (Bits.pull (α := α) q4 16).2 = q5 at p ⊢
        generalize (Bits.pull (α := α) q4 16).1 = o5 at p ⊢
        rcases p with ⟨n2, r, z1, z2, v1, v2, z3, z4, z5⟩ | ⟨z1, v1⟩
        swap
        · split
          · cases v1
          · refine x4_round_none fun b bits o r e1 e2 e3 => ?_
            obtain ⟨d, k0, _, _, _, k⟩ := sf (front e1 e2)
            obtain ⟨-, k⟩ := x4_low_front (y1.symm.trans k) y2 (by norm_num; omega)
            rw [k] at z1; simp only [List.length_append, x4_low_length] at z1; omega
        split
        swap
        · rename_i h; exact absurd v1 (h _)
        rename_i t2
        obtain rfl : t2 = (x4_num n2 : ℤ) := Option.some.inj v1
        subst v2
        clear v1
        have sf' : ∀ {o r}, X4Block acc.toList (x4_rest q1) o r → ∃ d : List ℤ, x4_num n1 = d.length ∧ x4_num n2 = 65535 - d.length ∧ (∀ b ∈ d, 0 ≤ b ∧ b < 256) ∧ o = acc.toList ++ d ∧
            r.length % 8 = 0 ∧ x4_rest q5 = x4_stream d ++ r := by
          intro o r h
          obtain ⟨d, k0, k1, k2, k3, k⟩ := sf h
          obtain ⟨k4, k⟩ := x4_low_front (y1.symm.trans k) y2 (by norm_num; omega)
          obtain ⟨k5, k⟩ := x4_low_front (z1.symm.trans k) z2 (by norm_num; omega)
          exact ⟨d, k4.symm, k5.symm, k1, k2, k3, k⟩
        have lt1 := x4_num_lt n1
        rw [y2] at lt1
        norm_num at lt1
        rw [x4_xor _ lt1]
        have b5 : q5.bits = 0 := by
          have := x4_align q5 z3 z4
          have g := congrArg List.length p1
          rw [y1, z1] at g; simp only [List.length_append] at g; omega
        have hd5 : q5.data = data := by rw [z5, y5, p5]
        by_cases turned : ((65535 - x4_num n1 : ℕ) : ℤ) ≠ (x4_num n2 : ℤ)
        · rw [if_pos turned]
          refine x4_round_none fun b bits o r e1 e2 e3 => ?_
          obtain ⟨d, k0, k1, _⟩ := sf' (front e1 e2)
          rw [k0, k1] at turned; exact absurd rfl turned
        rw [if_neg turned, x4_ok _ _ (by constructor <;> omega), x4_some_bind]
        have g0 := z3.pos0
        have g1 := z3.pos1
        rw [hd5] at g1
        rw [show Rs.checkedI 0 (2 ^ 64 - 1) (q5.pos + (x4_num n1 : ℤ)) = some (q5.pos + (x4_num n1 : ℤ)) by unfold Rs.checkedI; rw [if_pos (by constructor <;> omega)], x4_some_bind]
        have r5 := x4_rest_bytes q5 z3 b5
        rw [hd5] at r5
        by_cases room : q5.pos ≤ q5.pos + (x4_num n1 : ℤ) ∧ q5.pos + (x4_num n1 : ℤ) ≤ Int.ofNat data.size
        swap
        · rw [if_neg room]
          refine x4_round_none fun b bits o r e1 e2 e3 => ?_
          obtain ⟨d, k0, k1, k2, k3, k4, k5⟩ := sf' (front e1 e2)
          have k6 := congrArg List.length (r5.symm.trans k5)
          rw [x4_stream_length, List.length_append, x4_stream_length, List.length_drop, Array.length_toList] at k6
          simp only [Int.ofNat_eq_natCast] at room
          omega
        rw [if_pos room, x4_some_bind]
        simp only [Int.ofNat_eq_natCast] at room
        have sl : (Rs.slice data q5.pos (q5.pos + (x4_num n1 : ℤ))).toList = (data.toList.drop q5.pos.toNat).take (x4_num n1) := by
          simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop]
          congr 1; omega
        have ok6 : X4Ok ({ data := q5.data, pos := q5.pos + (x4_num n1 : ℤ), acc := 0, bits := 0 } : Bits) :=
          ⟨by simp only; omega, by simp only; rw [hd5]; omega, le_refl _, le_refl _, by simp, by simp only; rw [hd5]; exact bytes⟩
        have r6 := x4_rest_bytes _ ok6 rfl
        simp only [hd5] at r6
        have cut : data.toList.drop q5.pos.toNat = (data.toList.drop q5.pos.toNat).take (x4_num n1) ++ data.toList.drop (q5.pos + (x4_num n1 : ℤ)).toNat := by
          rw [show (q5.pos + (x4_num n1 : ℤ)).toNat = q5.pos.toNat + x4_num n1 by omega, ← List.drop_drop, List.take_append_drop]
        have dl : ((data.toList.drop q5.pos.toNat).take (x4_num n1)).length = x4_num n1 := by
          rw [List.length_take, List.length_drop, Array.length_toList]; omega
        have r5' : x4_rest q5 = x4_stream ((data.toList.drop q5.pos.toNat).take (x4_num n1)) ++ x4_rest { data := q5.data, pos := q5.pos + (x4_num n1 : ℤ), acc := 0, bits := 0 } := by
          rw [r5, hd5, r6, ← x4_stream_append, ← cut]
        have db : ∀ b ∈ (data.toList.drop q5.pos.toNat).take (x4_num n1), 0 ≤ b ∧ b < 256 := fun b hb => bytes b (by simpa using List.mem_of_mem_drop (List.mem_of_mem_take hb))
        refine x4_round_some (o' := acc ++ Rs.slice data q5.pos (q5.pos + (x4_num n1 : ℤ))) u1 (.stored pad ((data.toList.drop q5.pos.toNat).take (x4_num n1)) (by omega) ?_ (by rw [dl]; exact lt1) db (by rw [Array.toList_append, sl]) ?_) ok6 (by simp) hd5 ?_ ({ data := q5.data, pos := q5.pos + (x4_num n1 : ℤ), acc := 0, bits := 0 }, acc ++ Rs.slice data q5.pos (q5.pos + (x4_num n1 : ℤ))) _ ?_
        · rw [hd5, r6, x4_stream_length]; omega
        · rw [w1, p1, y1, z1, r5', dl]
          have h1 := x4_low_num n1
          have h2 := x4_low_num n2
          rw [y2] at h1; rw [z2] at h2
          rw [h1, show 65535 - x4_num n1 = x4_num n2 by omega, h2]
        · intro o r h _
          obtain ⟨d, k0, k1, k2, k3, k4, k5⟩ := sf' h
          obtain ⟨k6, k7⟩ := x4_stream_inj _ _ _ _ (by rw [dl]; exact k0) db k2 (r5'.symm.trans k5)
          exact ⟨by rw [k3, Array.toList_append, sl, k6], k7.symm⟩
        · rfl
      · rw [if_neg left]
        have p1 : x4_rest q2 = [] ++ x4_rest q2 := rfl
        have p2 : ([] : List Bool).length = (x4_rest q2).length % 8 := by simp; omega
        generalize ([] : List Bool) = pad at p1 p2
        have p3 := w3
        have p4 := w4
        have p5 := w5
        have ex : ∃ q3 : Bits, q3 = q2 := ⟨_, rfl⟩
        obtain ⟨q3, hq⟩ := ex
        rw [← hq] at p3 p4 p5 ⊢
        rw [show x4_rest q2 = pad ++ x4_rest q2 ↔ x4_rest q2 = pad ++ x4_rest q3 by rw [hq]] at p1
        clear hq
        have sf := fun {o r} h => x4_stored_front (acc := acc.toList) (o := o) (r := r) w1 p1 p2 h
        have b3 : q3.bits = 0 := by
          have := x4_align q3 p3 p4
          have g := congrArg List.length p1
          rw [List.length_append] at g; omega
        have p := x4_pull (α := α) q3 16 p3 p4 (by norm_num)
        simp only [Nat.cast_ofNat] at p
        generalize (Bits.pull (α := α) q3 16).2 = q4 at p ⊢
        generalize (Bits.pull (α := α) q3 16).1 = o4 at p ⊢
        rcases p with ⟨n1, r, y1, y2, v1, v2, y3, y4, y5⟩ | ⟨y1, v1⟩
        swap
        · split
          · cases v1
          · refine x4_round_none fun b bits o r e1 e2 e3 => ?_
            obtain ⟨d, _, _, _, _, k⟩ := sf (front e1 e2)
            rw [k] at y1; simp only [List.length_append, x4_low_length] at y1; omega
        split
        swap
        · rename_i h; exact absurd v1 (h _)
        rename_i t1
        obtain rfl : t1 = (x4_num n1 : ℤ) := Option.some.inj v1
        subst v2
        clear v1
        have p := x4_pull (α := α) q4 16 y3 y4 (by norm_num)
        simp only [Nat.cast_ofNat] at p
        generalize (Bits.pull (α := α) q4 16).2 = q5 at p ⊢
        generalize (Bits.pull (α := α) q4 16).1 = o5 at p ⊢
        rcases p with ⟨n2, r, z1, z2, v1, v2, z3, z4, z5⟩ | ⟨z1, v1⟩
        swap
        · split
          · cases v1
          · refine x4_round_none fun b bits o r e1 e2 e3 => ?_
            obtain ⟨d, k0, _, _, _, k⟩ := sf (front e1 e2)
            obtain ⟨-, k⟩ := x4_low_front (y1.symm.trans k) y2 (by norm_num; omega)
            rw [k] at z1; simp only [List.length_append, x4_low_length] at z1; omega
        split
        swap
        · rename_i h; exact absurd v1 (h _)
        rename_i t2
        obtain rfl : t2 = (x4_num n2 : ℤ) := Option.some.inj v1
        subst v2
        clear v1
        have sf' : ∀ {o r}, X4Block acc.toList (x4_rest q1) o r → ∃ d : List ℤ, x4_num n1 = d.length ∧ x4_num n2 = 65535 - d.length ∧ (∀ b ∈ d, 0 ≤ b ∧ b < 256) ∧ o = acc.toList ++ d ∧
            r.length % 8 = 0 ∧ x4_rest q5 = x4_stream d ++ r := by
          intro o r h
          obtain ⟨d, k0, k1, k2, k3, k⟩ := sf h
          obtain ⟨k4, k⟩ := x4_low_front (y1.symm.trans k) y2 (by norm_num; omega)
          obtain ⟨k5, k⟩ := x4_low_front (z1.symm.trans k) z2 (by norm_num; omega)
          exact ⟨d, k4.symm, k5.symm, k1, k2, k3, k⟩
        have lt1 := x4_num_lt n1
        rw [y2] at lt1
        norm_num at lt1
        rw [x4_xor _ lt1]
        have b5 : q5.bits = 0 := by
          have := x4_align q5 z3 z4
          have g := congrArg List.length p1
          rw [y1, z1] at g; simp only [List.length_append] at g; omega
        have hd5 : q5.data = data := by rw [z5, y5, p5]
        by_cases turned : ((65535 - x4_num n1 : ℕ) : ℤ) ≠ (x4_num n2 : ℤ)
        · rw [if_pos turned]
          refine x4_round_none fun b bits o r e1 e2 e3 => ?_
          obtain ⟨d, k0, k1, _⟩ := sf' (front e1 e2)
          rw [k0, k1] at turned; exact absurd rfl turned
        rw [if_neg turned, x4_ok _ _ (by constructor <;> omega), x4_some_bind]
        have g0 := z3.pos0
        have g1 := z3.pos1
        rw [hd5] at g1
        rw [show Rs.checkedI 0 (2 ^ 64 - 1) (q5.pos + (x4_num n1 : ℤ)) = some (q5.pos + (x4_num n1 : ℤ)) by unfold Rs.checkedI; rw [if_pos (by constructor <;> omega)], x4_some_bind]
        have r5 := x4_rest_bytes q5 z3 b5
        rw [hd5] at r5
        by_cases room : q5.pos ≤ q5.pos + (x4_num n1 : ℤ) ∧ q5.pos + (x4_num n1 : ℤ) ≤ Int.ofNat data.size
        swap
        · rw [if_neg room]
          refine x4_round_none fun b bits o r e1 e2 e3 => ?_
          obtain ⟨d, k0, k1, k2, k3, k4, k5⟩ := sf' (front e1 e2)
          have k6 := congrArg List.length (r5.symm.trans k5)
          rw [x4_stream_length, List.length_append, x4_stream_length, List.length_drop, Array.length_toList] at k6
          simp only [Int.ofNat_eq_natCast] at room
          omega
        rw [if_pos room, x4_some_bind]
        simp only [Int.ofNat_eq_natCast] at room
        have sl : (Rs.slice data q5.pos (q5.pos + (x4_num n1 : ℤ))).toList = (data.toList.drop q5.pos.toNat).take (x4_num n1) := by
          simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop]
          congr 1; omega
        have ok6 : X4Ok ({ data := q5.data, pos := q5.pos + (x4_num n1 : ℤ), acc := 0, bits := 0 } : Bits) :=
          ⟨by simp only; omega, by simp only; rw [hd5]; omega, le_refl _, le_refl _, by simp, by simp only; rw [hd5]; exact bytes⟩
        have r6 := x4_rest_bytes _ ok6 rfl
        simp only [hd5] at r6
        have cut : data.toList.drop q5.pos.toNat = (data.toList.drop q5.pos.toNat).take (x4_num n1) ++ data.toList.drop (q5.pos + (x4_num n1 : ℤ)).toNat := by
          rw [show (q5.pos + (x4_num n1 : ℤ)).toNat = q5.pos.toNat + x4_num n1 by omega, ← List.drop_drop, List.take_append_drop]
        have dl : ((data.toList.drop q5.pos.toNat).take (x4_num n1)).length = x4_num n1 := by
          rw [List.length_take, List.length_drop, Array.length_toList]; omega
        have r5' : x4_rest q5 = x4_stream ((data.toList.drop q5.pos.toNat).take (x4_num n1)) ++ x4_rest { data := q5.data, pos := q5.pos + (x4_num n1 : ℤ), acc := 0, bits := 0 } := by
          rw [r5, hd5, r6, ← x4_stream_append, ← cut]
        have db : ∀ b ∈ (data.toList.drop q5.pos.toNat).take (x4_num n1), 0 ≤ b ∧ b < 256 := fun b hb => bytes b (by simpa using List.mem_of_mem_drop (List.mem_of_mem_take hb))
        refine x4_round_some (o' := acc ++ Rs.slice data q5.pos (q5.pos + (x4_num n1 : ℤ))) u1 (.stored pad ((data.toList.drop q5.pos.toNat).take (x4_num n1)) (by omega) ?_ (by rw [dl]; exact lt1) db (by rw [Array.toList_append, sl]) ?_) ok6 (by simp) hd5 ?_ ({ data := q5.data, pos := q5.pos + (x4_num n1 : ℤ), acc := 0, bits := 0 }, acc ++ Rs.slice data q5.pos (q5.pos + (x4_num n1 : ℤ))) _ ?_
        · rw [hd5, r6, x4_stream_length]; omega
        · rw [w1, p1, y1, z1, r5', dl]
          have h1 := x4_low_num n1
          have h2 := x4_low_num n2
          rw [y2] at h1; rw [z2] at h2
          rw [h1, show 65535 - x4_num n1 = x4_num n2 by omega, h2]
        · intro o r h _
          obtain ⟨d, k0, k1, k2, k3, k4, k5⟩ := sf' h
          obtain ⟨k6, k7⟩ := x4_stream_inj _ _ _ _ (by rw [dl]; exact k0) db k2 (r5'.symm.trans k5)
          exact ⟨by rw [k3, Array.toList_append, sl, k6], k7.symm⟩
        · rfl
    · split
      · rename_i h; simp [x4_num] at h
      · rename_i h; simp [x4_num] at h
      swap
      · rename_i h; exact absurd rfl h
      have dyn := x4_dynamic (α := α) q2 w3 w4
      unfold X4Heads at dyn
      have none' : (∀ L D r, ¬ X4Header L D (x4_rest q2) r) → X4Round data q acc.toList none := fun h => x4_round_none fun b bits o r e1 e2 => by
        cases front e1 e2 with
        | stored _ _ _ _ _ _ _ e => rw [e] at w1; cases w1
        | fixed _ e => rw [e] at w1; cases w1
        | dynamic L D t t' e g _ => rw [e] at w1; cases w1; exact absurd g (h _ _ _)
      generalize (dynamic_pair (α := α) q2).2 = q3 at dyn ⊢
      generalize (dynamic_pair (α := α) q2).1 = o3 at dyn ⊢
      rcases dyn with ⟨d1, d2⟩ | ⟨L, D, lit, dist, d1, d2, d3, d4, d5, d6, d7⟩
      · split
        · cases d1
        · exact none' d2
      split
      swap
      · rename_i h; exact absurd d1 (h _)
      rename_i pr
      obtain rfl : pr = (lit, dist) := Option.some.inj d1
      clear d1
      dsimp only
      have hdr := (d7 L D _).mpr ⟨rfl, rfl, rfl⟩
      obtain ⟨c1, c2⟩ := x4_codes (α := α) q3 L D lit dist acc d4 d5 d2 d3
      have le1 : (x4_rest q3).length < 1000000 := by
        have := x4_header_le hdr
        rw [u1, w1] at hm; simp only [List.length_cons] at hm; omega
      have uniq : ∀ o r, X4Block acc.toList (x4_rest q1) o r → X4Text L D acc.toList (x4_rest q3) o r := by
        intro o r h
        cases h with
        | stored _ _ _ _ _ _ _ e => rw [e] at w1; cases w1
        | fixed _ e => rw [e] at w1; cases w1
        | dynamic L' D' t t' e g h =>
          rw [e] at w1; cases w1
          obtain ⟨rfl, rfl, rfl⟩ := (d7 _ _ _).mp g
          exact h
      generalize inflate_codes (α := α) q3 lit dist acc = w at c1 c2 ⊢
      obtain ⟨w1', q4, acc'⟩ := w
      cases w1' with
      | none =>
        refine x4_round_none fun b bits o r e1 e2 e3 => ?_
        obtain ⟨_, _, h, _⟩ := c2 o r (uniq o r (front e1 e2)) e3 le1
        cases h
      | some x =>
        obtain ⟨j1, j2, j3, j4⟩ := c1 q4 acc' rfl
        refine x4_round_some u1 (.dynamic L D _ _ w1 hdr j1) j2 j3 (by rw [j4, d6, w5]) (fun o r h _ => x4_text_fun (uniq o r h) j1) (q4, acc') _ ?_
        rfl
    · split
      · rename_i h; simp [x4_num] at h
      swap
      · rename_i h; simp [x4_num] at h
      swap
      · rename_i h _; exact absurd rfl h
      obtain ⟨c1, c2⟩ := x4_codes (α := α) q2 _ _ lit dist acc w3 w4 cl cd
      have le1 : (x4_rest q2).length < 1000000 := by
        rw [u1, w1] at hm; simp only [List.length_cons] at hm; omega
      have uniq : ∀ o r, X4Block acc.toList (x4_rest q1) o r → X4Text x4_fixed x4_fixed_distances acc.toList (x4_rest q2) o r := by
        intro o r h
        cases h with
        | stored _ _ _ _ _ _ _ e => rw [e] at w1; cases w1
        | fixed _ e h => rw [e] at w1; cases w1; exact h
        | dynamic L' D' t t' e g h => rw [e] at w1; cases w1
      generalize inflate_codes (α := α) q2 lit dist acc = w at c1 c2 ⊢
      obtain ⟨w1', q4, acc'⟩ := w
      cases w1' with
      | none =>
        refine x4_round_none fun b bits o r e1 e2 e3 => ?_
        obtain ⟨_, _, h, _⟩ := c2 o r (uniq o r (front e1 e2)) e3 le1
        cases h
      | some x =>
        obtain ⟨j1, j2, j3, j4⟩ := c1 q4 acc' rfl
        refine x4_round_some u1 (.fixed _ w1 j1) j2 j3 (by rw [j4, w5]) (fun o r h _ => x4_text_fun (uniq o r h) j1) (q4, acc') _ ?_
        rfl
    · split
      · rename_i h; simp [x4_num] at h
      · rename_i h; simp [x4_num] at h
      · rename_i h; simp [x4_num] at h
      · refine x4_round_none fun b bits o r h h' => ?_
        cases front h h' with
        | stored _ _ _ _ _ _ _ e => rw [e] at w1; cases w1
        | fixed _ e => rw [e] at w1; cases w1
        | dynamic _ _ _ _ e => rw [e] at w1; cases w1

/-! ## The container of zlib -/

/-- Every byte counted once for itself and once for each byte after it. -/
def x4_tails : List ℤ → ℤ
  | [] => 0
  | a :: l => (l.length + 1) * a + x4_tails l

/-- The checksum of RFC 1950, section 8.2: one plus the sum of the bytes, and the sum of these sums, both modulo 65521. -/
theorem x4_adler32 (data : Array ℤ) (h : ∀ b ∈ data, 0 ≤ b) :
    adler32 (α := α) data =
      (data.size + x4_tails data.toList) % 65521 * 65536 + (1 + data.toList.sum) % 65521 := by
  have loop : ∀ (l : List ℤ) (x y : ℤ), (∀ b ∈ l, 0 ≤ b) →
      l.foldl (fun (s : ℤ × ℤ) b => (Int.tmod (s.1 + b) 65521, Int.tmod (s.2 + Int.tmod (s.1 + b) 65521) 65521))
          (x % 65521, y % 65521) =
        ((x + l.sum) % 65521, (y + l.length * x + x4_tails l) % 65521) := by
    intro l
    induction l with
    | nil => intro x y _; simp [x4_tails]
    | cons a l ih =>
      intro x y hb
      have ha := hb a List.mem_cons_self
      have e1 : Int.tmod (x % 65521 + a) 65521 = (x + a) % 65521 := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
      have e2 : Int.tmod (y % 65521 + (x + a) % 65521) 65521 = (y + (x + a)) % 65521 := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
      rw [List.foldl_cons]
      simp only [e1, e2]
      rw [ih _ _ fun b m => hb b (List.mem_cons_of_mem _ m)]
      simp only [x4_tails, List.sum_cons, List.length_cons]
      push_cast
      congr 2 <;> ring
  have go := loop data.toList 1 0 fun b m => h b (Array.mem_toList_iff.mp m)
  unfold adler32
  simp only [Id.run, ← Array.forIn_toList]
  rw [List.forIn_pure_yield_eq_foldl]
  have e : ((1 : ℤ), (0 : ℤ)) = (1 % 65521, 0 % 65521) := rfl
  simp only [e, go, id_pure, id_bind, Array.length_toList, mul_one, zero_add]
  rfl

/-- The checksum of RFC 1950, section 8.2. -/
def x4_adler (l : List ℤ) : ℤ := (l.length + x4_tails l) % 65521 * 65536 + (1 + l.sum) % 65521

theorem x4_deflate_bytes {out o : List ℤ} {bits r : List Bool} (h : X4Deflate out bits o r) : r.length ≤ bits.length := by
  induction h with
  | last _ _ _ _ h => have := x4_block_le h; simp only [List.length_cons]; omega
  | more _ _ _ _ _ _ h _ ih => have := x4_block_le h; simp only [List.length_cons]; omega

theorem x4_slice4 (data : Array ℤ) (k : ℕ) (h : k + 4 ≤ data.size) :
    Rs.leInt #[Rs.idx (Rs.slice data (k : ℤ) ((k : ℤ) + 4)) 0, Rs.idx (Rs.slice data (k : ℤ) ((k : ℤ) + 4)) 1, Rs.idx (Rs.slice data (k : ℤ) ((k : ℤ) + 4)) 2,
      Rs.idx (Rs.slice data (k : ℤ) ((k : ℤ) + 4)) 3].reverse = ((data.toList.drop k).take 4).foldl (fun a b => 256 * a + b) 0 := by
  have e : (Rs.slice data (k : ℤ) ((k : ℤ) + 4)).toList = (data.toList.drop k).take 4 := by
    simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop]
    congr 1; omega
  have l4 : ((data.toList.drop k).take 4).length = 4 := by rw [List.length_take, List.length_drop, Array.length_toList]; omega
  generalize (data.toList.drop k).take 4 = l at e l4 ⊢
  generalize Rs.slice data (k : ℤ) ((k : ℤ) + 4) = a at e ⊢
  match l, l4 with
  | [w, x, y, z], _ =>
    obtain rfl : a = #[w, x, y, z] := Array.toList_inj.1 e
    simp [Rs.leInt, Rs.idx]
    ring

/-- `zlib_decode` accepts a file exactly when it is a zlib stream (RFC 1950): two first bytes that make a multiple of 31, name deflate and ask for
no dictionary; blocks of RFC 1951 that write the answer; and right after them, from the next whole byte on, the checksum of the answer, its
heaviest byte first. For files under 125 000 bytes and answers of at most 32 MiB. -/
theorem x4_zlib_iff (data out : Array ℤ) (bytes : ∀ b ∈ data, 0 ≤ b ∧ b < 256) (small : data.size < 125000) (ho : out.size ≤ 33554432) (h6 : 6 ≤ data.size) :
    zlib_decode (α := α) data = some out ↔
      (data[0] * (256 : ℤ) + data[1]) % 31 = 0 ∧ data[0] % 16 = 8 ∧ Rs.bitAnd data[1] 32 = 0 ∧
        ∃ rest, X4Deflate [] (x4_stream (data.toList.drop 2)) out.toList rest ∧ 4 ≤ rest.length / 8 ∧
          ((data.toList.drop (data.size - rest.length / 8)).take 4).foldl (fun a b => 256 * a + b) 0 = x4_adler out.toList := by
  have b0 := bytes data[0] (Array.getElem_mem _)
  have b1 := bytes data[1] (Array.getElem_mem _)
  have e0 : Rs.idx data 0 = data[0] := idx_eq data 0 (by simp; omega)
  have e1 : Rs.idx data 1 = data[1] := idx_eq data 1 (by simp; omega)
  have low := x4_bitAnd_pow data[0] 4 b0.1
  norm_num at low
  have sl : (Rs.slice data 2 (Int.ofNat data.size)).toList = data.toList.drop 2 := by
    simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop, Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact List.take_of_length_le (by simp)
  have ss : (Rs.slice data 2 (Int.ofNat data.size)).size = data.size - 2 := by rw [← Array.length_toList, sl]; simp
  have sb : ∀ b ∈ Rs.slice data 2 (Int.ofNat data.size), 0 ≤ b ∧ b < 256 := fun b hb => by
    obtain ⟨i, _, e⟩ := Array.mem_extract_iff_getElem.mp hb
    exact e ▸ bytes _ (Array.getElem_mem _)
  obtain ⟨i1, i2⟩ := x4_inflate (α := α) _ sb (by rw [ss]; omega)
  rw [sl, ss] at i1 i2
  unfold zlib_decode
  dsimp only
  rw [e0, e1, low, Int.tmod_eq_emod_of_nonneg (by omega), if_neg (by simp only [Int.ofNat_eq_natCast]; omega)]
  by_cases head : ((data[0] * (256 : ℤ) + data[1]) % 31 ≠ 0 ∨ data[0] % 16 ≠ 8) ∨ Rs.bitAnd data[1] 32 ≠ 0
  · rw [if_pos head]
    refine iff_of_false (fun h => by cases h) ?_
    rintro ⟨h1, h2, h3, -⟩
    tauto
  rw [if_neg head]
  push Not at head
  obtain ⟨⟨h1, h2⟩, h3⟩ := head
  simp only [h1, h2, h3, true_and]
  have fin : ∀ (o : Array ℤ) (n : ℕ), n ≤ data.size - 2 → (∀ b ∈ o, 0 ≤ b) → (do
      let t'2 ← Rs.checkedI 0 (2 ^ 64 - 1) (((data.size - 2 : ℕ) : ℤ) - (n : ℤ) + 2)
      let t'3 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'2 + 4)
      let t'4 ← if t'2 ≤ t'3 ∧ t'3 ≤ Int.ofNat data.size then some (Rs.slice data t'2 t'3) else none
      if (decide (Rs.leInt #[Rs.idx t'4 0, Rs.idx t'4 1, Rs.idx t'4 2, Rs.idx t'4 3].reverse = adler32 (α := α) o)) = true then some o else none) =
      if 4 ≤ n ∧ ((data.toList.drop (data.size - n)).take 4).foldl (fun a b => 256 * a + b) 0 = x4_adler o.toList then some o else none := by
    intro o n hn nn
    have p : ((data.size - 2 : ℕ) : ℤ) - (n : ℤ) + 2 = ((data.size - n : ℕ) : ℤ) := by omega
    rw [p]
    have q1 : Rs.checkedI 0 (2 ^ 64 - 1) ((data.size - n : ℕ) : ℤ) = some ((data.size - n : ℕ) : ℤ) := by unfold Rs.checkedI; rw [if_pos (by constructor <;> omega)]
    have q2 : Rs.checkedI 0 (2 ^ 64 - 1) (((data.size - n : ℕ) : ℤ) + 4) = some (((data.size - n : ℕ) : ℤ) + 4) := by unfold Rs.checkedI; rw [if_pos (by constructor <;> omega)]
    rw [q1, x4_some_bind, q2, x4_some_bind]
    by_cases c : 4 ≤ n
    · rw [if_pos (by simp only [Int.ofNat_eq_natCast]; constructor <;> omega), x4_some_bind]
      dsimp only
      rw [x4_slice4 _ _ (by omega), x4_adler32 _ nn]
      simp only [c, true_and, decide_eq_true_eq, x4_adler, Array.length_toList]
    · rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega), if_neg (by omega)]; rfl
  have res : ∀ {o r}, X4Deflate [] (x4_stream (data.toList.drop 2)) o r → r.length / 8 ≤ data.size - 2 := by
    intro o r h
    have := x4_deflate_bytes h
    have dl : data.toList.length = data.size := Array.length_toList
    rw [x4_stream_length, List.length_drop] at this; omega
  constructor
  · intro h
    obtain ⟨⟨o, used⟩, h4, h5⟩ := x4_bo h
    obtain ⟨rest, h6, rfl⟩ := i1 _ _ h4
    refine ⟨rest, ?_⟩
    have h5 := (fin o _ (res h6) (fun b hb => (x4_deflate_ge h6 (by simp) b (by simpa using hb)))).symm.trans h5
    split_ifs at h5 with c
    cases h5
    exact ⟨h6, c⟩
  · rintro ⟨rest, h6, h7⟩
    have h4 := i2 _ _ h6 (by rw [Array.length_toList]; exact ho)
    rw [Array.toArray_toList] at h4
    rw [h4, x4_some_bind]
    refine (fin out _ (res h6) (fun b hb => (x4_deflate_ge h6 (by simp) b (by simpa using hb)))).trans ?_
    rw [if_pos h7]

theorem x4_low_mod (k v : ℕ) : x4_low k v = x4_low k (v % 2 ^ k) := by
  have h : ∀ u, x4_low k u = x4_low k (x4_num (x4_low k u)) := fun u => by
    have := x4_low_num (x4_low k u)
    rw [x4_low_length] at this; exact this.symm
  rw [h v, x4_num_low]

/-- Four bytes that write a number, the heaviest first. -/
def x4_four (n : ℕ) : List ℤ := [((n / 256 ^ 3 % 256 : ℕ) : ℤ), ((n / 256 ^ 2 % 256 : ℕ) : ℤ), ((n / 256 % 256 : ℕ) : ℤ), ((n % 256 : ℕ) : ℤ)]

/-- The zlib file that holds some bytes as they are, in one block. -/
def x4_plain (d : List ℤ) : List ℤ :=
  [120, 1, 1, ((d.length % 256 : ℕ) : ℤ), ((d.length / 256 : ℕ) : ℤ), (((65535 - d.length) % 256 : ℕ) : ℤ), (((65535 - d.length) / 256 : ℕ) : ℤ)] ++ d ++
    x4_four (x4_adler d).toNat

/-- Every text of up to 65535 bytes has a zlib file, and `zlib_decode` gives it back: the plain writing, that any encoder may use. -/
theorem x4_zlib_plain (d : List ℤ) (bytes : ∀ b ∈ d, 0 ≤ b ∧ b < 256) (small : d.length ≤ 65535) : zlib_decode (α := α) (x4_plain d).toArray = some d.toArray := by
  have a0 : 0 ≤ x4_adler d ∧ x4_adler d < 2 ^ 32 := by unfold x4_adler; norm_num; constructor <;> omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le a0.1
  have n1 : n < 2 ^ 32 := by have := a0.2; rw [hn] at this; exact_mod_cast this
  have four : ∀ b ∈ x4_four n, 0 ≤ b ∧ b < 256 := by
    intro b hb
    simp only [x4_four, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> constructor <;> omega
  have hl : (x4_plain d).length = d.length + 11 := by simp [x4_plain, x4_four]
  rw [x4_zlib_iff _ _ ?_ (by rw [List.size_toArray, hl]; omega) (by rw [List.size_toArray]; omega) (by rw [List.size_toArray, hl]; omega)]
  · refine ⟨by simp [x4_plain], by simp [x4_plain], by simp only [x4_plain, List.cons_append, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]; rfl,
      x4_stream (x4_four n), ?_, by rw [x4_stream_length]; simp [x4_four], ?_⟩
    · have two : ∀ m : ℕ, x4_low 16 m = x4_low 8 (m % 256) ++ x4_low 8 (m / 256) := fun m => by
        rw [show 16 = 8 + 8 from rfl, x4_low_split, x4_low_mod 8 m]; norm_num
      have e : x4_stream ((x4_plain d).toArray.toList.drop 2) =
          true :: (false :: false :: ([false, false, false, false, false] ++ (x4_low 16 d.length ++ (x4_low 16 (65535 - d.length) ++ (x4_stream d ++ x4_stream (x4_four n)))))) := by
        rw [two, two, x4_plain, hn, Int.toNat_natCast]
        simp only [x4_stream, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.flatMap_cons, List.flatMap_append, Int.toNat_natCast, List.append_assoc]
        rfl
      rw [e]
      exact .last _ _ _ _ (.stored _ d (by simp) (by rw [x4_stream_length]; omega) (by omega) bytes rfl rfl)
    · have k : (x4_plain d).toArray.size - (x4_stream (x4_four n)).length / 8 = d.length + 7 := by
        rw [x4_stream_length, List.size_toArray, hl]; simp [x4_four]
      rw [k]
      have : ((x4_plain d).toArray.toList.drop (d.length + 7)).take 4 = x4_four n := by
        rw [x4_plain, hn, Int.toNat_natCast]
        rw [List.drop_append, List.drop_of_length_le (by simp)]
        simp [x4_four]
      rw [this]
      show _ = x4_adler d
      rw [hn]
      simp only [x4_four, List.foldl]
      norm_num at n1 ⊢
      omega
  · intro b hb
    have hb : b ∈ x4_plain d := by simpa using hb
    rw [x4_plain, hn, Int.toNat_natCast] at hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
      · exact bytes b hb
    · exact four b hb

/-! ## A zlib file cut short -/

theorem x4_text_more {L D : List ℤ} {out o : List ℤ} {bits rest : List Bool} (h : X4Text L D out bits o rest) (x : List Bool) : X4Text L D out (bits ++ x) o (rest ++ x) := by
  induction h with
  | byte _ _ _ _ _ _ a b _ ih => rw [List.append_assoc]; exact .byte _ _ _ _ _ _ a b ih
  | stop _ _ _ a => rw [List.append_assoc]; exact .stop _ _ _ a
  | copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f g _ ih => simp only [List.append_assoc]; exact .copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f g ih

theorem x4_lens_more {C : List ℤ} {n : ℕ} {acc o : List ℤ} {bits rest : List Bool} (h : X4Lens C n acc bits o rest) (x : List Bool) : X4Lens C n acc (bits ++ x) o (rest ++ x) := by
  induction h with
  | stop _ _ a => exact .stop _ _ a
  | one _ _ _ _ _ _ a b c _ ih => rw [List.append_assoc]; exact .one _ _ _ _ _ _ a b c ih
  | again _ _ _ _ _ _ _ a b c d _ ih => simp only [List.append_assoc]; exact .again _ _ _ _ _ _ _ a b c d ih
  | zeros _ _ _ _ _ _ a b c _ ih => simp only [List.append_assoc]; exact .zeros _ _ _ _ _ _ a b c ih
  | more _ _ _ _ _ _ a b c _ ih => simp only [List.append_assoc]; exact .more _ _ _ _ _ _ a b c ih

theorem x4_block_more {out o : List ℤ} {bits rest : List Bool} (h : X4Block out bits o rest) (x : List Bool) (hx : x.length % 8 = 0) : X4Block out (bits ++ x) o (rest ++ x) := by
  cases h with
  | stored pad d a b c e f g => exact .stored pad d a (by rw [List.length_append]; omega) c e f (by rw [g]; simp only [List.cons_append, List.append_assoc])
  | fixed t a b => exact .fixed (t ++ x) (by rw [a]; rfl) (x4_text_more b x)
  | dynamic L D t t' a b c =>
    refine .dynamic L D (t ++ x) (t' ++ x) (by rw [a]; rfl) ?_ (x4_text_more c x)
    obtain ⟨p, q, vs, ls, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := b
    exact ⟨p, q, vs, ls, u ++ x, h1, h2, h3, h4, h5, h6, x4_lens_more h7 x, h8, h9, h10, h11, by rw [h12]; simp only [List.append_assoc]⟩

theorem x4_deflate_more {out o : List ℤ} {bits rest : List Bool} (h : X4Deflate out bits o rest) (x : List Bool) (hx : x.length % 8 = 0) : X4Deflate out (bits ++ x) o (rest ++ x) := by
  induction h with
  | last _ _ _ _ a => exact .last _ _ _ _ (x4_block_more a x hx)
  | more _ _ _ _ _ _ a _ ih => exact .more _ _ _ _ _ _ (x4_block_more a x hx) ih

theorem x4_text_short {L D : List ℤ} {out o : List ℤ} {bits rest : List Bool} (h : X4Text L D out bits o rest) : rest.length ≤ bits.length := by
  induction h <;> (try simp only [List.length_append]) <;> omega

theorem x4_lens_short {C : List ℤ} {n : ℕ} {acc o : List ℤ} {bits rest : List Bool} (h : X4Lens C n acc bits o rest) : rest.length ≤ bits.length := by
  induction h <;> (try simp only [List.length_append]) <;> omega

theorem x4_block_short {out o : List ℤ} {bits rest : List Bool} (h : X4Block out bits o rest) : rest.length ≤ bits.length := by
  cases h with
  | stored pad d _ _ _ _ _ g => rw [g]; simp only [List.length_cons, List.length_append]; omega
  | fixed t a b => rw [a]; have := x4_text_short b; simp only [List.length_cons]; omega
  | dynamic L D t t' a b c =>
    obtain ⟨p, q, vs, ls, u, _, _, _, _, _, _, h7, _, _, _, _, h12⟩ := b
    have := x4_text_short c
    have := x4_lens_short h7
    rw [a, h12]; simp only [List.length_cons, List.length_append]; omega

theorem x4_deflate_short {out o : List ℤ} {bits rest : List Bool} (h : X4Deflate out bits o rest) : rest.length ≤ bits.length := by
  induction h with
  | last _ _ _ _ a => have := x4_block_short a; simp only [List.length_cons]; omega
  | more _ _ _ _ _ _ a _ ih => have := x4_block_short a; simp only [List.length_cons]; omega

/-- A zlib file cut anywhere is refused, or gives the bytes that the whole gives (what follows the checksum is not looked at). -/
theorem x4_zlib_cut (file : Array ℤ) (n : ℕ) (out : Array ℤ) (bytes : ∀ b ∈ file, 0 ≤ b ∧ b < 256) (small : file.size < 125000) (ho : out.size ≤ 33554432)
    (h6 : 6 ≤ (file.extract 0 n).size) (h : zlib_decode (α := α) (file.extract 0 n) = some out) : zlib_decode (α := α) file = some out := by
  obtain ⟨p, hp⟩ : ∃ p, p = file.extract 0 n := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = file.extract n file.size := ⟨_, rfl⟩
  have e : file = p ++ t := by
    rw [hp, ht]; apply Array.ext'; simp [List.extract_eq_take_drop]
  rw [← hp] at h h6
  subst e
  have sz : (p ++ t).size = p.size + t.size := Array.size_append
  rw [x4_zlib_iff p out (fun b hb => bytes b (Array.mem_append_left _ hb)) (by omega) ho h6] at h
  rw [x4_zlib_iff _ out bytes small ho (by omega)]
  obtain ⟨a, b, c, rest, d, r, s⟩ := h
  have lp : p.toList.length = p.size := Array.length_toList
  have g0 : (p ++ t)[0] = p[0] := Array.getElem_append_left (by omega)
  have g1 : (p ++ t)[1] = p[1] := Array.getElem_append_left (by omega)
  have xl : (x4_stream t.toList).length = 8 * t.size := by rw [x4_stream_length, Array.length_toList]
  have rl : rest.length ≤ 8 * (p.size - 2) := by
    have := x4_deflate_short d
    rw [x4_stream_length, List.length_drop, lp] at this; omega
  rw [g0, g1]
  refine ⟨a, b, c, rest ++ x4_stream t.toList, ?_, by rw [List.length_append, xl]; omega, ?_⟩
  · rw [Array.toList_append, List.drop_append_of_le_length (by omega), show x4_stream (p.toList.drop 2 ++ t.toList) = x4_stream (p.toList.drop 2) ++ x4_stream t.toList by simp [x4_stream]]
    exact x4_deflate_more d _ (by rw [xl]; omega)
  · rw [← s, List.length_append, xl, sz, show p.size + t.size - (rest.length + 8 * t.size) / 8 = p.size - rest.length / 8 by omega, Array.toList_append,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

end ProjModel.X4Inflate
