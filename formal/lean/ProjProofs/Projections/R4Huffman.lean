import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.inflate

/-! # `inflate::construct`: the order of the symbols -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R4Huffman

open Gen.projections.models.inflate LotC

variable {α : Type} [Num α]

theorem r4_pre {β σ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (P : ℕ → σ → Prop)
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

theorem r4_bo {β γ : Type} {x : Option β} {k : β → Option γ} {r : γ} (hx : (x >>= k) = some r) : ∃ a, x = some a ∧ k a = some r :=
  Option.bind_eq_some_iff.1 hx

theorem r4_go {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hx : x = none) :
    ¬ c ∧ y = some r := by
  split at h
  · rw [hx] at h; cases h
  · exact ⟨‹_›, h⟩

/-- How many codes are shorter than `l`, those of length 0 (no code) left out. -/
def below (L : List ℤ) (l : ℤ) : ℕ := L.countP fun x => decide (0 < x ∧ x < l)

theorem below_one (L : List ℤ) : below L 1 = 0 := by
  unfold below; rw [List.countP_eq_zero]; intro a _; simp; omega

theorem below_succ (L : List ℤ) (l : ℤ) (h : 0 < l) : below L (l + 1) = below L l + L.count l := by
  unfold below
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    by_cases h1 : a = l
    · subst h1; simp [h]; omega
    · have : (0 < a ∧ a < l + 1) ↔ (0 < a ∧ a < l) := by omega
      simp only [this, beq_iff_eq, h1, ite_false]; omega

theorem below_mono (L : List ℤ) {l k : ℤ} (h : l ≤ k) : below L l ≤ below L k := by
  unfold below
  refine List.countP_mono_left fun x _ hx => ?_
  simp only [decide_eq_true_eq] at hx ⊢; omega

theorem count_take_lt (L : List ℤ) (n : ℕ) (h : n < L.length) : (L.take n).count L[n] < L.count L[n] := by
  have h1 : (L.take (n + 1)).count L[n] = (L.take n).count L[n] + 1 := by
    rw [List.take_succ_eq_append_getElem h, List.count_append]; simp
  have h2 := (List.take_sublist (n + 1) L).count_le L[n]
  omega

/-- Where the code `s` is put. -/
def place (L : List ℤ) (s : ℕ) (l : ℤ) : ℕ := below L l + (L.take s).count l

theorem place_ne (L : List ℤ) (s n : ℕ) (hs : s < n) (hn : n < L.length) (h1 : 0 < L[s]) (h2 : 0 < L[n]) :
    place L s L[s] ≠ place L n L[n] := by
  unfold place
  have a1 := count_take_lt L s (by omega)
  have a2 := count_take_lt L n hn
  rcases lt_trichotomy L[s] L[n] with h | h | h
  · have := below_mono L (show L[s] + 1 ≤ L[n] by omega)
    rw [below_succ L _ h1] at this; omega
  · rw [h] at a1 ⊢
    have h3 : (L.take (s + 1)).count L[n] = (L.take s).count L[n] + 1 := by
      rw [List.take_succ_eq_append_getElem (by omega), List.count_append, h]; simp
    have h4 := (List.take_sublist_take_left (l := L) (show s + 1 ≤ n by omega)).count_le L[n]
    omega
  · have := below_mono L (show L[n] + 1 ≤ L[s] by omega)
    rw [below_succ L _ h2] at this; omega

/-- The order of the symbols in the table of a Huffman code, as RFC 1951 (3.2.2) wants it: the shorter codes first, and among
the codes of one length, the smaller symbols first. The symbol `s` is at the place that many symbols come before it. -/
theorem r4_construct_order (lengths : Array ℤ) (h : Huff) (h0 : ∀ l ∈ lengths, 0 ≤ l) (e : construct (α := α) lengths = some h)
    (s : ℕ) (hs : s < lengths.toList.length) (hl : lengths.toList[s] ≠ 0) :
    h.symbol[place lengths.toList s lengths.toList[s]]? = some (s : ℤ) := by
  obtain ⟨L⟩ := lengths
  replace h0 : ∀ l ∈ L, 0 ≤ l := by simpa using h0
  dsimp only at hs hl ⊢
  unfold construct at e
  obtain ⟨⟨o, count⟩, l1, e⟩ := r4_bo e
  rw [← Array.forIn_toList] at l1
  have k1 := r4_pre L _ (fun n (s : Option Huff × Array ℤ) => s.1 = none ∧ s.2.size = 16 ∧ (∀ l ∈ L.take n, l ≤ 15) ∧
      ∀ l : ℕ, l ≤ 15 → Rs.idx s.2 l = (L.take n).count (l : ℤ)) (by
    rintro n a ⟨o, c⟩ t ha ⟨p1, p2, p3, p4⟩ e
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨q1, e⟩ := r4_go e rfl
    obtain ⟨v, q2, e⟩ := r4_bo e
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
    exact absurd (List.count_eq_length.mp c' _ (List.getElem_mem hs)).symm hl
  clear e
  obtain ⟨⟨o, left⟩, l2, e⟩ := r4_bo e'
  rw [← Array.forIn_toList] at l2
  clear e'
  have k5 := r4_pre _ _ (fun n (s : Option Huff × ℤ) => s.1 = none) (by
    rintro n a ⟨o, w⟩ t ha p1 e
    obtain ⟨q1, e⟩ := r4_go e rfl
    cases e
    exact ⟨_, rfl, rfl⟩) (none, _) _ rfl l2
  simp only at k5
  subst k5
  clear l2
  obtain ⟨offs, l4, e'⟩ := r4_bo e
  rw [← Array.forIn_toList] at l4
  clear e
  have k6 := r4_pre _ _ (fun n (s : Array ℤ) => s.size = 16 ∧ ∀ l : ℕ, 1 ≤ l → l ≤ n + 1 → l ≤ 15 → Rs.idx s l = below L l) (by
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
      rw [ite_eq_left k, q3, q1, q2, ← k, q3, below_succ L _ (by omega)]
      push_cast; ring
    · rw [ite_eq_right k]
      exact p2 l l1 (by omega) l3) _ _ ⟨by simp [MAX_BITS], fun l l1 l2 l3 => by
        have : l = 1 := by omega
        subst this
        rw [show ((1 : ℕ) : ℤ) = 1 from rfl, below_one]; simp [MAX_BITS, Rs.idx]⟩ l4
  clear l4
  have k7 : ∀ l : ℕ, 1 ≤ l → l ≤ 15 → Rs.idx offs l = below L l := fun l l1 l2 => k6.2 l l1 (by simp [Rs.rangeI, MAX_BITS]; omega) l2
  replace k6 := k6.1
  obtain ⟨⟨offs', symbol⟩, l3, e⟩ := r4_bo e'
  rw [← Array.forIn_toList, Array.toList_mapIdx] at l3
  clear e'
  cases e
  have k8 := r4_pre _ _ (fun n (s : Array ℤ × Array ℤ) => s.1.size = 16 ∧ (∀ l : ℕ, 1 ≤ l → l ≤ 15 → Rs.idx s.1 l = place L n l) ∧
      ∀ i (hi : i < L.length), i < n → L[i] ≠ 0 → s.2[place L i L[i]]? = some (i : ℤ)) (by
    rintro n ⟨i, a⟩ ⟨c, d⟩ t ha ⟨p1, p2, p3⟩ e
    rw [List.getElem?_mapIdx] at ha
    obtain ⟨a', ha, hb⟩ := Option.map_eq_some_iff.1 ha
    cases hb
    obtain ⟨hn, ha⟩ := List.getElem?_eq_some_iff.1 ha
    have a0 := h0 a (by rw [← ha]; exact List.getElem_mem hn)
    have a1 := k3 a (by rw [← ha]; exact List.getElem_mem hn)
    have tk : ∀ l : ℤ, place L (n + 1) l = place L n l + if a = l then 1 else 0 := by
      intro l
      unfold place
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
      obtain ⟨v, q1, e⟩ := r4_bo e
      obtain ⟨w, q2, e⟩ := r4_bo e
      cases e
      have hv : v = n := by
        split_ifs at q1
        · exact (Option.some.inj q1).symm
        · cases q1
      have q3 : Rs.idx c a = place L n a := by
        have := p2 a.toNat (by omega) (by omega)
        rwa [Int.toNat_of_nonneg a0] at this
      have q4 : place L n a < d.size := by
        obtain ⟨h, _⟩ := Array.getElem?_eq_some_iff.1 (show d[(Rs.idx c a).toNat]? = some w from q2)
        rw [q3] at h; simpa using h
      refine ⟨_, rfl, by simpa [Rs.setIdx] using p1, fun l l1 l2 => ?_, fun i hi i1 i2 => ?_⟩
      · rw [idx_setIdx _ _ _ _ a0 (by omega) (by omega), tk]
        by_cases k : a = l
        · rw [ite_eq_left k, ite_eq_left k, q3, k]; push_cast; rfl
        · rw [ite_eq_right k, ite_eq_right k]; exact p2 l l1 l2
      · show (Rs.setIdx d (Rs.idx c a) v)[place L i L[i]]? = _
        unfold Rs.setIdx
        rw [q3, Int.toNat_natCast, Array.getElem?_setIfInBounds]
        rcases Nat.lt_succ_iff_lt_or_eq.1 i1 with h | rfl
        · have h1 := h0 L[i] (List.getElem_mem hi)
          have := place_ne L i n h hn (by omega) (by rw [ha]; omega)
          rw [ha] at this
          rw [ite_eq_right (by exact fun h => this h.symm)]
          exact p3 i hi h i2
        · rw [ha, ite_eq_left rfl, ite_eq_left q4, hv]) _ _ ⟨k6, fun l l1 l2 => by rw [k7 l l1 l2]; simp [place], fun i _ hi => by omega⟩ l3
  exact k8.2.2 s hs (by simpa using hs) hl

end ProjModel.R4Huffman
