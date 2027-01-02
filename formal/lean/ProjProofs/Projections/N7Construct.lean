import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.inflate

/-! # `inflate`: the Huffman table built from the lengths of the codes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Gen.projections.models.inflate

open LotC

theorem n7_pre_o {β σ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (P : List β → σ → Prop)
    (hf : ∀ pre a s t, a ∈ l → P pre s → f a s = some t → ∃ s', t = .yield s' ∧ P (pre ++ [a]) s') :
    ∀ pre s r, P pre s → forIn l s f = some r → P (pre ++ l) r := by
  induction l with
  | nil => intro pre s r h e; cases e; simpa using h
  | cons a l ih =>
    intro pre s r h e
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨s', rfl, h'⟩ := hf pre a s t (by simp) h e1
    have := ih (fun pre b s t hb => hf pre b s t (by simp [hb])) (pre ++ [a]) s' r h' e2
    simpa using this

theorem n7_bo {β γ : Type} {x : Option β} {k : β → Option γ} {r : γ} (hx : (x >>= k) = some r) : ∃ a, x = some a ∧ k a = some r := by
  cases x with
  | none => cases hx
  | some a => exact ⟨a, rfl, hx⟩

theorem n7_go {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hx : x = none) : ¬ c ∧ y = some r := by
  split_ifs at h with k
  · rw [hx] at h; cases h
  · exact ⟨k, h⟩

/-- The table that `construct` accepts is a true Huffman table: every length is at most 15; `count` holds the number of codes of each length;
there are never more codes than a code of 15 bits has room for (the inequality of Kraft), so the first codes of `decode` never overflow
their length; and there is one place in `symbol` per code of a length other than zero. -/
theorem n7_construct (lengths : Array ℤ) (h : Huff) (h0 : ∀ l ∈ lengths, 0 ≤ l) (e : construct (α := ℝ) lengths = some h) :
    (∀ l ∈ lengths, l ≤ 15) ∧ (∀ l : ℕ, l ≤ 15 → Rs.idx h.count l = lengths.toList.count (l : ℤ)) ∧
      ∑ k ∈ Finset.range 15, Rs.idx h.count ((k + 1 : ℕ) : ℤ) * 2 ^ (14 - k) ≤ 2 ^ 15 ∧
      (h.symbol.size : ℤ) = lengths.size - lengths.toList.count 0 := by
  unfold construct at e
  obtain ⟨⟨o, count⟩, l1, e⟩ := n7_bo e
  rw [← Array.forIn_toList] at l1
  have k1 := n7_pre_o lengths.toList _ (fun pre (s : Option Huff × Array ℤ) => s.1 = none ∧ s.2.size = 16 ∧ (∀ l ∈ pre, l ≤ 15) ∧
      ∀ l : ℕ, l ≤ 15 → Rs.idx s.2 l = pre.count (l : ℤ)) (by
    rintro pre a ⟨o, c⟩ t ha ⟨p1, p2, p3, p4⟩ e
    obtain ⟨q1, e⟩ := n7_go e rfl
    obtain ⟨v, q2, e⟩ := n7_bo e
    cases e
    have a0 := h0 a (by simpa using ha)
    have a1 : a ≤ 15 := by simpa [MAX_BITS] using q1
    have q3 : v = Rs.idx c a + 1 := by unfold Rs.checkedI at q2; split_ifs at q2; cases q2; rfl
    refine ⟨_, rfl, rfl, by simpa using p2, ?_, ?_⟩
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact p3 l hl
      · rw [List.mem_singleton.mp hl]; exact a1
    · intro l hl
      have p4' := p4 l hl
      simp only at p2 p4' ⊢
      rw [List.count_append, List.count_singleton, idx_setIdx _ _ _ _ a0 (by omega) (by omega)]
      by_cases k : a = l
      · subst k
        simp [q3, p4']
      · simp [k, p4']) [] (none, _) _ ⟨rfl, by simp [MAX_BITS], by simp, by
        intro l hl
        interval_cases l <;> simp [MAX_BITS, Rs.idx]⟩ l1
  simp only [List.nil_append] at k1
  obtain ⟨rfl, k2, k3, k4⟩ := k1
  clear l1
  have z0 := k4 0 (by omega)
  have len0 : lengths.toList.count 0 ≤ lengths.size := by simpa using List.count_le_length (a := (0 : ℤ)) (l := lengths.toList)
  refine ⟨fun l hl => k3 l (by simpa using hl), ?_⟩
  simp only at e
  rcases ite_eq_iff.mp e with ⟨c, e'⟩ | ⟨c, e'⟩
  · cases e'
    have c' : lengths.toList.count 0 = lengths.toList.length := by
      have : ((lengths.toList.count 0 : ℕ) : ℤ) = lengths.size := z0.symm.trans c
      rw [Array.length_toList]; omega
    have all := List.count_eq_length.mp c'
    refine ⟨k4, ?_, by rw [c', Array.length_toList]; simp⟩
    refine (Finset.sum_eq_zero fun k hk => ?_).le.trans (by norm_num)
    have := Finset.mem_range.mp hk
    rw [k4 (k + 1) (by omega), List.count_eq_zero_of_not_mem (fun m => by have := all _ m; omega)]
    simp
  · clear e
    obtain ⟨⟨o, left⟩, l2, e⟩ := n7_bo e'
    clear e'
    rw [← Array.forIn_toList] at l2
    have k5 := n7_pre_o (Rs.rangeI 1 (MAX_BITS (α := ℝ) + 1)).toList _ (fun pre (s : Option Huff × ℤ) => s.1 = none ∧ 0 ≤ s.2 ∧
        s.2 = pre.foldl (fun w len => 2 * w - Rs.idx count len) 1) (by
      rintro pre a ⟨o, w⟩ t ha ⟨p1, p2, p3⟩ e
      obtain ⟨q1, e⟩ := n7_go e rfl
      cases e
      refine ⟨_, rfl, rfl, by simpa using q1, ?_⟩
      simp only at p3 ⊢
      rw [List.foldl_append, ← p3]
      simp [Rs.shl]; ring) [] (none, _) _ ⟨rfl, by norm_num, rfl⟩ l2
    obtain ⟨p1, k5, k6⟩ := k5
    simp only at p1 k5 k6
    subst p1
    clear l2
    obtain ⟨offs, -, e'⟩ := n7_bo e
    clear e
    obtain ⟨⟨offs', symbol⟩, l3, e⟩ := n7_bo e'
    clear e'
    cases e
    refine ⟨k4, ?_, ?_⟩
    · have r : (Rs.rangeI 1 (MAX_BITS (α := ℝ) + 1)).toList = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
        simp [Rs.rangeI, MAX_BITS, List.range_succ]
      rw [k6, r] at k5
      simp only [List.nil_append, List.foldl] at k5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      norm_num
      linarith
    · rw [← Array.forIn_toList] at l3
      have k7 := n7_pre_o _ _ (fun _ (s : Array ℤ × Array ℤ) => (s.2.size : ℤ) = lengths.size - lengths.toList.count 0) (by
        rintro pre ⟨i, x⟩ ⟨o, w⟩ t ha p1 e
        rcases ite_eq_iff.mp e with ⟨-, e⟩ | ⟨-, e⟩
        · obtain ⟨_, -, e⟩ := n7_bo e
          obtain ⟨_, -, e⟩ := n7_bo e
          cases e
          exact ⟨_, rfl, by simpa using p1⟩
        · cases e
          exact ⟨_, rfl, p1⟩) [] _ _ (by
          simp only [Nat.cast_zero] at z0
          simp only [Array.size_replicate, z0, Int.ofNat_eq_natCast]; omega) l3
      exact k7

end ProjModel.Gen.projections.models.inflate
