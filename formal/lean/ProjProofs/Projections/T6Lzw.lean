import ProjProofs.LemmasC
import ProjModel.Gen.projections.tiff_codec.lzw

/-! # LZW: the text of a code -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6Lzw

open Gen.projections.tiff_codec.lzw LotC

variable {α : Type} [Num α]

theorem t6_id_bind {σ γ : Type} (x : Id σ) (K : σ → Id γ) (P : σ → Prop) (Q : γ → Prop) (hx : P (Id.run x)) (hK : ∀ s, P s → Q (Id.run (K s))) :
    Q (Id.run (x >>= K)) := hK _ hx

/-- The last `n` bytes of the text of a code: those of its prefix, then its own byte. -/
def t6_word (t : Table) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, code => t6_word t n (Rs.idx t.prefix' code) ++ [Rs.idx t.last code]

theorem t6_word_length (t : Table) (n : ℕ) (code : ℤ) : (t6_word t n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp [t6_word, ih]

/-- `emit` leaves what was written and adds the text of the code after it, first byte first: as many bytes as the table says for the code, each one the byte of the code reached by going up that many prefixes. -/
theorem t6_emit (t : Table) (code : ℤ) (out : Array ℤ) (h : 0 ≤ Rs.idx t.len code) :
    Table.emit (α := α) t code out = out ++ (t6_word t (Rs.idx t.len code).toNat code).toArray ∧
      (Table.emit (α := α) t code out).size = out.size + (Rs.idx t.len code).toNat := by
  have key : (Table.emit (α := α) t code out).toList = out.toList ++ t6_word t (Rs.idx t.len code).toNat code := by
    unfold Table.emit
    dsimp only
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn]
    have e : Rs.slice out 0 (Int.ofNat out.size + (n : ℤ)) ++ Array.replicate ((Int.ofNat out.size + (n : ℤ)).toNat - out.size) (0 : ℤ) = out ++ Array.replicate n 0 := by
      have a : (Int.ofNat out.size + (n : ℤ)).toNat = out.size + n := by simp; omega
      unfold Rs.slice
      rw [a, show out.size + n - out.size = n by omega]
      congr 1
      apply Array.toList_inj.1
      rw [Array.toList_extract, List.extract_eq_take_drop, Int.toNat_zero, List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp)]
    rw [e]
    refine t6_id_bind _ _ (fun (s : Array ℤ × ℤ) => s.1.toList = out.toList ++ t6_word t n code) (fun (r : Array ℤ) => r.toList = out.toList ++ t6_word t n code) ?_ (fun s hs => hs)
    refine range_inv 0 n (by omega) _ _ (fun i (s : Array ℤ × ℤ) => ∃ (m : ℕ) (tail : List ℤ), (m : ℤ) = n - i ∧
      s.1.toList = out.toList ++ List.replicate m 0 ++ tail ∧ t6_word t n code = t6_word t m s.2 ++ tail)
      (fun (s : Array ℤ × ℤ) => s.1.toList = out.toList ++ t6_word t n code) ⟨n, [], by omega, by simp, by simp⟩ ?_ ?_
    · rintro ⟨a, b⟩ ⟨m, tail, h1, h2, h3⟩
      obtain rfl : m = 0 := by omega
      dsimp only at h2 h3 ⊢
      rw [h2, h3]; simp [t6_word]
    · rintro i ⟨a, b⟩ h0 h1 ⟨m, tail, g1, g2, g3⟩
      dsimp only at g2 g3 ⊢
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      right
      refine ⟨_, rfl, m, Rs.idx t.last b :: tail, by omega, ?_, ?_⟩
      · dsimp only
        have p : (Int.ofNat out.size + (n : ℤ) - 1 - i).toNat = (out.toList ++ List.replicate m 0).length := by simp; omega
        rw [Rs.setIdx, p, Array.toList_setIfInBounds, g2, List.replicate_succ', ← List.append_assoc, List.append_assoc _ [0] tail,
          List.set_append_right _ _ (le_refl _), Nat.sub_self]
        rfl
      · rw [g3, t6_word]; simp
  refine ⟨?_, ?_⟩
  · apply Array.toList_inj.1; rw [key]; simp
  · rw [← Array.length_toList, key]; simp [t6_word_length]

end ProjModel.T6Lzw
