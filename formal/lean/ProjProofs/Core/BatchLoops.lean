import ProjProofs.LemmasC
import ProjModel.Gen.merc.s02
import ProjModel.Gen.lcc.s02
import ProjModel.Gen.tmerc.s02
import ProjModel.Gen.tmerc.s03

/-! # Batch loops: slot by slot, and block by block -/

set_option linter.unusedSectionVars false

namespace ProjModel.BatchLoops

open LotC

section loops
variable {A B : Type} [Inhabited A] [Inhabited B]

theorem idx_slice (a : Array A) (lo hi j : Int) (h0 : 0 ≤ lo) (h1 : hi ≤ a.size) (j0 : 0 ≤ j) (j1 : lo + j < hi) :
    Rs.idx (Rs.slice a lo hi) j = Rs.idx a (lo + j) := by
  have e : (lo + j).toNat = lo.toNat + j.toNat := by omega
  have h2 : j.toNat < min hi.toNat a.size - lo.toNat := by omega
  have h3 : lo.toNat + j.toNat < a.size := by omega
  simp [Rs.idx, Rs.slice, Array.getD, e, h2, h3]

theorem size_slice (a : Array A) (lo hi : Int) (h0 : 0 ≤ lo) (h1 : hi ≤ a.size) (h2 : lo ≤ hi) :
    ((Rs.slice a lo hi).size : Int) = hi - lo := by
  simp only [Rs.slice, Array.size_extract]; omega

theorem size_blit (a b : Array A) (lo : Int) (h0 : 0 ≤ lo) (h1 : lo + b.size ≤ a.size) : (Rs.blit a lo b).size = a.size := by
  simp only [Rs.blit, Array.size_append, Array.size_extract]; omega

theorem idx_blit (a b : Array A) (lo j : Int) (h0 : 0 ≤ lo) (h1 : lo + b.size ≤ a.size) (j0 : 0 ≤ j) :
    Rs.idx (Rs.blit a lo b) j = if lo ≤ j ∧ j < lo + b.size then Rs.idx b (j - lo) else Rs.idx a j := by
  unfold Rs.idx Rs.blit
  simp only [Array.getD_eq_getD_getElem?]
  rw [Array.append_assoc]
  have s0 : (a.extract 0 lo.toNat).size = lo.toNat := by simp; omega
  by_cases c0 : j < lo
  · rw [Array.getElem?_append_left (by omega), if_neg (by omega), Array.getElem?_extract, if_pos (by omega)]
    simp
  rw [Array.getElem?_append_right (by omega), s0]
  by_cases c1 : j < lo + b.size
  · rw [Array.getElem?_append_left (by omega), if_pos (by omega)]
    congr 2; omega
  · rw [Array.getElem?_append_right (by omega), if_neg (by omega), Array.getElem?_extract]
    split
    · congr 2; omega
    · rw [Array.getElem?_eq_none (by omega)]

/-- **Cutting two columns into blocks changes nothing**: when the treatment of a block of at most `c` rows ties each
row to its own outcome by `R`, the treatment of the whole, block after block, ties every row to its outcome by `R`. -/
theorem blocks (c : Int) (hc : 0 < c) (F : Array A → Array B → Array A × Array B) (R : A → B → A → B → Prop)
    (a : Array A) (b : Array B) (hl : a.size = b.size)
    (hF : ∀ u v, u.size = v.size → (u.size : Int) ≤ c →
      (∀ j : Int, 0 ≤ j → j < u.size → ∃ i : Int, 0 ≤ i ∧ i < a.size ∧ Rs.idx u j = Rs.idx a i) →
      (F u v).1.size = u.size ∧ (F u v).2.size = v.size ∧
        ∀ j : Int, 0 ≤ j → j < u.size → R (Rs.idx u j) (Rs.idx v j) (Rs.idx (F u v).1 j) (Rs.idx (F u v).2 j)) :
    let out := Id.run (forIn (Rs.rangeI 0 (Rs.imin ((Int.ofNat a.size + c - 1) / c) ((Int.ofNat b.size + c - 1) / c))) (a, b)
      fun k s => (pure (ForInStep.yield
        (Rs.blit s.1 (k * c) (F (Rs.slice s.1 (k * c) (Rs.imin ((k + 1) * c) (Int.ofNat s.1.size)))
            (Rs.slice s.2 (k * c) (Rs.imin ((k + 1) * c) (Int.ofNat s.2.size)))).1,
          Rs.blit s.2 (k * c) (F (Rs.slice s.1 (k * c) (Rs.imin ((k + 1) * c) (Int.ofNat s.1.size)))
            (Rs.slice s.2 (k * c) (Rs.imin ((k + 1) * c) (Int.ofNat s.2.size)))).2)) : Id _))
    out.1.size = a.size ∧ out.2.size = b.size ∧
      ∀ j : Int, 0 ≤ j → j < a.size → R (Rs.idx a j) (Rs.idx b j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  intro out
  have hn : Rs.imin ((Int.ofNat a.size + c - 1) / c) ((Int.ofNat b.size + c - 1) / c) = ((a.size : Int) + c - 1) / c := by
    rw [← hl]; exact min_self _
  have n0 : 0 ≤ ((a.size : Int) + c - 1) / c := Int.ediv_nonneg (by omega) hc.le
  subst out
  rw [hn]
  refine range_inv 0 _ n0 (a, b) _ (Q := fun out : Array A × Array B => out.1.size = a.size ∧ out.2.size = b.size ∧
    ∀ j : Int, 0 ≤ j → j < a.size → R (Rs.idx a j) (Rs.idx b j) (Rs.idx out.1 j) (Rs.idx out.2 j)) (P := fun k s => s.1.size = a.size ∧ s.2.size = b.size ∧ ∀ j : Int, 0 ≤ j → j < a.size →
    if j < k * c then R (Rs.idx a j) (Rs.idx b j) (Rs.idx s.1 j) (Rs.idx s.2 j)
    else Rs.idx s.1 j = Rs.idx a j ∧ Rs.idx s.2 j = Rs.idx b j) ?_ ?_ ?_
  · exact ⟨rfl, rfl, fun j j0 _ => by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j j0 j1 => ?_⟩
    have := h3 j j0 j1
    rwa [if_pos] at this
    have e := Int.lt_ediv_add_one_mul_self ((a.size : Int) + c - 1) hc
    have : (((a.size : Int) + c - 1) / c + 1) * c = ((a.size : Int) + c - 1) / c * c + c := by ring
    omega
  rintro k ⟨x, y⟩ k0 k1 ⟨h1, h2, h3⟩
  right
  refine ⟨_, rfl, ?_⟩
  dsimp only at h1 h2 h3 ⊢
  have lo0 : 0 ≤ k * c := mul_nonneg k0 hc.le
  have e1 : (k + 1) * c = k * c + c := by ring
  have lo1 : k * c < a.size := by
    have := Int.mul_le_of_le_ediv hc (show k + 1 ≤ ((a.size : Int) + c - 1) / c by omega)
    omega
  have hx : (Int.ofNat x.size) = (a.size : Int) := by rw [h1]; rfl
  have hy : (Int.ofNat y.size) = (a.size : Int) := by rw [h2, ← hl]; rfl
  have hx' : (x.size : Int) = a.size := hx
  have hy' : (y.size : Int) = a.size := hy
  rw [hx, hy]
  generalize hhi : Rs.imin ((k + 1) * c) (a.size : Int) = hi
  have hi1 : hi ≤ a.size ∧ hi ≤ k * c + c ∧ k * c < hi ∧ (hi = k * c + c ∨ hi = a.size) := by
    rw [← hhi, e1]; unfold Rs.imin; omega
  have su := size_slice x (k * c) hi lo0 (by omega) (by omega)
  have sv := size_slice y (k * c) hi lo0 (by omega) (by omega)
  have ux : ∀ j : Int, 0 ≤ j → j < hi - k * c → Rs.idx (Rs.slice x (k * c) hi) j = Rs.idx a (k * c + j) ∧
      Rs.idx (Rs.slice y (k * c) hi) j = Rs.idx b (k * c + j) := by
    intro j j0 j1
    have := h3 (k * c + j) (by omega) (by omega)
    rw [if_neg (by omega)] at this
    rw [idx_slice x _ _ _ lo0 (by omega) j0 (by omega), idx_slice y _ _ _ lo0 (by omega) j0 (by omega)]
    exact this
  obtain ⟨f1, f2, f3⟩ := hF (Rs.slice x (k * c) hi) (Rs.slice y (k * c) hi) (by omega) (by omega)
    (fun j j0 j1 => ⟨k * c + j, by omega, by omega, (ux j j0 (by omega)).1⟩)
  generalize F (Rs.slice x (k * c) hi) (Rs.slice y (k * c) hi) = r at f1 f2 f3 ⊢
  refine ⟨(size_blit x r.1 _ lo0 (by omega)).trans h1, (size_blit y r.2 _ lo0 (by omega)).trans h2, fun j j0 j1 => ?_⟩
  rw [idx_blit x r.1 _ _ lo0 (by omega) j0, idx_blit y r.2 _ _ lo0 (by omega) j0]
  by_cases c1 : j < k * c
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have := h3 j j0 j1
    rwa [if_pos c1] at this
  by_cases c2 : j < hi
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have := f3 (j - k * c) (by omega) (by omega)
    rw [(ux (j - k * c) (by omega) (by omega)).1, (ux (j - k * c) (by omega) (by omega)).2] at this
    rwa [show k * c + (j - k * c) = j by ring] at this
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have := h3 j j0 j1
    rwa [if_neg c1] at this

/-- **A slot loop is its kernel, slot by slot**: two columns of `n` rows, filled one row at a time. -/
theorem slots (n : Nat) (K : Int → A × B) (a : Array A) (b : Array B) (ha : a.size = n) (hb : b.size = n) :
    let out := Id.run (forIn (Rs.rangeI (0 : Int) (Int.ofNat n)) (a, b)
      fun k s => (pure (ForInStep.yield (Rs.setIdx s.1 k (K k).1, Rs.setIdx s.2 k (K k).2)) : Id _))
    out.1.size = n ∧ out.2.size = n ∧ ∀ j : Int, 0 ≤ j → j < n → (Rs.idx out.1 j, Rs.idx out.2 j) = K j := by
  intro out
  subst out
  refine range_inv 0 (Int.ofNat n) (Int.natCast_nonneg n) (a, b) _ (Q := fun out : Array A × Array B => out.1.size = n ∧
    out.2.size = n ∧ ∀ j : Int, 0 ≤ j → j < n → (Rs.idx out.1 j, Rs.idx out.2 j) = K j) (P := fun k s => s.1.size = n ∧ s.2.size = n ∧
    ∀ j : Int, 0 ≤ j → j < n → j < k → (Rs.idx s.1 j, Rs.idx s.2 j) = K j) ?_ ?_ ?_
  · exact ⟨ha, hb, fun j _ _ _ => by omega⟩
  · rintro s ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun j j0 j1 => h3 j j0 j1 j1⟩
  rintro k s k0 k1 ⟨h1, h2, h3⟩
  have k2 : k < n := k1
  refine .inr ⟨_, rfl, by simp only [setIdx_size]; exact h1, by simp only [setIdx_size]; exact h2, fun j j0 j1 j2 => ?_⟩
  rw [idx_setIdx _ _ _ _ k0 j0 (by omega), idx_setIdx _ _ _ _ k0 j0 (by omega)]
  by_cases e : k = j
  · rw [if_pos e, if_pos e, e]
  · rw [if_neg e, if_neg e]
    exact h3 j j0 j1 (by omega)

end loops

variable {α : Type} [Num α]

/-- What `forward_batch` and `inverse_batch` promise: the columns keep their length and row `j` holds what the kernel
gives for row `j` of the input. -/
def RowByRow (K : α → α → α × α) (u v : Array α) (out : Array α × Array α) : Prop :=
  out.1.size = u.size ∧ out.2.size = u.size ∧
    ∀ j : Int, 0 ≤ j → j < u.size → (Rs.idx out.1 j, Rs.idx out.2 j) = K (Rs.idx u j) (Rs.idx v j)

section batches
variable (u v a b : Array α) (ha : a.size = u.size) (hb : b.size = u.size)
include ha hb

theorem merc_forward (m : Gen.merc.Mercator α) : RowByRow (Gen.merc.batch.Forward.point ⟨m⟩) u v (m.forward_batch u v a b) :=
  slots u.size (fun k => Gen.merc.batch.Forward.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

theorem merc_inverse (m : Gen.merc.Mercator α) : RowByRow (Gen.merc.batch.Inverse.point ⟨m⟩) u v (m.inverse_batch u v a b) :=
  slots u.size (fun k => Gen.merc.batch.Inverse.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

theorem merc_forward_rad (m : Gen.merc.Mercator α) :
    RowByRow (Gen.merc.batch.ForwardRad.point ⟨m⟩) u v (m.forward_rad_batch u v a b) :=
  slots u.size (fun k => Gen.merc.batch.ForwardRad.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

theorem merc_inverse_unit (m : Gen.merc.Mercator α) :
    RowByRow (Gen.merc.batch.InverseUnit.point ⟨m⟩) u v (m.inverse_unit_batch u v a b) :=
  slots u.size (fun k => Gen.merc.batch.InverseUnit.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

theorem lcc_forward (m : Gen.lcc.Lcc α) : RowByRow (Gen.lcc.batch.Forward.point ⟨m⟩) u v (m.forward_batch u v a b) :=
  slots u.size (fun k => Gen.lcc.batch.Forward.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

theorem lcc_inverse (m : Gen.lcc.Lcc α) : RowByRow (Gen.lcc.batch.Inverse.point ⟨m⟩) u v (m.inverse_batch u v a b) :=
  slots u.size (fun k => Gen.lcc.batch.Inverse.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

theorem tmerc_forward_rad (m : Gen.tmerc.Tmerc α) :
    RowByRow (Gen.tmerc.batch.ForwardRad.point ⟨m⟩) u v (m.forward_rad_batch u v a b) :=
  slots u.size (fun k => Gen.tmerc.batch.ForwardRad.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

theorem tmerc_inverse (m : Gen.tmerc.Tmerc α) : RowByRow (Gen.tmerc.batch.Inverse.point ⟨m⟩) u v (m.inverse_batch u v a b) :=
  slots u.size (fun k => Gen.tmerc.batch.Inverse.point ⟨m⟩ (Rs.idx u k) (Rs.idx v k)) a b ha hb

end batches

end ProjModel.BatchLoops
