import ProjProofs.Core.W1Flight
import ProjProofs.Core.T6Convert
import ProjModel.Gen.gpu.array.s02
import ProjModel.Gen.gpu.array.s19

/-! # The points of a call, block by block: decoded from the device, or done on the processor -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Blocks

open Gen.gpu.device Gen.gpu.program Gen.gpu.array Gen.proj W1Slot W1Send

variable {α : Type} [Num α]

/-- The loops that keep a property, when they do not fail. -/
theorem w1_for {ε σ β : Type} (a : Array β) (init r : σ) (f : β → σ → Except ε (ForInStep σ)) (P : σ → Prop) (h0 : P init)
    (step : ∀ x s t, P s → f x s = .ok t → P (match t with | .done s' => s' | .yield s' => s')) (h : forIn a init f = .ok r) : P r := by
  rw [← Array.forIn_toList] at h
  revert init
  induction a.toList with
  | nil => intro s hs h; cases h; exact hs
  | cons b l ih =>
    intro s hs h
    rw [List.forIn_cons] at h
    cases ht : f b s with
    | error e => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      have st := step b s t hs ht
      cases t with
      | done s' => cases h; exact st
      | yield s' => exact ih s' st h

theorem w1_blit_size {β : Type} (a b : Array β) (lo hi : ℤ) (h : b.size = (Rs.slice a lo hi).size) : (Rs.blit a lo b).size = a.size := by
  have : b.size = min hi.toNat a.size - lo.toNat := by rw [h]; simp [Rs.slice]
  simp [Rs.blit]
  omega

theorem w1_blit_get {β : Type} (a b : Array β) (lo i : ℕ) (h : lo + b.size ≤ a.size) :
    (Rs.blit a lo b)[i]? = if lo ≤ i ∧ i < lo + b.size then b[i - lo]? else a[i]? := by
  have s1 : (a.extract 0 lo).size = lo := by simp; omega
  show ((a.extract 0 lo ++ b) ++ a.extract (lo + b.size) a.size)[i]? = _
  rw [Array.getElem?_append, Array.size_append, s1, Array.getElem?_append, s1]
  rcases lt_or_ge i lo with c | c
  · rw [ite_eq_left (by omega), ite_eq_left c, ite_eq_right (by omega), Array.getElem?_extract, ite_eq_left (by omega), Nat.zero_add]
  · rcases lt_or_ge i (lo + b.size) with d | d
    · rw [ite_eq_left d, ite_eq_right (by omega), ite_eq_left ⟨c, d⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), Array.getElem?_extract]
      split
      · congr 1; omega
      · rw [Array.getElem?_eq_none (by omega)]

theorem w1_blits {β γ ε : Type} (l : Array ℤ) (pts : Array β) (other : γ) (lo hi : ℤ) (g : ℤ → β) (r : Array β × γ)
    (h : (forIn l (pts, other) fun t s => (pure (ForInStep.yield (Rs.blit s.1 lo (Rs.setIdx (Rs.slice s.1 lo hi) t (g t)), s.2)) : Except ε (ForInStep (Array β × γ)))) = .ok r) :
    r.1.size = pts.size := by
  refine w1_for l _ r _ (fun s => s.1.size = pts.size) rfl (fun x s t hs ht => ?_) h
  injection ht with ht
  subst ht
  exact (w1_blit_size _ _ _ hi (by simp [Rs.setIdx])).trans hs

/-- `fill_array` never changes the number of points, and gives the caller's slots what it gives back. No hypothesis on the batch. -/
theorem w1_fill_size (self : Proj α) (points a b : Array (α × α)) (way : Direction) (h : self.fill_array points way = .ok (a, b)) : a = b ∧ b.size = points.size := by
  by_cases h8 : points.size < 8
  · have := T6Convert.t6_fill_array self points way (.inl h8)
    rw [h] at this
    obtain ⟨p, q, -⟩ := this
    exact ⟨p.symm, by rw [show b = a from p]; exact q⟩
  · unfold Proj.fill_array at h
    dsimp only at h
    rw [ite_eq_right (by simp; intro c; simp [c] at h8)] at h
    split at h
    · cases h
    · simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rw [ite_eq_right (show ¬ Int.ofNat points.size < SMALL_BATCH (α := α) by unfold SMALL_BATCH; simp; omega)] at h
        split at h
        · cases h
        · next s hs =>
          split at h
          · cases h
          · next q hq =>
            have size : q.1.size = points.size := by
              refine w1_for _ _ q _ (fun s => s.1.size = points.size) rfl (fun x s t hs ht => ?_) hq
              repeat' split at ht
              all_goals first
                | (cases ht; done)
                | (injection ht with ht; subst ht; rename_i hv; exact (w1_blits _ _ _ _ _ _ _ hv).trans hs)
            split at h
            · cases h
            · injection h with h
              injection h with h1 h2
              exact ⟨h1.symm.trans h2, by rw [← h2]; exact size⟩

/-- Point `k` of the bytes of a block, as `land` reads it. -/
def Landed (precision : Precision) (bytes : Array ℤ) (k : ℕ) : α × α :=
  let value := decode (α := α) precision (bytes.extract (k * 16) ((k + 1) * 16))
  (Rs.idx value 0, Rs.idx value 1)

/-- `land` puts in each slot of the window the point the bytes hold for it, in order; it never fails. -/
theorem w1_land (window : Array (α × α)) (bytes : Array ℤ) (precision : Precision) (share : ℤ) (h : bytes.size = window.size * 16) :
    ∃ out, land window bytes precision share = (none, out) ∧ out.size = window.size ∧ ∀ k < window.size, out[k]? = some (Landed precision bytes k) := by
  unfold land
  dsimp only
  have n : Rs.imin (Int.ofNat window.size) (Int.tdiv (Int.ofNat bytes.size) (POINT (α := α))) = (window.size : ℤ) := by
    unfold Rs.imin POINT
    rw [h, Int.tdiv_eq_ediv_of_nonneg (by simp)]
    simp
  rw [n]
  have loop := LotC.range_inv 0 (window.size : ℤ) (by omega) (window, none) (fun i (s : Array (α × α) × Option ProjError) =>
    (pure (ForInStep.yield (Rs.setIdx s.1 i (Rs.idx (decode (α := α) precision (Rs.slice bytes (i * 16) ((i + 1) * 16))) 0, Rs.idx (decode (α := α) precision (Rs.slice bytes (i * 16) ((i + 1) * 16))) 1), s.2)) : Id _))
    (fun i s => s.2 = none ∧ s.1.size = window.size ∧ ∀ k : ℕ, (k : ℤ) < i → s.1[k]? = some (Landed precision bytes k))
    (fun s => s.2 = none ∧ s.1.size = window.size ∧ ∀ k : ℕ, (k : ℤ) < window.size → s.1[k]? = some (Landed precision bytes k))
    ⟨rfl, rfl, fun k hk => by omega⟩ (fun s h => h) ?_
  · obtain ⟨l1, l2, l3⟩ := loop
    refine ⟨_, Prod.ext l1 rfl, l2, fun k hk => l3 k (by omega)⟩
  · rintro i ⟨w, nar⟩ h0 h1 ⟨p1, p2, p3⟩
    refine .inr ⟨_, rfl, p1, by simpa [Rs.setIdx] using p2, fun k hk => ?_⟩
    dsimp only at p2 p3 ⊢
    unfold Rs.setIdx
    rw [Array.getElem?_setIfInBounds]
    by_cases c : i.toNat = k
    · rw [ite_eq_left c, ite_eq_left (by omega)]
      subst c
      unfold Landed Rs.slice
      rw [show ((i * 16).toNat) = i.toNat * 16 by omega, show ((i + 1) * 16).toNat = (i.toNat + 1) * 16 by omega]
    · rw [ite_eq_right c]
      exact p3 k (by omega)

end ProjModel.W1Blocks
