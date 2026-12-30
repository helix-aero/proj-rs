import ProjProofs.Core.BatchLoops
import ProjModel.Gen.api.transformer

/-! # `forward_slice` and `inverse_slice`: the answer of `forward` and `inverse`, point by point -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace ProjModel.SliceWhole

open LotC BatchLoops Gen.api.transformer

variable {α : Type} [Num α]

theorem idx_put {A : Type} [Inhabited A] (p : Array A) (lo hi k j : Int) (v : A) (h0 : 0 ≤ lo) (h1 : hi ≤ p.size)
    (k0 : 0 ≤ k) (k1 : lo + k < hi) (j0 : 0 ≤ j) :
    (Rs.blit p lo (Rs.setIdx (Rs.slice p lo hi) k v)).size = p.size ∧
      Rs.idx (Rs.blit p lo (Rs.setIdx (Rs.slice p lo hi) k v)) j = if j = lo + k then v else Rs.idx p j := by
  have s := size_slice p lo hi h0 h1 (by omega)
  have s' : ((Rs.setIdx (Rs.slice p lo hi) k v).size : Int) = hi - lo := by rw [setIdx_size]; exact s
  refine ⟨size_blit _ _ _ h0 (by omega), ?_⟩
  rw [idx_blit _ _ _ _ h0 (by omega) j0, s']
  by_cases c : lo ≤ j ∧ j < lo + (hi - lo)
  · rw [if_pos c, idx_setIdx _ _ _ _ k0 (by omega) (by omega)]
    by_cases e : j = lo + k
    · rw [if_pos (by omega), if_pos e]
    · rw [if_neg (by omega), if_neg e, idx_slice _ _ _ _ h0 h1 (by omega) (by omega), show lo + (j - lo) = j by ring]
  · rw [if_neg c, if_neg (by omega)]

/-- What `map_slice` promises: as many coordinates, each the image `map` gives alone. -/
def Each (self : Transformer α) (way : Gen.proj.Direction) : Prop :=
  ∀ cs out, self.map_slice cs way = .ok out → out.size = cs.size ∧
    ∀ j : Int, 0 ≤ j → j < cs.size → self.map (Rs.idx cs j) way = .ok (Rs.idx out j)

/-- Everywhere but on the vector path (one operation, `Backend::Auto`), `map_slice` is `map` on each coordinate. -/
theorem each_scalar (self : Transformer α) (way : Gen.proj.Direction)
    (h : ∀ o i, self.route = .Single o i → self.backend ≠ .Auto) : Each self way := by
  intro cs out hr
  unfold Transformer.map_slice at hr
  have go : (forIn (Rs.rangeI 0 (Int.ofNat cs.size)) cs fun k s => do
        let v ← self.map (Rs.idx s k) way
        pure (ForInStep.yield (Rs.setIdx s k v))) = .ok out := by
    split at hr
    · rename_i o i e
      have e := Prod.mk.inj e
      exact absurd e.2 (h o i e.1)
    · obtain ⟨r, h1, h2⟩ := bind_eq_ok hr
      cases h2
      exact h1
  refine range_inv_e 0 (Int.ofNat cs.size) (Int.natCast_nonneg _) cs out _ (P := fun k s => s.size = cs.size ∧
    ∀ j : Int, 0 ≤ j → j < cs.size → if j < k then self.map (Rs.idx cs j) way = .ok (Rs.idx s j) else Rs.idx s j = Rs.idx cs j)
    (Q := fun out => out.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size → self.map (Rs.idx cs j) way = .ok (Rs.idx out j))
    ?_ ?_ ?_ go
  · exact ⟨rfl, fun j j0 _ => by rw [if_neg (by omega)]⟩
  · rintro s ⟨a, b⟩
    exact ⟨a, fun j j0 j1 => by have := b j j0 j1; rwa [if_pos (show j < Int.ofNat cs.size from j1)] at this⟩
  rintro k s t k0 k1 ⟨a, b⟩ ht
  have k2 : k < cs.size := k1
  obtain ⟨v, hv, ht⟩ := bind_eq_ok ht
  cases ht
  refine ⟨(setIdx_size ..).trans a, fun j j0 j1 => ?_⟩
  have old := b j j0 j1
  rw [idx_setIdx _ _ _ _ k0 j0 (by omega)]
  have at_k := b k k0 k2
  rw [if_neg (by omega)] at at_k
  by_cases e : k = j
  · subst e
    rw [if_pos (by omega), if_pos rfl, ← at_k]; exact hv
  · rw [if_neg e]
    by_cases c : j < k
    · rw [if_pos c] at old; rwa [if_pos (by omega)]
    · rw [if_neg c] at old; rwa [if_neg (by omega)]

/-- **A slice is its points, one by one**: when the whole slice is converted, it keeps its length and each point is what
`run` answers for it alone, whatever the number of points and of blocks of 4096. -/
theorem run_slice_each (self : Transformer α) (way : Gen.proj.Direction) (hm : Each self way)
    (ps out : Array (Gen.api.point.Point α)) (hr : self.run_slice ps way = .ok out) :
    out.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size → self.run (Rs.idx ps j) way = .ok (Rs.idx out j) := by
  unfold Transformer.run_slice at hr
  dsimp only at hr
  obtain ⟨-, -, hr⟩ := bind_eq_ok hr
  obtain ⟨r, h1, h2⟩ := bind_eq_ok hr
  cases h2
  have c0 : (0 : Int) < SLICE_CHUNK (α := α) := by unfold SLICE_CHUNK; norm_num
  generalize SLICE_CHUNK (α := α) = c at c0 h1
  have run : ∀ p x y, to_coord p (self.swaps way).1 = .ok x → self.map x way = .ok y →
      self.run p way = .ok (from_coord y p.t (self.swaps way).2) := by
    intro p x y a b
    unfold Transformer.run Gen.network.with_context
    dsimp only
    rw [a]
    simp only [except_bind_ok, b, except_pure]
  have n0 : 0 ≤ ((ps.size : Int) + c - 1) / c := Int.ediv_nonneg (by omega) c0.le
  refine range_inv_e 0 _ n0 _ r _ (P := fun k s => s.1.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size →
      if j < k * c then self.run (Rs.idx ps j) way = .ok (Rs.idx s.1 j) else Rs.idx s.1 j = Rs.idx ps j)
    (Q := fun s => s.1.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size → self.run (Rs.idx ps j) way = .ok (Rs.idx s.1 j))
    ?_ ?_ ?_ h1
  · exact ⟨rfl, fun j j0 _ => by rw [if_neg (by omega)]⟩
  · rintro s ⟨a, b⟩
    refine ⟨a, fun j j0 j1 => ?_⟩
    have := b j j0 j1
    rwa [if_pos] at this
    have e := Int.lt_ediv_add_one_mul_self ((ps.size : Int) + c - 1) c0
    have : (((ps.size : Int) + c - 1) / c + 1) * c = ((ps.size : Int) + c - 1) / c * c + c := by ring
    omega
  rintro k ⟨x, z⟩ t k0 k1 ⟨a, b⟩ ht
  dsimp only at a b ht
  have lo0 : 0 ≤ k * c := mul_nonneg k0 c0.le
  have e1 : (k + 1) * c = k * c + c := by ring
  have lo1 : k * c < ps.size := by
    have := Int.mul_le_of_le_ediv c0 (show k + 1 ≤ ((ps.size : Int) + c - 1) / c by omega)
    omega
  have hx : (Int.ofNat x.size) = (ps.size : Int) := by rw [a]; rfl
  have hx' : (x.size : Int) = ps.size := hx
  rw [hx] at ht
  generalize hhi : Rs.imin ((k + 1) * c) (ps.size : Int) = hi at ht
  have hi1 : hi ≤ ps.size ∧ hi ≤ k * c + c ∧ k * c < hi ∧ (hi = k * c + c ∨ hi = ps.size) := by
    rw [← hhi, e1]; unfold Rs.imin; omega
  have su := size_slice x (k * c) hi lo0 (by omega) (by omega)
  have ux : ∀ j : Int, 0 ≤ j → j < hi - k * c → Rs.idx (Rs.slice x (k * c) hi) j = Rs.idx ps (k * c + j) := by
    intro j j0 j1
    have := b (k * c + j) (by omega) (by omega)
    rw [if_neg (by omega)] at this
    rw [idx_slice x _ _ _ lo0 (by omega) j0 (by omega)]; exact this
  obtain ⟨block, hb, ht⟩ := bind_eq_ok ht
  have hblock : block.size = (Rs.slice x (k * c) hi).size ∧ ∀ j : Nat, j < block.size →
      to_coord (Rs.idx (Rs.slice x (k * c) hi) j) (self.swaps way).1 = .ok (Rs.idx block j) := by
    refine array_inv_e _ #[] block _ (P := fun i s => s.size = i ∧ ∀ j : Nat, j < i →
        to_coord (Rs.idx (Rs.slice x (k * c) hi) j) (self.swaps way).1 = .ok (Rs.idx s j))
      (Q := fun s => s.size = (Rs.slice x (k * c) hi).size ∧ ∀ j : Nat, j < s.size →
        to_coord (Rs.idx (Rs.slice x (k * c) hi) j) (self.swaps way).1 = .ok (Rs.idx s j)) ?_ ?_ ?_ hb
    · exact ⟨rfl, fun j h => by omega⟩
    · rintro s ⟨p, q⟩
      exact ⟨p, fun j h => q j (by omega)⟩
    rintro i hi' s t ⟨p, q⟩ hf
    obtain ⟨v, hv, hf⟩ := bind_eq_ok hf
    cases hf
    refine ⟨by simp [p], fun j h => ?_⟩
    by_cases e : j = i
    · subst e
      rw [idx_eq _ _ (by simpa using hi')]
      simp only [Int.toNat_natCast]
      rw [hv]
      simp [Rs.idx, ← p]
    · rw [q j (by omega)]
      have : j < s.size := by omega
      simp [Rs.idx, Array.getD, this, Array.getElem_push, Nat.lt_succ_of_lt this]
  obtain ⟨image, hi2, ht⟩ := bind_eq_ok ht
  obtain ⟨m1, m2⟩ := hm _ _ hi2
  obtain ⟨y, hy, ht⟩ := bind_eq_ok ht
  cases ht
  dsimp only
  have im : Rs.imin (Int.ofNat (Rs.slice x (k * c) hi).size) (Int.ofNat image.size) = hi - k * c := by
    rw [m1, hblock.1]; exact (min_self _).trans su
  have hfill : y.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size →
      Rs.idx y j = if k * c ≤ j ∧ j < hi then from_coord (Rs.idx image (j - k * c)) (Rs.idx x j).t (self.swaps way).2 else Rs.idx x j := by
    refine range_inv_e 0 _ (by rw [im]; omega) x y _ (P := fun i s => s.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size →
        Rs.idx s j = if k * c ≤ j ∧ j < k * c + i then from_coord (Rs.idx image (j - k * c)) (Rs.idx x j).t (self.swaps way).2 else Rs.idx x j)
      (Q := fun s => s.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size →
        Rs.idx s j = if k * c ≤ j ∧ j < hi then from_coord (Rs.idx image (j - k * c)) (Rs.idx x j).t (self.swaps way).2 else Rs.idx x j)
      ?_ ?_ ?_ hy
    · exact ⟨a, fun j _ _ => by rw [if_neg (by omega)]⟩
    · rintro s ⟨p, q⟩
      rw [im, show k * c + (hi - k * c) = hi by ring] at q
      exact ⟨p, q⟩
    rintro i s t i0 i1 ⟨p, q⟩ hf
    rw [im] at i1
    cases hf
    have hs : (s.size : Int) = ps.size := by rw [p]
    have hs' : Rs.imin ((k + 1) * c) (Int.ofNat s.size) = hi := by rw [show Int.ofNat s.size = (ps.size : Int) from hs, hhi]
    try rw [hs']
    refine ⟨(idx_put s _ hi i 0 _ lo0 (by omega) i0 (by omega) le_rfl).1.trans p, fun j j0 j1 => ?_⟩
    rw [(idx_put s _ hi i j _ lo0 (by omega) i0 (by omega) j0).2, idx_slice s _ _ _ lo0 (by omega) i0 (by omega)]
    by_cases e : j = k * c + i
    · rw [if_pos e, if_pos (by omega), ← e, q j j0 j1, if_neg (by omega), show j - k * c = i by omega]
    · rw [if_neg e, q j j0 j1]
      by_cases g : k * c ≤ j ∧ j < k * c + i
      · rw [if_pos g, if_pos (by omega)]
      · rw [if_neg g, if_neg (by omega)]
  refine ⟨hfill.1, fun j j0 j1 => ?_⟩
  have old := b j j0 j1
  rw [hfill.2 j j0 j1]
  by_cases c1 : j < k * c
  · rw [if_pos (by omega), if_neg (by omega)]
    rwa [if_pos c1] at old
  rw [if_neg c1] at old
  by_cases c2 : j < hi
  · rw [if_pos (by omega), if_pos (by omega), old]
    have t1 := hblock.2 (j - k * c).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega), ux _ (by omega) (by omega), show k * c + (j - k * c) = j by ring] at t1
    exact run _ _ _ t1 (m2 (j - k * c) (by omega) (by omega))
  · rw [if_neg (by omega), if_neg (by omega)]; exact old

/-- `forward_slice` with several candidate operations, or on a scalar back end: each point is the answer of `forward`. -/
theorem forward_slice_each (self : Transformer α) (h : ∀ o i, self.route = .Single o i → self.backend ≠ .Auto)
    (ps out : Array (Gen.api.point.Point α)) (hr : self.forward_slice ps = .ok out) :
    out.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size → self.forward (Rs.idx ps j) = .ok (Rs.idx out j) := by
  refine run_slice_each self .Forward (each_scalar self _ h) ps out ?_
  unfold Transformer.forward_slice at hr
  dsimp only at hr
  cases e : self.run_slice ps .Forward with
  | error x => rw [e] at hr; cases hr
  | ok v => rw [e] at hr; cases hr; rfl

/-- `inverse_slice` with several candidate operations, or on a scalar back end: each point is the answer of `inverse`. -/
theorem inverse_slice_each (self : Transformer α) (h : ∀ o i, self.route = .Single o i → self.backend ≠ .Auto)
    (ps out : Array (Gen.api.point.Point α)) (hr : self.inverse_slice ps = .ok out) :
    out.size = ps.size ∧ ∀ j : Int, 0 ≤ j → j < ps.size → self.inverse (Rs.idx ps j) = .ok (Rs.idx out j) := by
  refine run_slice_each self .Inverse (each_scalar self _ h) ps out ?_
  unfold Transformer.inverse_slice at hr
  dsimp only at hr
  cases e : self.run_slice ps .Inverse with
  | error x => rw [e] at hr; cases hr
  | ok v => rw [e] at hr; cases hr; rfl

end ProjModel.SliceWhole
