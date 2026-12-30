import ProjProofs.Core.SliceWhole
import ProjProofs.Core.DatumOneByOne
import ProjModel.Gen.engine.cart_batch.s01

/-! # The batches of `cart` on any number of points -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace ProjModel.CartWhole

open LotC BatchLoops SliceWhole Gen.engine

theorem then_ {σ τ : Type} {m : Id σ} {g : σ → Id (ForInStep τ)} {P : τ → Prop} (I : σ → Prop) (h : I (Id.run m))
    (hg : ∀ r, I r → ∃ s', g r = .yield s' ∧ P s') : ∃ s', (m >>= g) = .yield s' ∧ P s' := hg _ h

theorem min_self' (a : Int) : Rs.imin a a = a := by unfold Rs.imin; omega

/-- The failure slot of a point after the gate of the forward path. -/
noncomputable def gate (frame : Frame ℝ) (c : Coord ℝ) (f : Option TransformError) : Option TransformError :=
  match f with
  | some e => some e
  | none => match prepare_forward frame c.x c.y with
    | .ok _ => none
    | .error e => some e

/-- Three columns filled one row at a time. -/
theorem slots3 (n m : Nat) (hm : n ≤ m) (K : Int → ℝ × ℝ × ℝ) (a b c : Array ℝ) (ha : a.size = m) (hb : b.size = m)
    (hc : c.size = m) :
    let out := Id.run (forIn (Rs.rangeI (0 : Int) (Int.ofNat n)) (a, b, c)
      fun k s => (pure (ForInStep.yield (Rs.setIdx s.1 k (K k).1, Rs.setIdx s.2.1 k (K k).2.1, Rs.setIdx s.2.2 k (K k).2.2)) : Id _))
    ∀ j : Int, 0 ≤ j → j < n → (Rs.idx out.1 j, Rs.idx out.2.1 j, Rs.idx out.2.2 j) = K j := by
  intro out
  subst out
  refine range_inv 0 (Int.ofNat n) (Int.natCast_nonneg n) (a, b, c) _
    (Q := fun out : Array ℝ × Array ℝ × Array ℝ => ∀ j : Int, 0 ≤ j → j < n →
      (Rs.idx out.1 j, Rs.idx out.2.1 j, Rs.idx out.2.2 j) = K j)
    (P := fun k s => s.1.size = m ∧ s.2.1.size = m ∧ s.2.2.size = m ∧
      ∀ j : Int, 0 ≤ j → j < k → (Rs.idx s.1 j, Rs.idx s.2.1 j, Rs.idx s.2.2 j) = K j) ?_ ?_ ?_
  · exact ⟨ha, hb, hc, fun j _ _ => by omega⟩
  · rintro s ⟨_, _, _, h⟩
    exact h
  rintro k s k0 k1 ⟨h1, h2, h3, h4⟩
  have k2 : k < n := k1
  refine .inr ⟨_, rfl, by simp only [setIdx_size]; exact h1, by simp only [setIdx_size]; exact h2,
    by simp only [setIdx_size]; exact h3, fun j j0 j1 => ?_⟩
  rw [idx_setIdx _ _ _ _ k0 j0 (by omega), idx_setIdx _ _ _ _ k0 j0 (by omega), idx_setIdx _ _ _ _ k0 j0 (by omega)]
  by_cases e : k = j
  · rw [if_pos e, if_pos e, if_pos e, e]
  · rw [if_neg e, if_neg e, if_neg e]
    exact h4 j j0 (by omega)

/-- **`cart`, forward, on any number of points** is `CartStep::forward` point by point: a refused point keeps its
coordinates and gets its failure, a point already failed is not touched. -/
theorem cart_forward_whole (self : CartStep ℝ) (cs : Array (Coord ℝ)) (fs : Array (Option TransformError))
    (hl : cs.size = fs.size) :
    let out := CartStep.forward_batch self cs fs
    out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Treated (CartStep.forward self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  intro out
  subst out
  unfold CartStep.forward_batch cart_batch.forward
  dsimp only
  have c0 : (0 : Int) < BATCH_CHUNK (α := ℝ) := by unfold BATCH_CHUNK; norm_num
  generalize BATCH_CHUNK (α := ℝ) = c at c0
  refine range_inv 0 _ ?_ (cs, fs) _ (P := fun k s => s.1.size = cs.size ∧ s.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      if j < k * c then Treated (CartStep.forward self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx s.1 j) (Rs.idx s.2 j)
      else Rs.idx s.1 j = Rs.idx cs j ∧ Rs.idx s.2 j = Rs.idx fs j)
    (Q := fun out => out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Treated (CartStep.forward self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx out.1 j) (Rs.idx out.2 j)) ?_ ?_ ?_
  · rw [← hl, min_self' _]; exact Int.ediv_nonneg (by simp; omega) c0.le
  · exact ⟨rfl, rfl, fun j j0 _ => by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j j0 j1 => ?_⟩
    have := h3 j j0 j1
    rwa [← hl, min_self' _, if_pos] at this
    have e := Int.lt_ediv_add_one_mul_self ((cs.size : Int) + c - 1) c0
    have : (((cs.size : Int) + c - 1) / c + 1) * c = ((cs.size : Int) + c - 1) / c * c + c := by ring
    show j < ((cs.size : Int) + c - 1) / c * c
    omega
  rintro k ⟨x, y⟩ k0 k1 ⟨h1, h2, h3⟩
  rw [← hl, min_self' _] at k1
  dsimp only at h1 h2 h3 ⊢
  have lo0 : 0 ≤ k * c := mul_nonneg k0 c0.le
  have e1 : (k + 1) * c = k * c + c := by ring
  have lo1 : k * c < cs.size := by
    have := Int.mul_le_of_le_ediv c0 (show k + 1 ≤ ((cs.size : Int) + c - 1) / c from k1)
    omega
  have hx : (Int.ofNat x.size) = (cs.size : Int) := by rw [h1]; rfl
  have hy : (Int.ofNat y.size) = (cs.size : Int) := by rw [h2, ← hl]; rfl
  have hx' : (x.size : Int) = cs.size := hx
  have hy' : (y.size : Int) = cs.size := hy
  simp only [hx, hy]
  generalize hhi : Rs.imin ((k + 1) * c) (cs.size : Int) = hi
  have hi1 : hi ≤ cs.size ∧ hi ≤ k * c + c ∧ k * c < hi ∧ (hi = k * c + c ∨ hi = cs.size) := by
    rw [← hhi, e1]; unfold Rs.imin; omega
  generalize hlo : k * c = lo at *
  have su : ((Rs.slice x lo hi).size : Int) = hi - lo := size_slice x lo hi lo0 (by omega) (by omega)
  have sv : ∀ v : Array (Option TransformError), (v.size : Int) = cs.size → ((Rs.slice v lo hi).size : Int) = hi - lo :=
    fun v hv => size_slice v lo hi lo0 (by omega) (by omega)
  have mn : ∀ v : Array (Option TransformError), (v.size : Int) = cs.size →
      Rs.imin (Int.ofNat (Rs.slice x lo hi).size) (Int.ofNat (Rs.slice v lo hi).size) = hi - lo := by
    intro v hv
    show Rs.imin ((Rs.slice x lo hi).size : Int) ((Rs.slice v lo hi).size : Int) = _
    rw [su, sv v hv]; exact min_self' _
  have rows : ∀ j : Int, lo ≤ j → j < cs.size → Rs.idx x j = Rs.idx cs j ∧ Rs.idx y j = Rs.idx fs j := by
    intro j j0 j1
    have := h3 j (by omega) j1
    rwa [if_neg (by omega)] at this
  have hc : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg c0.le
  refine .inr (then_ (fun r => (r.1.size : Int) = cs.size ∧ r.2.1.size = c.toNat ∧ r.2.2.1.size = c.toNat ∧ r.2.2.2.size = c.toNat ∧
    (∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx r.1 j = if lo ≤ j ∧ j < hi then gate self.frame (Rs.idx cs j) (Rs.idx fs j) else Rs.idx y j) ∧
    ∀ s : Int, 0 ≤ s → s < hi - lo → ∀ l p, Rs.idx fs (lo + s) = none →
      prepare_forward self.frame (Rs.idx cs (lo + s)).x (Rs.idx cs (lo + s)).y = .ok (l, p) →
      Rs.idx r.2.1 s = l ∧ Rs.idx r.2.2.1 s = p ∧ Rs.idx r.2.2.2 s = (Rs.idx cs (lo + s)).z) ?_ ?_)
  · rw [mn y hy']
    refine range_inv 0 _ (by omega) _ _ (P := fun i (r : Array (Option TransformError) × Array ℝ × Array ℝ × Array ℝ) => (r.1.size : Int) = cs.size ∧ r.2.1.size = c.toNat ∧
      r.2.2.1.size = c.toNat ∧ r.2.2.2.size = c.toNat ∧
      (∀ j : Int, 0 ≤ j → j < cs.size →
        Rs.idx r.1 j = if lo ≤ j ∧ j < lo + i then gate self.frame (Rs.idx cs j) (Rs.idx fs j) else Rs.idx y j) ∧
      ∀ s : Int, 0 ≤ s → s < i → ∀ l p, Rs.idx fs (lo + s) = none →
        prepare_forward self.frame (Rs.idx cs (lo + s)).x (Rs.idx cs (lo + s)).y = .ok (l, p) →
        Rs.idx r.2.1 s = l ∧ Rs.idx r.2.2.1 s = p ∧ Rs.idx r.2.2.2 s = (Rs.idx cs (lo + s)).z)
      (Q := fun r : Array (Option TransformError) × Array ℝ × Array ℝ × Array ℝ => (r.1.size : Int) = cs.size ∧ r.2.1.size = c.toNat ∧ r.2.2.1.size = c.toNat ∧ r.2.2.2.size = c.toNat ∧
      (∀ j : Int, 0 ≤ j → j < cs.size →
        Rs.idx r.1 j = if lo ≤ j ∧ j < hi then gate self.frame (Rs.idx cs j) (Rs.idx fs j) else Rs.idx y j) ∧
      ∀ s : Int, 0 ≤ s → s < hi - lo → ∀ l p, Rs.idx fs (lo + s) = none →
        prepare_forward self.frame (Rs.idx cs (lo + s)).x (Rs.idx cs (lo + s)).y = .ok (l, p) →
        Rs.idx r.2.1 s = l ∧ Rs.idx r.2.2.1 s = p ∧ Rs.idx r.2.2.2 s = (Rs.idx cs (lo + s)).z) ?_ ?_ ?_
    · exact ⟨hy', by simp, by simp, by simp, fun j _ _ => by rw [if_neg (by omega)], fun s _ _ => by omega⟩
    · rintro r ⟨a1, a2, a3, a4, a5, a6⟩
      rw [show lo + (hi - lo) = hi by ring] at a5
      exact ⟨a1, a2, a3, a4, a5, a6⟩
    rintro i ⟨f, la, ph, he⟩ i0 i1 ⟨a1, a2, a3, a4, a5, a6⟩
    dsimp only at a1 a2 a3 a4 a5 a6 ⊢
    have old := a5 (lo + i) (by omega) (by omega)
    rw [if_neg (by omega), (rows (lo + i) (by omega) (by omega)).2] at old
    rw [idx_slice f _ _ _ lo0 (by omega) i0 (by omega), idx_slice x _ _ _ lo0 (by omega) i0 (by omega), old,
      (rows (lo + i) (by omega) (by omega)).1]
    have keep : gate self.frame (Rs.idx cs (lo + i)) (Rs.idx fs (lo + i)) = Rs.idx fs (lo + i) →
        ∀ j : Int, 0 ≤ j → j < cs.size →
        Rs.idx f j = if lo ≤ j ∧ j < lo + (i + 1) then gate self.frame (Rs.idx cs j) (Rs.idx fs j) else Rs.idx y j := by
      intro g j j0 j1
      by_cases e : j = lo + i
      · subst e; rw [if_pos (by omega), old, g]
      · rw [a5 j j0 j1]
        by_cases q : lo ≤ j ∧ j < lo + i
        · rw [if_pos q, if_pos (by omega)]
        · rw [if_neg q, if_neg (by omega)]
    cases hf : Rs.idx fs (lo + i) with
    | some e =>
      rw [if_pos (by rfl)]
      refine .inr ⟨_, rfl, a1, a2, a3, a4, keep (by rw [hf]; rfl), fun s s0 s1 l p n1 n2 => ?_⟩
      by_cases e : s = i
      · subst e; rw [hf] at n1; cases n1
      · exact a6 s s0 (by omega) l p n1 n2
    | none =>
      rw [if_neg (by simp)]
      cases hp : prepare_forward self.frame (Rs.idx cs (lo + i)).x (Rs.idx cs (lo + i)).y with
      | ok v =>
        obtain ⟨l, p⟩ := v
        refine .inr ⟨_, rfl, a1, by simp only [setIdx_size]; exact a2, by simp only [setIdx_size]; exact a3,
          by simp only [setIdx_size]; exact a4, keep (by rw [hf]; simp only [gate, hp]), fun s s0 s1 l' p' n1 n2 => ?_⟩
        dsimp only
        rw [idx_setIdx _ _ _ _ i0 s0 (by omega), idx_setIdx _ _ _ _ i0 s0 (by omega), idx_setIdx _ _ _ _ i0 s0 (by omega)]
        by_cases e : i = s
        · subst e
          rw [hp] at n2
          cases n2
          rw [if_pos rfl, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg e, if_neg e, if_neg e]
          exact a6 s s0 (by omega) l' p' n1 n2
      | error e =>
        have put := fun j j0 => idx_put f lo hi i j (some e) lo0 (by omega) i0 (by omega) j0
        refine .inr ⟨_, rfl, by rw [(put 0 le_rfl).1]; exact a1, a2, a3, a4, fun j j0 j1 => ?_, fun s s0 s1 l p n1 n2 => ?_⟩
        · rw [(put j j0).2]
          by_cases q : j = lo + i
          · subst q; rw [if_pos rfl, if_pos (by omega), hf]; simp only [gate, hp]
          · rw [if_neg q, a5 j j0 j1]
            by_cases q : lo ≤ j ∧ j < lo + i
            · rw [if_pos q, if_pos (by omega)]
            · rw [if_neg q, if_neg (by omega)]
        · by_cases q : s = i
          · subst q; rw [hp] at n2; cases n2
          · exact a6 s s0 (by omega) l p n1 n2
  rintro ⟨f, la, ph, he⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  dsimp only at a1 a2 a3 a4 a5 a6 ⊢
  refine then_ (fun r => ∀ s : Int, 0 ≤ s → s < (Rs.slice x lo hi).size → (Rs.idx r.1 s, Rs.idx r.2.1 s, Rs.idx r.2.2 s) =
      cart_batch.Forward.point ⟨self.frame.earth⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) ?_ ?_
  · exact slots3 (Rs.slice x lo hi).size c.toNat (by omega)
      (fun s => cart_batch.Forward.point ⟨self.frame.earth⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) _ _ _
      (by simp) (by simp) (by simp)
  rintro ⟨ox, oy, oz⟩ b1
  dsimp only at b1 ⊢
  rw [mn f a1]
  refine then_ (fun r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
    Rs.idx r j = if (lo ≤ j ∧ j < hi) ∧ Rs.idx f j = none then
      { x := self.frame.fr_meter * Rs.idx ox (j - lo), y := self.frame.fr_meter * Rs.idx oy (j - lo),
        z := self.frame.fr_meter * Rs.idx oz (j - lo), t := (Rs.idx cs j).t } else Rs.idx x j) ?_ ?_
  · refine range_inv 0 _ (by omega) x _ (P := fun i r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx r j = if (lo ≤ j ∧ j < lo + i) ∧ Rs.idx f j = none then
        { x := self.frame.fr_meter * Rs.idx ox (j - lo), y := self.frame.fr_meter * Rs.idx oy (j - lo),
          z := self.frame.fr_meter * Rs.idx oz (j - lo), t := (Rs.idx cs j).t } else Rs.idx x j)
      (Q := fun r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx r j = if (lo ≤ j ∧ j < hi) ∧ Rs.idx f j = none then
        { x := self.frame.fr_meter * Rs.idx ox (j - lo), y := self.frame.fr_meter * Rs.idx oy (j - lo),
          z := self.frame.fr_meter * Rs.idx oz (j - lo), t := (Rs.idx cs j).t } else Rs.idx x j) ?_ ?_ ?_
    · exact ⟨h1, fun j _ _ => by rw [if_neg (by omega)]⟩
    · rintro r ⟨p, q⟩
      rw [show lo + (hi - lo) = hi by ring] at q
      exact ⟨p, q⟩
    rintro i r i0 i1 ⟨p, q⟩
    have pz : (r.size : Int) = cs.size := by rw [p]
    rw [idx_slice f _ _ _ lo0 (by omega) i0 (by omega)]
    cases hf : Rs.idx f (lo + i) with
    | some e =>
      rw [if_neg (by simp)]
      refine .inr ⟨_, rfl, p, fun j j0 j1 => ?_⟩
      rw [q j j0 j1]
      by_cases e' : j = lo + i
      · subst e'; rw [if_neg (by simp [hf]), if_neg (by simp [hf])]
      · by_cases g : lo ≤ j ∧ j < lo + i
        · simp only [g, show lo ≤ j ∧ j < lo + (i + 1) by omega]
        · simp only [g, show ¬ (lo ≤ j ∧ j < lo + (i + 1)) by omega]
    | none =>
      rw [if_pos (by rfl)]
      refine .inr ⟨_, rfl, (idx_put r lo hi i 0 _ lo0 (by omega) i0 (by omega) le_rfl).1.trans p, fun j j0 j1 => ?_⟩
      rw [(idx_put r lo hi i j _ lo0 (by omega) i0 (by omega) j0).2, idx_slice r _ _ _ lo0 (by omega) i0 (by omega)]
      by_cases e' : j = lo + i
      · subst e'
        rw [if_pos rfl, if_pos ⟨by omega, hf⟩, q _ j0 j1, if_neg (by omega), (rows (lo + i) (by omega) (by omega)).1,
          show lo + i - lo = i by ring]
      · rw [if_neg e', q j j0 j1]
        by_cases g : lo ≤ j ∧ j < lo + i
        · simp only [g, show lo ≤ j ∧ j < lo + (i + 1) by omega]
        · simp only [g, show ¬ (lo ≤ j ∧ j < lo + (i + 1)) by omega]
  rintro r ⟨p, q⟩
  refine ⟨_, rfl, p, by dsimp only; omega, fun j j0 j1 => ?_⟩
  dsimp only
  have old := h3 j j0 j1
  rw [q j j0 j1, a5 j j0 j1]
  rw [e1]
  by_cases c1 : j < lo
  · rw [if_pos c1] at old
    rwa [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
  rw [if_neg c1] at old
  by_cases c2 : j < hi
  · rw [if_pos (by omega), if_pos (show lo ≤ j ∧ j < hi by omega), old.1]
    have b2 := b1 (j - lo) (by omega) (by omega)
    have a7 := a6 (j - lo) (by omega) (by omega)
    rw [show lo + (j - lo) = j by ring] at a7
    unfold Treated CartStep.forward
    cases hf : Rs.idx fs j with
    | some e => simp [gate]
    | none =>
      cases hp : prepare_forward self.frame (Rs.idx cs j).x (Rs.idx cs j).y with
      | error e => simp [gate, hp, bind, Except.bind]
      | ok v =>
        obtain ⟨l, ph'⟩ := v
        obtain ⟨g1, g2, g3⟩ := a7 l ph' hf hp
        rw [g1, g2, g3] at b2
        unfold cart_batch.Forward.point at b2
        simp only [gate, hp, bind, Except.bind, pure, Except.pure, ← b2, c1, c2, not_lt.mp c1, and_self, if_true]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact old

/-- **`cart`, inverse, on any number of points** is `CartStep::inverse` point by point: a point already failed is not
touched, and the others never fail. -/
theorem cart_inverse_whole (self : CartStep ℝ) (cs : Array (Coord ℝ)) (fs : Array (Option TransformError))
    (hl : cs.size = fs.size) :
    let out := CartStep.inverse_batch self cs fs
    out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Treated (CartStep.inverse self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  intro out
  subst out
  unfold CartStep.inverse_batch cart_batch.inverse
  dsimp only
  have c0 : (0 : Int) < BATCH_CHUNK (α := ℝ) := by unfold BATCH_CHUNK; norm_num
  generalize BATCH_CHUNK (α := ℝ) = c at c0
  refine range_inv 0 _ ?_ cs _ (P := fun k s => s.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      if j < k * c then Treated (CartStep.inverse self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx s j) (Rs.idx fs j)
      else Rs.idx s j = Rs.idx cs j)
    (Q := fun out => out.size = cs.size ∧ fs.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Treated (CartStep.inverse self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx out j) (Rs.idx fs j)) ?_ ?_ ?_
  · rw [← hl, min_self' _]; exact Int.ediv_nonneg (by simp; omega) c0.le
  · exact ⟨rfl, fun j j0 _ => by rw [if_neg (by omega)]⟩
  · rintro s ⟨h1, h3⟩
    refine ⟨h1, rfl, fun j j0 j1 => ?_⟩
    have := h3 j j0 j1
    rwa [← hl, min_self' _, if_pos] at this
    have e := Int.lt_ediv_add_one_mul_self ((cs.size : Int) + c - 1) c0
    have : (((cs.size : Int) + c - 1) / c + 1) * c = ((cs.size : Int) + c - 1) / c * c + c := by ring
    show j < ((cs.size : Int) + c - 1) / c * c
    omega
  rintro k x k0 k1 ⟨h1, h3⟩
  obtain ⟨y, hyf⟩ : ∃ y, y = fs := ⟨fs, rfl⟩
  have h2 : y.size = fs.size := by rw [hyf]
  rw [← hl, min_self' _] at k1
  have lo0 : 0 ≤ k * c := mul_nonneg k0 c0.le
  have e1 : (k + 1) * c = k * c + c := by ring
  have lo1 : k * c < cs.size := by
    have := Int.mul_le_of_le_ediv c0 (show k + 1 ≤ ((cs.size : Int) + c - 1) / c from k1)
    omega
  have hx : (Int.ofNat x.size) = (cs.size : Int) := by rw [h1]; rfl
  have hy : (Int.ofNat y.size) = (cs.size : Int) := by rw [h2, ← hl]; rfl
  have hx' : (x.size : Int) = cs.size := hx
  have hy' : (y.size : Int) = cs.size := hy
  rw [← hyf] at h3 ⊢
  simp only [hx, hy]
  generalize hhi : Rs.imin ((k + 1) * c) (cs.size : Int) = hi
  have hi1 : hi ≤ cs.size ∧ hi ≤ k * c + c ∧ k * c < hi ∧ (hi = k * c + c ∨ hi = cs.size) := by
    rw [← hhi, e1]; unfold Rs.imin; omega
  generalize hlo : k * c = lo at *
  have su : ((Rs.slice x lo hi).size : Int) = hi - lo := size_slice x lo hi lo0 (by omega) (by omega)
  have sv : ∀ v : Array (Option TransformError), (v.size : Int) = cs.size → ((Rs.slice v lo hi).size : Int) = hi - lo :=
    fun v hv => size_slice v lo hi lo0 (by omega) (by omega)
  have mn : ∀ v : Array (Option TransformError), (v.size : Int) = cs.size →
      Rs.imin (Int.ofNat (Rs.slice x lo hi).size) (Int.ofNat (Rs.slice v lo hi).size) = hi - lo := by
    intro v hv
    show Rs.imin ((Rs.slice x lo hi).size : Int) ((Rs.slice v lo hi).size : Int) = _
    rw [su, sv v hv]; exact min_self' _
  have rows : ∀ j : Int, lo ≤ j → j < cs.size → Rs.idx x j = Rs.idx cs j ∧ Rs.idx y j = Rs.idx fs j := by
    intro j j0 j1
    have := h3 j (by omega) j1
    rw [if_neg (by omega)] at this
    exact ⟨this, by rw [hyf]⟩
  have hc : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg c0.le
  refine .inr (then_ (fun r => ∀ s : Int, 0 ≤ s → s < hi - lo → Rs.idx fs (lo + s) = none →
      Rs.idx r.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).x ∧ Rs.idx r.2.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).y ∧
        Rs.idx r.2.2 s = self.frame.to_meter * (Rs.idx cs (lo + s)).z) ?_ ?_)
  · refine array_inv _ _ _ (P := fun i (r : Array ℝ × Array ℝ × Array ℝ) => r.1.size = c.toNat ∧ r.2.1.size = c.toNat ∧ r.2.2.size = c.toNat ∧
      ∀ s : Int, 0 ≤ s → s < i → Rs.idx fs (lo + s) = none →
        Rs.idx r.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).x ∧ Rs.idx r.2.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).y ∧
          Rs.idx r.2.2 s = self.frame.to_meter * (Rs.idx cs (lo + s)).z)
      (Q := fun r : Array ℝ × Array ℝ × Array ℝ => ∀ s : Int, 0 ≤ s → s < hi - lo → Rs.idx fs (lo + s) = none →
        Rs.idx r.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).x ∧ Rs.idx r.2.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).y ∧
          Rs.idx r.2.2 s = self.frame.to_meter * (Rs.idx cs (lo + s)).z) ?_ ?_ ?_
    · exact ⟨by simp, by simp, by simp, fun s _ _ => by omega⟩
    · rintro r ⟨_, _, _, h⟩ s s0 s1
      refine h s s0 ?_
      have := sv y hy'
      simp only [Array.size_mapIdx, Array.size_zip]
      omega
    rintro i hi' ⟨ox, oy, oz⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    have hi2 : (i : Int) < hi - lo := by
      have := sv y hy'
      simp only [Array.size_mapIdx, Array.size_zip] at hi'
      omega
    have ex : (Rs.slice x lo hi)[i]'(by omega) = Rs.idx cs (lo + i) := by
      have := idx_slice x lo hi i lo0 (by omega) (by omega) (by omega)
      rw [(rows (lo + i) (by omega) (by omega)).1] at this
      rw [← this]; simp [Rs.idx, Array.getD, show i < (Rs.slice x lo hi).size by omega]
    have ey : (Rs.slice y lo hi)[i]'(by have := sv y hy'; omega) = Rs.idx fs (lo + i) := by
      have := idx_slice y lo hi i lo0 (by omega) (by omega) (by omega)
      rw [(rows (lo + i) (by omega) (by omega)).2] at this
      rw [← this]; simp [Rs.idx, Array.getD, show i < (Rs.slice y lo hi).size by have := sv y hy'; omega]
    simp only [Array.getElem_mapIdx, Array.getElem_zip, ex, ey]
    cases hf : Rs.idx fs (lo + i) with
    | some e =>
      rw [if_pos (by rfl)]
      refine .inr ⟨_, rfl, by simp only [setIdx_size]; exact a1, a2, a3, fun s s0 s1 n => ?_⟩
      have ne : ¬ ((i : Int) = s) := by rintro q; rw [← q, hf] at n; cases n
      dsimp only
      rw [idx_setIdx _ _ _ _ (by omega) s0 (by omega), if_neg ne]
      exact a4 s s0 (by push_cast at s1; omega) n
    | none =>
      rw [if_neg (by simp)]
      refine .inr ⟨_, rfl, by simp only [setIdx_size]; exact a1, by simp only [setIdx_size]; exact a2,
        by simp only [setIdx_size]; exact a3, fun s s0 s1 n => ?_⟩
      push_cast at s1
      dsimp only
      rw [idx_setIdx _ _ _ _ (by omega) s0 (by omega), idx_setIdx _ _ _ _ (by omega) s0 (by omega),
        idx_setIdx _ _ _ _ (by omega) s0 (by omega)]
      by_cases q : (i : Int) = s
      · rw [if_pos q, if_pos q, if_pos q, q]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg q, if_neg q, if_neg q]
        exact a4 s s0 (by omega) n
  rintro ⟨la, ph, he⟩ a6
  dsimp only at a6 ⊢
  refine then_ (fun r => ∀ s : Int, 0 ≤ s → s < (Rs.slice x lo hi).size → (Rs.idx r.1 s, Rs.idx r.2.1 s, Rs.idx r.2.2 s) =
      cart_batch.Inverse.point ⟨self.frame.earth⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) ?_ ?_
  · exact slots3 (Rs.slice x lo hi).size c.toNat (by omega)
      (fun s => cart_batch.Inverse.point ⟨self.frame.earth⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) _ _ _
      (by simp) (by simp) (by simp)
  rintro ⟨ox, oy, oz⟩ b1
  dsimp only at b1 ⊢
  rw [mn y hy']
  have run : ∀ j : Int, lo ≤ j → j < hi → Rs.idx fs j = none → CartStep.inverse self (Rs.idx cs j) =
      .ok { x := if self.frame.over = true then Rs.idx ox (j - lo) + self.frame.from_greenwich + self.frame.lam0
              else Gen.angle.adjlon (Rs.idx ox (j - lo) + self.frame.from_greenwich + self.frame.lam0),
            y := if self.frame.geoc = true then geographic_to_geocentric (Rs.idx oy (j - lo)) self.frame.factor_one_es
              else Rs.idx oy (j - lo),
            z := Rs.idx oz (j - lo), t := (Rs.idx cs j).t } := by
    intro j j0 j1 hf
    have b2 := b1 (j - lo) (by omega) (by omega)
    have a7 := a6 (j - lo) (by omega) (by omega)
    rw [show lo + (j - lo) = j by ring] at a7
    obtain ⟨g1, g2, g3⟩ := a7 hf
    rw [g1, g2, g3] at b2
    unfold cart_batch.Inverse.point at b2
    unfold CartStep.inverse
    simp only [← b2]
    cases self.frame.over <;> cases self.frame.geoc <;> simp [pure, Except.pure]
  refine then_ (fun r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
    if (lo ≤ j ∧ j < hi) ∧ Rs.idx fs j = none then CartStep.inverse self (Rs.idx cs j) = .ok (Rs.idx r j)
    else Rs.idx r j = Rs.idx x j) ?_ ?_
  · refine range_inv 0 _ (by omega) x _ (P := fun i r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      if (lo ≤ j ∧ j < lo + i) ∧ Rs.idx fs j = none then CartStep.inverse self (Rs.idx cs j) = .ok (Rs.idx r j)
      else Rs.idx r j = Rs.idx x j)
      (Q := fun r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      if (lo ≤ j ∧ j < hi) ∧ Rs.idx fs j = none then CartStep.inverse self (Rs.idx cs j) = .ok (Rs.idx r j)
      else Rs.idx r j = Rs.idx x j) ?_ ?_ ?_
    · exact ⟨h1, fun j _ _ => by rw [if_neg (by omega)]⟩
    · rintro r ⟨p, q⟩
      rw [show lo + (hi - lo) = hi by ring] at q
      exact ⟨p, q⟩
    rintro i r i0 i1 ⟨p, q⟩
    have pz : (r.size : Int) = cs.size := by rw [p]
    rw [idx_slice y _ _ _ lo0 (by omega) i0 (by omega), (rows (lo + i) (by omega) (by omega)).2]
    cases hf : Rs.idx fs (lo + i) with
    | some e =>
      rw [if_pos (by rfl)]
      refine .inr ⟨_, rfl, p, fun j j0 j1 => ?_⟩
      have old := q j j0 j1
      by_cases e' : j = lo + i
      · subst e'; rw [if_neg (by simp [hf])] at old ⊢; exact old
      · by_cases g : lo ≤ j ∧ j < lo + i
        · simpa only [g, show lo ≤ j ∧ j < lo + (i + 1) by omega] using old
        · simpa only [g, show ¬ (lo ≤ j ∧ j < lo + (i + 1)) by omega] using old
    | none =>
      rw [if_neg (by simp)]
      have ho := run (lo + i) (by omega) (by omega) hf
      rw [show lo + i - lo = i by ring] at ho
      have fin : ∀ v : Coord ℝ, CartStep.inverse self (Rs.idx cs (lo + i)) = .ok v →
          (Rs.blit r lo (Rs.setIdx (Rs.slice r lo hi) i v)).size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
          if (lo ≤ j ∧ j < lo + (i + 1)) ∧ Rs.idx fs j = none then
            CartStep.inverse self (Rs.idx cs j) = .ok (Rs.idx (Rs.blit r lo (Rs.setIdx (Rs.slice r lo hi) i v)) j)
          else Rs.idx (Rs.blit r lo (Rs.setIdx (Rs.slice r lo hi) i v)) j = Rs.idx x j := by
        intro v hv
        refine ⟨(idx_put r lo hi i 0 _ lo0 (by omega) i0 (by omega) le_rfl).1.trans p, fun j j0 j1 => ?_⟩
        rw [(idx_put r lo hi i j _ lo0 (by omega) i0 (by omega) j0).2]
        have old := q j j0 j1
        by_cases e' : j = lo + i
        · subst e'
          rw [if_pos ⟨by omega, hf⟩, if_pos rfl]; exact hv
        · rw [if_neg e']
          by_cases g : lo ≤ j ∧ j < lo + i
          · simpa only [g, show lo ≤ j ∧ j < lo + (i + 1) by omega] using old
          · simpa only [g, show ¬ (lo ≤ j ∧ j < lo + (i + 1)) by omega] using old
      have ht : (Rs.idx (Rs.slice r lo hi) i).t = (Rs.idx cs (lo + i)).t := by
        have old := q (lo + i) (by omega) (by omega)
        rw [if_neg (by omega)] at old
        rw [idx_slice r _ _ _ lo0 (by omega) i0 (by omega), old, (rows (lo + i) (by omega) (by omega)).1]
      cases hov : self.frame.over <;> cases hge : self.frame.geoc <;>
        · rw [hov, hge] at ho
          simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, if_true, if_false, ht]
          exact .inr ⟨_, rfl, fin _ (by simpa using ho)⟩
  rintro r ⟨p, q⟩
  refine ⟨_, rfl, p, fun j j0 j1 => ?_⟩
  have old := h3 j j0 j1
  have new := q j j0 j1
  rw [e1]
  by_cases c1 : j < lo
  · rw [if_pos c1] at old
    rw [if_neg (by omega)] at new
    rwa [if_pos (by omega), new]
  rw [if_neg c1] at old
  by_cases c2 : j < hi
  · rw [if_pos (by omega), (rows j (by omega) j1).2]
    unfold Treated
    cases hf : Rs.idx fs j with
    | some e =>
      rw [if_neg (by simp [hf]), old] at new
      simp [new]
    | none =>
      rw [if_pos ⟨by omega, hf⟩] at new
      simp [new]
  · rw [if_neg (by omega)] at new
    rw [if_neg (by omega), new]; exact old

end ProjModel.CartWhole
