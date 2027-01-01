import ProjProofs.Core.Infinite
import ProjProofs.Core.CartWhole
import ProjProofs.Core.ParamChunk

/-! # The vector inverse of a classic step on any number of points -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace ProjModel.ClassicInverse

open LotC BatchLoops SliceWhole CartWhole Gen.engine

set_option maxHeartbeats 1000000 in
/-- For a classic step without `+over` (`Classic::with_batch` installs no vector kernel with it), the batch inverse of
**any number of points** is `Classic::inverse` point by point. The vector kernel is asked, on blocks of at most 256, for
the degrees of what the scalar kernel gives in radians for the same metres divided by `a`. -/
theorem classic_inverse_whole (self : Classic ℝ) (b : ProjectedBatch ℝ) (cs : Array (Coord ℝ))
    (fs : Array (Option TransformError)) (hl : cs.size = fs.size) (gx gy : ℝ → ℝ → ℝ) (hover : self.frame.over = false)
    (hbatch : ∀ e n lon lat : Array ℝ, e.size ≤ 256 → n.size = e.size → lon.size = e.size → lat.size = e.size →
      (b.inverse e n lon lat).1.size = e.size ∧ (b.inverse e n lon lat).2.size = e.size ∧
      ∀ j : Int, 0 ≤ j → j < e.size →
        Rs.toRadians (Rs.idx (b.inverse e n lon lat).1 j) =
          gx (Rs.idx e j * self.frame.earth.ra') (Rs.idx n j * self.frame.earth.ra') ∧
        Rs.toRadians (Rs.idx (b.inverse e n lon lat).2 j) =
          gy (Rs.idx e j * self.frame.earth.ra') (Rs.idx n j * self.frame.earth.ra'))
    (hk : ∀ x y, self.kernel.inverse x y = .ok (gx x y, gy x y)) :
    let out := classic_batch.inverse ⟨self.frame, Classic.toStep self, b⟩ cs fs
    out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Treated (Classic.inverse self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  intro out
  subst out
  obtain ⟨bf, bi⟩ := b
  unfold classic_batch.inverse
  dsimp only at hbatch ⊢
  have fin : ∀ v : ℝ, Num.isFinite v = true := fun _ => rfl
  simp only [fin, not_true_eq_false, or_self, if_false]
  have c0 : (0 : Int) < BATCH_CHUNK (α := ℝ) ∧ BATCH_CHUNK (α := ℝ) = 256 := by unfold BATCH_CHUNK; norm_num
  generalize BATCH_CHUNK (α := ℝ) = c at c0
  obtain ⟨c0, c256⟩ := c0
  refine range_inv 0 _ ?_ (cs, fs) _ (P := fun k s => s.2 = fs ∧ s.1.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      if j < k * c then Treated (Classic.inverse self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx s.1 j) (Rs.idx fs j)
      else Rs.idx s.1 j = Rs.idx cs j)
    (Q := fun out => out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Treated (Classic.inverse self) (Rs.idx cs j) (Rs.idx fs j) (Rs.idx out.1 j) (Rs.idx out.2 j)) ?_ ?_ ?_
  · rw [← hl, min_self' _]; exact Int.ediv_nonneg (by simp; omega) c0.le
  · exact ⟨rfl, rfl, fun j j0 _ => by rw [if_neg (by omega)]⟩
  · rintro s ⟨h0, h1, h3⟩
    refine ⟨h1, by rw [h0], fun j j0 j1 => ?_⟩
    have := h3 j j0 j1
    rw [h0]
    rwa [← hl, min_self' _, if_pos] at this
    have e := Int.lt_ediv_add_one_mul_self ((cs.size : Int) + c - 1) c0
    have : (((cs.size : Int) + c - 1) / c + 1) * c = ((cs.size : Int) + c - 1) / c * c + c := by ring
    show j < ((cs.size : Int) + c - 1) / c * c
    omega
  rintro k ⟨x, y⟩ k0 k1 ⟨h0, h1, h3⟩
  rw [← hl, min_self' _] at k1
  dsimp only at h0 h1 h3 ⊢
  subst h0
  have lo0 : 0 ≤ k * c := mul_nonneg k0 c0.le
  have e1 : (k + 1) * c = k * c + c := by ring
  have lo1 : k * c < cs.size := by
    have := Int.mul_le_of_le_ediv c0 (show k + 1 ≤ ((cs.size : Int) + c - 1) / c from k1)
    omega
  have hx : (Int.ofNat x.size) = (cs.size : Int) := by rw [h1]; rfl
  have hy : (Int.ofNat y.size) = (cs.size : Int) := by rw [← hl]; rfl
  have hx' : (x.size : Int) = cs.size := hx
  have hy' : (y.size : Int) = cs.size := hy
  simp only [hx, hy]
  generalize hhi : Rs.imin ((k + 1) * c) (cs.size : Int) = hi
  have hi1 : hi ≤ cs.size ∧ hi ≤ k * c + c ∧ k * c < hi ∧ (hi = k * c + c ∨ hi = cs.size) := by
    rw [← hhi, e1]; unfold Rs.imin; omega
  generalize hlo : k * c = lo at *
  have su : ((Rs.slice x lo hi).size : Int) = hi - lo := size_slice x lo hi lo0 (by omega) (by omega)
  have sv : ((Rs.slice y lo hi).size : Int) = hi - lo := size_slice y lo hi lo0 (by omega) (by omega)
  have mn : Rs.imin (Int.ofNat (Rs.slice x lo hi).size) (Int.ofNat (Rs.slice y lo hi).size) = hi - lo := by
    show Rs.imin ((Rs.slice x lo hi).size : Int) ((Rs.slice y lo hi).size : Int) = _
    rw [su, sv]; exact min_self' _
  have rows : ∀ j : Int, lo ≤ j → j < cs.size → Rs.idx x j = Rs.idx cs j := by
    intro j j0 j1
    have := h3 j (by omega) j1
    rwa [if_neg (by omega)] at this
  have hc : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg c0.le
  refine .inr (then_ (fun r => r.1.size = c.toNat ∧ r.2.size = c.toNat ∧ ∀ s : Int, 0 ≤ s → s < hi - lo →
      Rs.idx r.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).x - self.frame.x0 ∧
        Rs.idx r.2 s = self.frame.to_meter * (Rs.idx cs (lo + s)).y - self.frame.y0) ?_ ?_)
  · refine array_inv _ _ _ (P := fun i (r : Array ℝ × Array ℝ) => r.1.size = c.toNat ∧ r.2.size = c.toNat ∧
      ∀ s : Int, 0 ≤ s → s < i →
        Rs.idx r.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).x - self.frame.x0 ∧
          Rs.idx r.2 s = self.frame.to_meter * (Rs.idx cs (lo + s)).y - self.frame.y0)
      (Q := fun r : Array ℝ × Array ℝ => r.1.size = c.toNat ∧ r.2.size = c.toNat ∧ ∀ s : Int, 0 ≤ s → s < hi - lo →
        Rs.idx r.1 s = self.frame.to_meter * (Rs.idx cs (lo + s)).x - self.frame.x0 ∧
          Rs.idx r.2 s = self.frame.to_meter * (Rs.idx cs (lo + s)).y - self.frame.y0) ?_ ?_ ?_
    · exact ⟨by simp, by simp, fun s _ _ => by omega⟩
    · rintro r ⟨p, q, h⟩
      refine ⟨p, q, fun s s0 s1 => h s s0 ?_⟩
      simp only [Array.size_mapIdx]
      omega
    rintro i hi' ⟨ox, oy⟩ ⟨a1, a2, a4⟩
    dsimp only at a1 a2 a4 ⊢
    have hi2 : (i : Int) < hi - lo := by
      simp only [Array.size_mapIdx] at hi'
      omega
    have ex : (Rs.slice x lo hi)[i]'(by omega) = Rs.idx cs (lo + i) := by
      have := idx_slice x lo hi i lo0 (by omega) (by omega) (by omega)
      rw [rows (lo + i) (by omega) (by omega)] at this
      rw [← this]; simp [Rs.idx, Array.getD, show i < (Rs.slice x lo hi).size by omega]
    simp only [Array.getElem_mapIdx, ex]
    refine .inr ⟨_, rfl, by simp only [setIdx_size]; exact a1, by simp only [setIdx_size]; exact a2, fun s s0 s1 => ?_⟩
    push_cast at s1
    dsimp only
    rw [idx_setIdx _ _ _ _ (by omega) s0 (by omega), idx_setIdx _ _ _ _ (by omega) s0 (by omega)]
    by_cases q : (i : Int) = s
    · rw [if_pos q, if_pos q, q]; exact ⟨rfl, rfl⟩
    · rw [if_neg q, if_neg q]
      exact a4 s s0 (by omega)
  rintro ⟨ea, no⟩ ⟨a1, a2, a6⟩
  dsimp only at a1 a2 a6 ⊢
  have cnt : Int.ofNat (Rs.slice x lo hi).size = hi - lo := su
  rw [mn, cnt]
  have rep : (Array.replicate c.toNat (0.0 : ℝ)).size = c.toNat := by simp
  have cut : ∀ v : Array ℝ, v.size = c.toNat → ((Rs.slice v 0 (hi - lo)).size : Int) = hi - lo := by
    intro v hv
    have := size_slice v 0 (hi - lo) le_rfl (by omega) (by omega)
    omega
  have c1 := cut ea a1
  have c2 := cut no a2
  have c3 := cut _ rep
  obtain ⟨d1, d2, d3⟩ := hbatch (Rs.slice ea 0 (hi - lo)) (Rs.slice no 0 (hi - lo)) (Rs.slice (Array.replicate c.toNat 0.0) 0 (hi - lo))
    (Rs.slice (Array.replicate c.toNat 0.0) 0 (hi - lo)) (by omega) (by omega) (by omega) (by omega)
  generalize bi (Rs.slice ea 0 (hi - lo)) (Rs.slice no 0 (hi - lo)) (Rs.slice (Array.replicate c.toNat 0.0) 0 (hi - lo))
    (Rs.slice (Array.replicate c.toNat 0.0) 0 (hi - lo)) = deg at d1 d2 d3 ⊢
  have run : ∀ s : Int, 0 ≤ s → s < hi - lo → Classic.inverse self (Rs.idx cs (lo + s)) =
      .ok { x := Gen.angle.adjlon (Rs.toRadians (Rs.idx (Rs.blit (Array.replicate c.toNat 0.0) 0 deg.1) s) + self.frame.from_greenwich + self.frame.lam0),
            y := if self.frame.geoc = true then
                geographic_to_geocentric (Rs.toRadians (Rs.idx (Rs.blit (Array.replicate c.toNat 0.0) 0 deg.2) s)) self.frame.factor_one_es
              else Rs.toRadians (Rs.idx (Rs.blit (Array.replicate c.toNat 0.0) 0 deg.2) s),
            z := self.frame.vto_meter * (Rs.idx cs (lo + s)).z - self.frame.z0, t := (Rs.idx cs (lo + s)).t } := by
    intro s s0 s1
    have g := d3 s s0 (by omega)
    rw [idx_slice ea _ _ _ le_rfl (by omega) s0 (by omega), idx_slice no _ _ _ le_rfl (by omega) s0 (by omega), zero_add,
      (a6 s s0 s1).1, (a6 s s0 s1).2] at g
    have back : ∀ v : Array ℝ, (v.size : Int) = hi - lo → Rs.idx (Rs.blit (Array.replicate c.toNat (0.0 : ℝ)) 0 v) s = Rs.idx v s := by
      intro v hv
      rw [idx_blit _ _ _ _ le_rfl (by omega) s0, if_pos (by omega), sub_zero]
    rw [back deg.1 (by omega), back deg.2 (by omega), g.1, g.2]
    unfold Classic.inverse
    have nan : ∀ v : ℝ, Num.isNan v = false := fun _ => rfl
    simp only [nan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, hk, hover, not_false_eq_true, if_true, bind, Except.bind]
    cases self.frame.geoc <;> simp [pure, Except.pure]
  generalize Rs.blit (Array.replicate c.toNat (0.0 : ℝ)) 0 deg.1 = lon at run ⊢
  generalize Rs.blit (Array.replicate c.toNat (0.0 : ℝ)) 0 deg.2 = lat at run ⊢
  refine then_ (fun r => r.2 = y ∧ r.1.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
    if (lo ≤ j ∧ j < hi) ∧ Rs.idx y j = none then Classic.inverse self (Rs.idx cs j) = .ok (Rs.idx r.1 j)
    else Rs.idx r.1 j = Rs.idx x j) ?_ ?_
  · refine range_inv 0 _ (by omega) (x, y) _ (P := fun i r => r.2 = y ∧ r.1.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      if (lo ≤ j ∧ j < lo + i) ∧ Rs.idx y j = none then Classic.inverse self (Rs.idx cs j) = .ok (Rs.idx r.1 j)
      else Rs.idx r.1 j = Rs.idx x j)
      (Q := fun r => r.2 = y ∧ r.1.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      if (lo ≤ j ∧ j < hi) ∧ Rs.idx y j = none then Classic.inverse self (Rs.idx cs j) = .ok (Rs.idx r.1 j)
      else Rs.idx r.1 j = Rs.idx x j) ?_ ?_ ?_
    · exact ⟨rfl, h1, fun j _ _ => by rw [if_neg (by omega)]⟩
    · rintro r ⟨o, p, q⟩
      rw [show lo + (hi - lo) = hi by ring] at q
      exact ⟨o, p, q⟩
    rintro i ⟨r, w⟩ i0 i1 ⟨o, p, q⟩
    dsimp only at o p q ⊢
    subst o
    have pz : (r.size : Int) = cs.size := by rw [p]
    rw [idx_slice w _ _ _ lo0 (by omega) i0 (by omega)]
    cases hf : Rs.idx w (lo + i) with
    | some e =>
      rw [if_pos (by rfl)]
      refine .inr ⟨_, rfl, rfl, p, fun j j0 j1 => ?_⟩
      have old := q j j0 j1
      dsimp only
      by_cases e' : j = lo + i
      · subst e'; rw [if_neg (by simp [hf])] at old ⊢; exact old
      · by_cases g : lo ≤ j ∧ j < lo + i
        · simpa only [g, show lo ≤ j ∧ j < lo + (i + 1) by omega] using old
        · simpa only [g, show ¬ (lo ≤ j ∧ j < lo + (i + 1)) by omega] using old
    | none =>
      rw [if_neg (by simp)]
      have ho := run i i0 i1
      have fin : ∀ v : Coord ℝ, Classic.inverse self (Rs.idx cs (lo + i)) = .ok v →
          (Rs.blit r lo (Rs.setIdx (Rs.slice r lo hi) i v)).size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
          if (lo ≤ j ∧ j < lo + (i + 1)) ∧ Rs.idx w j = none then
            Classic.inverse self (Rs.idx cs j) = .ok (Rs.idx (Rs.blit r lo (Rs.setIdx (Rs.slice r lo hi) i v)) j)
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
      have ht : Rs.idx (Rs.slice r lo hi) i = Rs.idx cs (lo + i) := by
        have old := q (lo + i) (by omega) (by omega)
        rw [if_neg (by omega)] at old
        rw [idx_slice r _ _ _ lo0 (by omega) i0 (by omega), old, rows (lo + i) (by omega) (by omega)]
      rw [ht]
      cases hge : self.frame.geoc <;>
        · rw [hge] at ho
          simp only [Bool.false_eq_true, if_true, if_false] at ho ⊢
          exact .inr ⟨_, rfl, rfl, fin _ ho⟩
  rintro ⟨r, w⟩ ⟨o, p, q⟩
  dsimp only at o p q ⊢
  subst o
  refine ⟨_, rfl, rfl, p, fun j j0 j1 => ?_⟩
  dsimp only
  have old := h3 j j0 j1
  have new := q j j0 j1
  rw [e1]
  by_cases c1 : j < lo
  · rw [if_pos c1] at old
    rw [if_neg (by omega)] at new
    rwa [if_pos (by omega), new]
  rw [if_neg c1] at old
  by_cases c2 : j < hi
  · rw [if_pos (by omega)]
    unfold Treated
    cases hf : Rs.idx w j with
    | some e =>
      rw [if_neg (by simp [hf]), old] at new
      simp [new]
    | none =>
      rw [if_pos ⟨by omega, hf⟩] at new
      simp [new]
  · rw [if_neg (by omega)] at new
    rw [if_neg (by omega), new]; exact old

end ProjModel.ClassicInverse
