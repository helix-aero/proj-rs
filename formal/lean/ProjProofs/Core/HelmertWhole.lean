import ProjProofs.Core.CartWhole
import ProjModel.Gen.engine.datum_ops.helmert_batch.s01

/-! # The batch of a Helmert transformation on any number of points -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace ProjModel.HelmertWhole

open LotC BatchLoops SliceWhole CartWhole Gen.engine Gen.engine.datum_ops.helmert_batch

theorem chunk_size {A : Type} (v : Array A) (c : Int) (hc : 0 < c) : ((Rs.chunksUp v c).size : Int) = ((v.size : Int) + c - 1) / c := by
  unfold Rs.chunksUp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
  have n0 : 1 ≤ n := by exact_mod_cast hc
  simp only [Array.size_map, Array.size_range, Int.toNat_natCast]
  rw [Int.natCast_div]
  congr 1
  omega

theorem chunk_get {A : Type} [Inhabited A] (v : Array A) (c k : Int) (hc : 0 < c) (k0 : 0 ≤ k) (k1 : k < ((v.size : Int) + c - 1) / c) :
    Rs.idx (Rs.chunksUp v c) k = Rs.slice v (k * c) (Rs.imin ((k + 1) * c) (Int.ofNat v.size)) := by
  have hs := chunk_size v c hc
  rw [idx_eq _ _ (by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le k0
  have h1 : (((m : Int) * (n : Int))).toNat = m * n := by rw [← Int.natCast_mul]; rfl
  have h2 : (Rs.imin (((m : Int) + 1) * (n : Int)) (Int.ofNat v.size)).toNat = min ((m + 1) * n) v.size := by
    have : ((m : Int) + 1) * (n : Int) = (((m + 1) * n : Nat) : Int) := by push_cast; ring
    rw [this, show Int.ofNat v.size = (v.size : Int) from rfl]; unfold Rs.imin; omega
  simp only [Rs.chunksUp, Rs.slice, Array.getElem_map, Array.getElem_range, Int.toNat_natCast, h1, h2]
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro i _ _; simp only [Array.getElem_extract]

/-- One point through the transformation, in metres, then in the unit of the step. -/
noncomputable def one (fixed : Fixed ℝ) (forward : Bool) (tm fr : ℝ) (c : Coord ℝ) : Coord ℝ :=
  if forward = true then
    let r := fixed.forward c.x c.y c.z
    { x := fr * r.1, y := fr * r.2.1, z := fr * r.2.2, t := c.t }
  else
    let r := fixed.inverse (tm * c.x) (tm * c.y) (tm * c.z)
    { x := r.1, y := r.2.1, z := r.2.2, t := c.t }

/-- The point written in slot `s`. -/
abbrev row (u : ℝ) (ox oy oz : Array ℝ) (s : Int) (t : ℝ) : Coord ℝ :=
  ⟨u * Rs.idx ox s, u * Rs.idx oy s, u * Rs.idx oz s, t⟩

/-- **A Helmert batch, on any number of points and in both directions**, is the transformation point by point; a point
already failed keeps its coordinates. -/
theorem helmert_whole (fixed : Fixed ℝ) (forward : Bool) (tm fr : ℝ) (cs : Array (Coord ℝ))
    (fs : Array (Option TransformError)) (hl : cs.size = fs.size) :
    let out := datum_ops.helmert_batch.run fixed forward tm fr cs fs
    out.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx out j = if Rs.idx fs j = none then one fixed forward tm fr (Rs.idx cs j) else Rs.idx cs j := by
  intro out
  subst out
  unfold datum_ops.helmert_batch.run
  dsimp only
  have c0 : (0 : Int) < CHUNK (α := ℝ) := by unfold CHUNK; norm_num
  generalize CHUNK (α := ℝ) = c at c0
  have hs : Int.ofNat (Rs.chunksUp fs c).size = ((cs.size : Int) + c - 1) / c := by rw [hl]; exact chunk_size fs c c0
  rw [hs]
  refine range_inv 0 _ ?_ cs _ (P := fun k s => s.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx s j = if j < k * c ∧ Rs.idx fs j = none then one fixed forward tm fr (Rs.idx cs j) else Rs.idx cs j)
    (Q := fun s => s.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx s j = if Rs.idx fs j = none then one fixed forward tm fr (Rs.idx cs j) else Rs.idx cs j) ?_ ?_ ?_
  · rw [show Int.ofNat cs.size = (cs.size : Int) from rfl, min_self' _]; exact Int.ediv_nonneg (by omega) c0.le
  · exact ⟨rfl, fun j j0 _ => by rw [if_neg (by omega)]⟩
  · rintro s ⟨h1, h3⟩
    refine ⟨h1, fun j j0 j1 => ?_⟩
    have := h3 j j0 j1
    rw [show Int.ofNat cs.size = (cs.size : Int) from rfl, min_self' _] at this
    have e := Int.lt_ediv_add_one_mul_self ((cs.size : Int) + c - 1) c0
    have e' : (((cs.size : Int) + c - 1) / c + 1) * c = ((cs.size : Int) + c - 1) / c * c + c := by ring
    simpa only [show j < ((cs.size : Int) + c - 1) / c * c by omega, true_and] using this
  rintro k x k0 k1 ⟨h1, h3⟩
  rw [show Int.ofNat cs.size = (cs.size : Int) from rfl, min_self' _] at k1
  have lo0 : 0 ≤ k * c := mul_nonneg k0 c0.le
  have e1 : (k + 1) * c = k * c + c := by ring
  have lo1 : k * c < cs.size := by
    have := Int.mul_le_of_le_ediv c0 (show k + 1 ≤ ((cs.size : Int) + c - 1) / c from k1)
    omega
  have hx : (Int.ofNat x.size) = (cs.size : Int) := by rw [h1]; rfl
  have hx' : (x.size : Int) = cs.size := hx
  rw [chunk_get fs c k c0 k0 (by rw [← hl]; exact k1), show Int.ofNat fs.size = (cs.size : Int) by rw [hl]; rfl]
  simp only [hx]
  generalize hhi : Rs.imin ((k + 1) * c) (cs.size : Int) = hi
  have hi1 : hi ≤ cs.size ∧ hi ≤ k * c + c ∧ k * c < hi ∧ (hi = k * c + c ∨ hi = cs.size) := by
    rw [← hhi, e1]; unfold Rs.imin; omega
  generalize hlo : k * c = lo at *
  have su : ((Rs.slice x lo hi).size : Int) = hi - lo := size_slice x lo hi lo0 (by omega) (by omega)
  have sv : ((Rs.slice fs lo hi).size : Int) = hi - lo := size_slice fs lo hi lo0 (by omega) (by omega)
  have mn : Rs.imin (Int.ofNat (Rs.slice x lo hi).size) (Int.ofNat (Rs.slice fs lo hi).size) = hi - lo := by
    show Rs.imin ((Rs.slice x lo hi).size : Int) ((Rs.slice fs lo hi).size : Int) = _
    rw [su, sv]; exact min_self' _
  have rows : ∀ j : Int, lo ≤ j → j < cs.size → Rs.idx x j = Rs.idx cs j := by
    intro j j0 j1
    have := h3 j (by omega) j1
    rwa [if_neg (by omega)] at this
  have hc : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg c0.le
  refine .inr (then_ (fun r => ∀ s : Int, 0 ≤ s → s < hi - lo →
      Rs.idx r.1 s = (if forward = true then (1.0 : ℝ) else tm) * (Rs.idx cs (lo + s)).x ∧
      Rs.idx r.2.1 s = (if forward = true then (1.0 : ℝ) else tm) * (Rs.idx cs (lo + s)).y ∧
        Rs.idx r.2.2 s = (if forward = true then (1.0 : ℝ) else tm) * (Rs.idx cs (lo + s)).z) ?_ ?_)
  · generalize (if forward = true then (1.0 : ℝ) else tm) = meter
    refine array_inv _ _ _ (P := fun i (r : Array ℝ × Array ℝ × Array ℝ) => r.1.size = c.toNat ∧ r.2.1.size = c.toNat ∧ r.2.2.size = c.toNat ∧
      ∀ s : Int, 0 ≤ s → s < i →
        Rs.idx r.1 s = meter * (Rs.idx cs (lo + s)).x ∧ Rs.idx r.2.1 s = meter * (Rs.idx cs (lo + s)).y ∧
          Rs.idx r.2.2 s = meter * (Rs.idx cs (lo + s)).z)
      (Q := fun r : Array ℝ × Array ℝ × Array ℝ => ∀ s : Int, 0 ≤ s → s < hi - lo →
        Rs.idx r.1 s = meter * (Rs.idx cs (lo + s)).x ∧ Rs.idx r.2.1 s = meter * (Rs.idx cs (lo + s)).y ∧
          Rs.idx r.2.2 s = meter * (Rs.idx cs (lo + s)).z) ?_ ?_ ?_
    · exact ⟨by simp, by simp, by simp, fun s _ _ => by omega⟩
    · rintro r ⟨_, _, _, h⟩ s s0 s1
      refine h s s0 ?_
      simp only [Array.size_mapIdx]
      omega
    rintro i hi' ⟨ox, oy, oz⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    have hi2 : (i : Int) < hi - lo := by
      simp only [Array.size_mapIdx] at hi'
      omega
    have ex : (Rs.slice x lo hi)[i]'(by omega) = Rs.idx cs (lo + i) := by
      have := idx_slice x lo hi i lo0 (by omega) (by omega) (by omega)
      rw [rows (lo + i) (by omega) (by omega)] at this
      rw [← this]; simp [Rs.idx, Array.getD, show i < (Rs.slice x lo hi).size by omega]
    simp only [Array.getElem_mapIdx, ex]
    refine .inr ⟨_, rfl, by simp only [setIdx_size]; exact a1, by simp only [setIdx_size]; exact a2,
      by simp only [setIdx_size]; exact a3, fun s s0 s1 => ?_⟩
    push_cast at s1
    dsimp only
    rw [idx_setIdx _ _ _ _ (by omega) s0 (by omega), idx_setIdx _ _ _ _ (by omega) s0 (by omega),
      idx_setIdx _ _ _ _ (by omega) s0 (by omega)]
    by_cases q : (i : Int) = s
    · rw [if_pos q, if_pos q, if_pos q, q]; exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg q, if_neg q, if_neg q]
      exact a4 s s0 (by omega)
  rintro ⟨la, ph, he⟩ a6
  dsimp only at a6 ⊢
  have fill : ∀ (u : ℝ) (ox oy oz : Array ℝ), (∀ j : Int, lo ≤ j → j < hi →
      one fixed forward tm fr (Rs.idx cs j) = row u ox oy oz (j - lo) (Rs.idx cs j).t) →
      ∀ r : Array (Coord ℝ), (r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
        Rs.idx r j = if (lo ≤ j ∧ j < hi) ∧ Rs.idx fs j = none then row u ox oy oz (j - lo) (Rs.idx cs j).t else Rs.idx x j) →
      r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
        Rs.idx r j = if j < (k + 1) * c ∧ Rs.idx fs j = none then one fixed forward tm fr (Rs.idx cs j) else Rs.idx cs j := by
    rintro u ox oy oz hu r ⟨p, q⟩
    refine ⟨p, fun j j0 j1 => ?_⟩
    rw [q j j0 j1, e1]
    have old := h3 j j0 j1
    by_cases hf : Rs.idx fs j = none
    · by_cases c1 : j < lo
      · rw [if_neg (by omega), if_pos ⟨by omega, hf⟩, old, if_pos ⟨c1, hf⟩]
      · rw [if_neg (by omega)] at old
        by_cases c2 : j < hi
        · rw [if_pos ⟨⟨by omega, c2⟩, hf⟩, if_pos ⟨by omega, hf⟩, hu j (by omega) c2]
        · rw [if_neg (by omega), if_neg (by omega), old]
    · rw [if_neg (by simp [hf]), if_neg (by simp [hf]), old, if_neg (by simp [hf])]
  have loop : ∀ (u : ℝ) (ox oy oz : Array ℝ), ∀ out, out = Id.run (forIn (Rs.rangeI 0 (hi - lo)) x fun s r =>
      (if (Rs.idx (Rs.slice fs lo hi) s).isNone = true then
        pure (ForInStep.yield (Rs.blit r lo (Rs.setIdx (Rs.slice r lo hi) s
          (row u ox oy oz s (Rs.idx (Rs.slice r lo hi) s).t))))
      else pure (ForInStep.yield r) : Id _)) →
      out.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
        Rs.idx out j = if (lo ≤ j ∧ j < hi) ∧ Rs.idx fs j = none then row u ox oy oz (j - lo) (Rs.idx cs j).t else Rs.idx x j := by
    rintro u ox oy oz out rfl
    refine range_inv 0 _ (by omega) x _ (P := fun i r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx r j = if (lo ≤ j ∧ j < lo + i) ∧ Rs.idx fs j = none then
        row u ox oy oz (j - lo) (Rs.idx cs j).t else Rs.idx x j)
      (Q := fun r => r.size = cs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      Rs.idx r j = if (lo ≤ j ∧ j < hi) ∧ Rs.idx fs j = none then
        row u ox oy oz (j - lo) (Rs.idx cs j).t else Rs.idx x j) ?_ ?_ ?_
    · exact ⟨h1, fun j _ _ => by rw [if_neg (by omega)]⟩
    · rintro r ⟨p, q⟩
      rw [show lo + (hi - lo) = hi by ring] at q
      exact ⟨p, q⟩
    rintro i r i0 i1 ⟨p, q⟩
    have pz : (r.size : Int) = cs.size := by rw [p]
    rw [idx_slice fs _ _ _ lo0 (by omega) i0 (by omega)]
    cases hf : Rs.idx fs (lo + i) with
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
        rw [if_pos rfl, if_pos ⟨by omega, hf⟩, q _ j0 j1, if_neg (by omega), rows (lo + i) (by omega) (by omega),
          show lo + i - lo = i by ring]
      · rw [if_neg e', q j j0 j1]
        by_cases g : lo ≤ j ∧ j < lo + i
        · simp only [g, show lo ≤ j ∧ j < lo + (i + 1) by omega]
        · simp only [g, show ¬ (lo ≤ j ∧ j < lo + (i + 1)) by omega]
  rw [mn]
  cases hw : forward with
  | true =>
    simp only [hw, if_true] at a6 fill ⊢
    refine then_ (fun r => ∀ s : Int, 0 ≤ s → s < (Rs.slice x lo hi).size → (Rs.idx r.1 s, Rs.idx r.2.1 s, Rs.idx r.2.2 s) =
        Forward.point ⟨fixed⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) ?_ ?_
    · exact slots3 (Rs.slice x lo hi).size c.toNat (by omega)
        (fun s => Forward.point ⟨fixed⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) _ _ _ (by simp) (by simp) (by simp)
    rintro ⟨ox, oy, oz⟩ b1
    refine ⟨_, rfl, fill fr ox oy oz ?_ _ (loop fr ox oy oz _ rfl)⟩
    intro j j0 j1
    have b2 := b1 (j - lo) (by omega) (by omega)
    obtain ⟨g1, g2, g3⟩ := a6 (j - lo) (by omega) (by omega)
    rw [show lo + (j - lo) = j by ring] at g1 g2 g3
    rw [g1, g2, g3] at b2
    have l1 : ∀ v : ℝ, (1.0 : ℝ) * v = v := fun v => by norm_num
    simp only [l1] at b2
    unfold Forward.point at b2
    simp only [one, if_true, ← b2, row]
  | false =>
    simp only [hw, Bool.false_eq_true, if_false] at a6 fill ⊢
    refine then_ (fun r => ∀ s : Int, 0 ≤ s → s < (Rs.slice x lo hi).size → (Rs.idx r.1 s, Rs.idx r.2.1 s, Rs.idx r.2.2 s) =
        Inverse.point ⟨fixed⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) ?_ ?_
    · exact slots3 (Rs.slice x lo hi).size c.toNat (by omega)
        (fun s => Inverse.point ⟨fixed⟩ (Rs.idx la s) (Rs.idx ph s) (Rs.idx he s)) _ _ _ (by simp) (by simp) (by simp)
    rintro ⟨ox, oy, oz⟩ b1
    refine ⟨_, rfl, fill 1.0 ox oy oz ?_ _ (loop 1.0 ox oy oz _ rfl)⟩
    intro j j0 j1
    have b2 := b1 (j - lo) (by omega) (by omega)
    obtain ⟨g1, g2, g3⟩ := a6 (j - lo) (by omega) (by omega)
    rw [show lo + (j - lo) = j by ring] at g1 g2 g3
    rw [g1, g2, g3] at b2
    have l1 : ∀ v : ℝ, (1.0 : ℝ) * v = v := fun v => by norm_num
    unfold Inverse.point at b2
    simp only [one, Bool.false_eq_true, if_false, ← b2, row, l1]

end ProjModel.HelmertWhole
