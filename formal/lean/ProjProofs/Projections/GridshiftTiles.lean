import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.tiles.s00

/-! # `gridshift/tiles`: where a sample of a TIFF is, and what stays in memory -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift.tiles

open LotC

/-- What `Geometry::new` builds: tiles that cover the image, and shifts for the sizes that are powers of two. -/
structure Geometry.Sane (g : Geometry) : Prop where
  size : 0 < g.width ∧ 0 < g.height
  tile : 0 < g.tile_w ∧ 0 < g.tile_h
  across : g.width ≤ g.across * g.tile_w ∧ 0 < g.across
  plane : ∃ down, g.per_plane = g.across * down ∧ g.height ≤ down * g.tile_h
  shifts : ∀ a b, g.shifts = some (a, b) → 0 ≤ a ∧ 0 ≤ b ∧ g.tile_w = 2 ^ a.toNat ∧ g.tile_h = 2 ^ b.toNat
  spp : 0 < g.spp
  chunk : g.chunk_spp = match g.storage with | .Chunky => g.spp | .Separate => 1

theorem bitAnd_pow (x : ℤ) (k : ℕ) (h : 0 ≤ x) : Rs.bitAnd x (2 ^ k - 1) = x % 2 ^ k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  unfold Rs.bitAnd
  have : ((2 : ℤ) ^ k - 1).toNat = 2 ^ k - 1 := by
    have : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; omega
  rw [this, Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The chunk and the place in it are a division and its remainder, whichever way the code takes: by shifts when the
sizes are powers of two, by `/` when they are not. -/
theorem locate_norm (g : Geometry) (hg : g.Sane) (x y s : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g.locate (α := ℝ) x y s = if s ≥ g.spp then none else (do
      let t2 ← Rs.checkedI 0 (2 ^ 64 - 1) (y / g.tile_h * g.across)
      let tile ← Rs.checkedI 0 (2 ^ 64 - 1) (t2 + x / g.tile_w)
      let t5 ← Rs.checkedI 0 (2 ^ 64 - 1) (y % g.tile_h * g.tile_w)
      let within ← Rs.checkedI 0 (2 ^ 64 - 1) (t5 + x % g.tile_w)
      match g.storage with
      | .Chunky => do
        let t9 ← Rs.checkedI 0 (2 ^ 64 - 1) (within * g.spp)
        let t10 ← Rs.checkedI 0 (2 ^ 64 - 1) (t9 + s)
        some (tile, t10)
      | .Separate => do
        let t13 ← Rs.checkedI 0 (2 ^ 64 - 1) (s * g.per_plane)
        let t14 ← Rs.checkedI 0 (2 ^ 64 - 1) (t13 + tile)
        some (t14, within)) := by
  unfold Geometry.locate
  cases hs : g.shifts with
  | none =>
    have e1 : x - x / g.tile_w * g.tile_w = x % g.tile_w := by rw [Int.emod_def, mul_comm]
    have e2 : y - y / g.tile_h * g.tile_h = y % g.tile_h := by rw [Int.emod_def, mul_comm]
    simp only [Int.tdiv_eq_ediv_of_nonneg hx, Int.tdiv_eq_ediv_of_nonneg hy, e1, e2]
    rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨-, -, h1, h2⟩ := hg.shifts a b hs
    have e1 : Rs.shr x a = x / g.tile_w := by rw [h1]; rfl
    have e2 : Rs.shr y b = y / g.tile_h := by rw [h2]; rfl
    have e3 : Rs.bitAnd x (g.tile_w - 1) = x % g.tile_w := by rw [h1]; exact bitAnd_pow _ _ hx
    have e4 : Rs.bitAnd y (g.tile_h - 1) = y % g.tile_h := by rw [h2]; exact bitAnd_pow _ _ hy
    simp only [e1, e2, e3, e4]
    rfl

theorem locate_eq (g : Geometry) (hg : g.Sane) (x y s : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℤ × ℤ)
    (h : g.locate (α := ℝ) x y s = some r) :
    s < g.spp ∧ r = (match g.storage with
      | .Chunky => (y / g.tile_h * g.across + x / g.tile_w, (y % g.tile_h * g.tile_w + x % g.tile_w) * g.spp + s)
      | .Separate => (s * g.per_plane + (y / g.tile_h * g.across + x / g.tile_w), y % g.tile_h * g.tile_w + x % g.tile_w)) := by
  rw [locate_norm g hg x y s hx hy] at h
  by_cases hs : s ≥ g.spp
  · rw [if_pos hs] at h; cases h
  · rw [if_neg hs] at h
    refine ⟨not_le.mp hs, ?_⟩
    have ck : ∀ v w : ℤ, Rs.checkedI 0 (2 ^ 64 - 1) v = some w → w = v := by
      intro v w hv; unfold Rs.checkedI at hv; split_ifs at hv; cases hv; rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a2, h2, a3, h3, a5, h5, a6, h6, h⟩ := h
    obtain rfl := ck _ _ h2
    obtain rfl := ck _ _ h3
    obtain rfl := ck _ _ h5
    obtain rfl := ck _ _ h6
    cases hst : g.storage with
    | Chunky =>
      simp only [hst, Option.bind_eq_some_iff] at h
      obtain ⟨b2, k2, b3, k3, h⟩ := h
      obtain rfl := ck _ _ k2
      obtain rfl := ck _ _ k3
      cases h; rfl
    | Separate =>
      simp only [hst, Option.bind_eq_some_iff] at h
      obtain ⟨b2, k2, b3, k3, h⟩ := h
      obtain rfl := ck _ _ k2
      obtain rfl := ck _ _ k3
      cases h; rfl

theorem two_digits {a b n m : ℤ} (h0 : 0 ≤ b) (h1 : b < n) (ha : 0 ≤ a) (h2 : a < m) : 0 ≤ a * n + b ∧ a * n + b < m * n := by
  constructor
  · nlinarith
  · nlinarith

theorem two_digits_inj {a b a' b' n : ℤ} (h0 : 0 ≤ b) (h1 : b < n) (h0' : 0 ≤ b') (h1' : b' < n) (h : a * n + b = a' * n + b') :
    a = a' ∧ b = b' := by
  have hn : 0 < n := by omega
  have : a = a' := by
    rcases lt_trichotomy a a' with h2 | h2 | h2
    · nlinarith
    · exact h2
    · nlinarith
  subst this
  exact ⟨rfl, by omega⟩

/-- No sample of the image is looked for outside its chunk, nor in a chunk the file does not have: the tile is
below the number of chunks, the place below the size of a full tile. -/
theorem locate_bounds (g : Geometry) (hg : g.Sane) (x y s : ℤ) (hx : 0 ≤ x) (hxw : x < g.width) (hy : 0 ≤ y) (hyh : y < g.height)
    (hs : 0 ≤ s) (r : ℤ × ℤ) (h : g.locate (α := ℝ) x y s = some r) :
    0 ≤ r.1 ∧ r.1 < g.per_plane * (match g.storage with | .Chunky => 1 | .Separate => g.spp) ∧
      0 ≤ r.2 ∧ r.2 < g.tile_w * g.tile_h * g.chunk_spp := by
  obtain ⟨hs2, rfl⟩ := locate_eq g hg x y s hx hy r h
  obtain ⟨t1, t2⟩ := hg.tile
  obtain ⟨down, p1, p2⟩ := hg.plane
  have c0 : 0 ≤ x / g.tile_w := Int.ediv_nonneg hx t1.le
  have c1 : x / g.tile_w < g.across := Int.ediv_lt_of_lt_mul t1 (lt_of_lt_of_le hxw hg.across.1)
  have r0 : 0 ≤ y / g.tile_h := Int.ediv_nonneg hy t2.le
  have r1 : y / g.tile_h < down := Int.ediv_lt_of_lt_mul t2 (lt_of_lt_of_le hyh p2)
  have i0 := Int.emod_nonneg x t1.ne'
  have i1 := Int.emod_lt_of_pos x t1
  have j0 := Int.emod_nonneg y t2.ne'
  have j1 := Int.emod_lt_of_pos y t2
  have k1 := two_digits c0 c1 r0 r1
  have k2 := two_digits i0 i1 j0 j1
  have hc := hg.chunk
  cases hst : g.storage with
  | Chunky =>
    rw [hst] at hc
    simp only at hc ⊢
    have k3 := two_digits hs hs2 k2.1 k2.2
    rw [hc, p1]
    refine ⟨k1.1, by linarith [k1.2, mul_comm down g.across], k3.1, by linarith [k3.2, mul_comm g.tile_h g.tile_w ▸ k3.2]⟩
  | Separate =>
    rw [hst] at hc
    simp only at hc ⊢
    rw [← p1.trans (mul_comm _ _)] at k1
    have k3 := two_digits k1.1 k1.2 hs hs2
    rw [hc]
    refine ⟨k3.1, by linarith [k3.2, mul_comm g.spp g.per_plane], k2.1, by linarith [k2.2, mul_comm g.tile_h g.tile_w]⟩

/-- Two samples never share a place. -/
theorem locate_injective (g : Geometry) (hg : g.Sane) (x y s x' y' s' : ℤ) (hx : 0 ≤ x) (hxw : x < g.width) (hy : 0 ≤ y) (hyh : y < g.height)
    (hs : 0 ≤ s) (hx' : 0 ≤ x') (hxw' : x' < g.width) (hy' : 0 ≤ y') (hyh' : y' < g.height) (hs' : 0 ≤ s') (r : ℤ × ℤ)
    (h : g.locate (α := ℝ) x y s = some r) (h' : g.locate (α := ℝ) x' y' s' = some r) : x = x' ∧ y = y' ∧ s = s' := by
  obtain ⟨hs2, e⟩ := locate_eq g hg x y s hx hy r h
  obtain ⟨hs2', e'⟩ := locate_eq g hg x' y' s' hx' hy' r h'
  obtain ⟨t1, t2⟩ := hg.tile
  obtain ⟨down, p1, p2⟩ := hg.plane
  have c (x : ℤ) (hx : 0 ≤ x) (hxw : x < g.width) : 0 ≤ x / g.tile_w ∧ x / g.tile_w < g.across :=
    ⟨Int.ediv_nonneg hx t1.le, Int.ediv_lt_of_lt_mul t1 (lt_of_lt_of_le hxw hg.across.1)⟩
  have ro (y : ℤ) (hy : 0 ≤ y) (hyh : y < g.height) : 0 ≤ y / g.tile_h ∧ y / g.tile_h < down :=
    ⟨Int.ediv_nonneg hy t2.le, Int.ediv_lt_of_lt_mul t2 (lt_of_lt_of_le hyh p2)⟩
  have m (x : ℤ) : 0 ≤ x % g.tile_w ∧ x % g.tile_w < g.tile_w := ⟨Int.emod_nonneg x t1.ne', Int.emod_lt_of_pos x t1⟩
  have fin (h1 : y / g.tile_h * g.across + x / g.tile_w = y' / g.tile_h * g.across + x' / g.tile_w)
      (h2 : y % g.tile_h * g.tile_w + x % g.tile_w = y' % g.tile_h * g.tile_w + x' % g.tile_w) : x = x' ∧ y = y' := by
    obtain ⟨a1, a2⟩ := two_digits_inj (c x hx hxw).1 (c x hx hxw).2 (c x' hx' hxw').1 (c x' hx' hxw').2 h1
    obtain ⟨b1, b2⟩ := two_digits_inj (m x).1 (m x).2 (m x').1 (m x').2 h2
    have ex := Int.mul_ediv_add_emod x g.tile_w
    have ex' := Int.mul_ediv_add_emod x' g.tile_w
    have ey := Int.mul_ediv_add_emod y g.tile_h
    have ey' := Int.mul_ediv_add_emod y' g.tile_h
    rw [a2, b2] at ex
    rw [a1, b1] at ey
    exact ⟨ex.symm.trans ex', ey.symm.trans ey'⟩
  rw [e'] at e
  cases hst : g.storage with
  | Chunky =>
    simp only [hst, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := two_digits_inj hs' hs2' hs hs2 e.2
    have := fin e.1.symm e1.symm
    exact ⟨this.1, this.2, e2.symm⟩
  | Separate =>
    simp only [hst, Prod.mk.injEq] at e
    have k (x y : ℤ) (hx : 0 ≤ x) (hxw : x < g.width) (hy : 0 ≤ y) (hyh : y < g.height) := two_digits (c x hx hxw).1 (c x hx hxw).2 (ro y hy hyh).1 (ro y hy hyh).2
    rw [← p1.trans (mul_comm _ _)] at k
    obtain ⟨e1, e2⟩ := two_digits_inj (k x' y' hx' hxw' hy' hyh').1 (k x' y' hx' hxw' hy' hyh').2 (k x y hx hxw hy hyh).1 (k x y hx hxw hy hyh).2 e.1
    have := fin e2.symm e.2.symm
    exact ⟨this.1, this.2, e1.symm⟩

/-- Every sample of an image whose sizes fit in 64 bits is found: `none` never hides a sample of the file. -/
theorem locate_total (g : Geometry) (hg : g.Sane) (x y s : ℤ) (hx : 0 ≤ x) (hxw : x < g.width) (hy : 0 ≤ y) (hyh : y < g.height)
    (hs : 0 ≤ s) (hs2 : s < g.spp) (h1 : g.per_plane * g.spp ≤ 2 ^ 64 - 1) (h2 : g.tile_w * g.tile_h * g.spp ≤ 2 ^ 64 - 1) :
    (g.locate (α := ℝ) x y s).isSome = true := by
  obtain ⟨t1, t2⟩ := hg.tile
  obtain ⟨down, p1, p2⟩ := hg.plane
  have c0 : 0 ≤ x / g.tile_w := Int.ediv_nonneg hx t1.le
  have c1 : x / g.tile_w < g.across := Int.ediv_lt_of_lt_mul t1 (lt_of_lt_of_le hxw hg.across.1)
  have r0 : 0 ≤ y / g.tile_h := Int.ediv_nonneg hy t2.le
  have r1 : y / g.tile_h < down := Int.ediv_lt_of_lt_mul t2 (lt_of_lt_of_le hyh p2)
  have i0 := Int.emod_nonneg x t1.ne'
  have i1 := Int.emod_lt_of_pos x t1
  have j0 := Int.emod_nonneg y t2.ne'
  have j1 := Int.emod_lt_of_pos y t2
  have k1 := two_digits c0 c1 r0 r1
  have k2 := two_digits i0 i1 j0 j1
  rw [← p1.trans (mul_comm _ _)] at k1
  have k3 := two_digits hs hs2 k2.1 k2.2
  have k4 := two_digits k1.1 k1.2 hs hs2
  have hsp := hg.spp
  have ck : ∀ v : ℤ, 0 ≤ v → v ≤ 2 ^ 64 - 1 → Rs.checkedI 0 (2 ^ 64 - 1) v = some v := by
    intro v a b; unfold Rs.checkedI; rw [if_pos ⟨a, b⟩]
  have q1 : 0 ≤ y / g.tile_h * g.across := mul_nonneg r0 hg.across.2.le
  have q2 : 0 ≤ y % g.tile_h * g.tile_w := mul_nonneg j0 t1.le
  have q3 : 0 ≤ (y % g.tile_h * g.tile_w + x % g.tile_w) * g.spp := mul_nonneg k2.1 hsp.le
  have pp : g.per_plane ≤ g.per_plane * g.spp := by nlinarith [k1.1, k1.2]
  have pt : g.tile_h * g.tile_w ≤ g.tile_w * g.tile_h * g.spp := by nlinarith [mul_pos t1 t2]
  have q4 : 0 ≤ s * g.per_plane := mul_nonneg hs (by linarith [k1.1, k1.2])
  rw [locate_norm g hg x y s hx hy, if_neg (not_le.mpr hs2)]
  simp only [ck _ q1 (by linarith), ck _ k1.1 (by linarith), ck _ q2 (by linarith), ck _ k2.1 (by linarith), Option.bind_eq_bind, Option.bind_some]
  cases g.storage with
  | Chunky =>
    simp only [ck _ q3 (by nlinarith), ck _ k3.1 (by nlinarith), Option.bind_some, Option.isSome_some]
  | Separate =>
    simp only [ck _ q4 (by nlinarith), ck _ k4.1 (by nlinarith), Option.bind_some, Option.isSome_some]

/-! ## The chunks in memory -/

/-- What `Resident` counts is what it holds. -/
def Resident.Counted (r : Resident) : Prop := r.bytes = (r.order.toList.map Prod.snd).sum

/-- `admit` lets go of the oldest chunks only, in order, forgets none, and stops inside the budget or with the chunk
that has just come in alone. -/
theorem admit_spec (r : Resident) (chunk bytes budget : ℤ) (hr : r.Counted) (hsz : r.order.size < 1000000 - 1) :
    let out := r.admit (α := ℝ) chunk bytes budget
    out.2.Counted ∧
    (∃ gone, r.order.toList ++ [(chunk, bytes)] = gone ++ out.2.order.toList ∧ out.1.toList = gone.map Prod.fst) ∧
    0 < out.2.order.size ∧ (out.2.bytes ≤ budget ∨ out.2.order.toList = [(chunk, bytes)]) := by
  unfold Resident.admit
  simp only [id_bind]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : s.1.Counted ∧ (∃ gone, r.order.toList ++ [(chunk, bytes)] = gone ++ s.1.order.toList ∧ s.2.toList = gone.map Prod.fst) ∧
      0 < s.1.order.size ∧ (s.1.bytes ≤ budget ∨ s.1.order.toList = [(chunk, bytes)]) := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : Resident × Array ℤ => s.1.Counted ∧ (∃ gone, r.order.toList ++ [(chunk, bytes)] = gone ++ s.1.order.toList ∧ s.2.toList = gone.map Prod.fst) ∧
        0 < s.1.order.size)
      (fun s : Resident × Array ℤ => s.1.Counted ∧ (∃ gone, r.order.toList ++ [(chunk, bytes)] = gone ++ s.1.order.toList ∧ s.2.toList = gone.map Prod.fst) ∧
        0 < s.1.order.size ∧ (s.1.bytes ≤ budget ∨ s.1.order.toList = [(chunk, bytes)]))
      (fun s : Resident × Array ℤ => s.1.order.size) ?_ ?_ ?_
    · refine ⟨?_, ⟨[], by simp, by simp⟩, by simp⟩
      unfold Resident.Counted at hr ⊢
      simp [hr]
    · simp [Rs.loopFuel]; omega
    · rintro - ⟨⟨⟨l⟩, b⟩, ⟨d⟩⟩ ⟨a1, ⟨gone, a2, a3⟩, a4⟩
      simp only at a1 a2 a3 a4
      by_cases hc : b > budget ∧ (Int.ofNat (Array.mk l).size) > 1
      · right
        match l, hc with
        | (old, size) :: q :: l, hc =>
          refine ⟨(⟨⟨q :: l⟩, b - size⟩, ⟨d ++ [old]⟩), ?_, ⟨?_, ⟨gone ++ [(old, size)], ?_, ?_⟩, by simp⟩, by simp⟩
          · simp only [hc, not_true, if_false]
            have : ((l.length : ℤ) + 1 + 1).toNat = l.length + 1 + 1 := by omega
            simp [Rs.getO, Rs.slice, this]
          · unfold Resident.Counted at a1 ⊢
            simp at a1 ⊢; omega
          · simpa using a2
          · simp at a3 ⊢; exact a3
      · left
        refine ⟨(⟨⟨l⟩, b⟩, ⟨d⟩), by simp only [hc, not_false_eq_true, if_true, id_pure], a1, ⟨gone, a2, a3⟩, a4, ?_⟩
        by_cases hb : b ≤ budget
        · exact Or.inl hb
        · right
          have hl : l.length ≤ 1 := by
            by_contra hl
            exact hc ⟨not_le.mp hb, by simp; omega⟩
          match l, hl, a4, a2 with
          | [p], _, _, a2 =>
            have := congrArg List.getLast? a2
            simp at this
            simp [this]
  simp only [id_run, id_pure]
  exact key

end ProjModel.Gen.projections.gridshift.tiles
