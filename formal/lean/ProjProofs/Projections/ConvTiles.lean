import ProjProofs.Projections.GridshiftTiles
import ProjProofs.Projections.GridGeometry
import ProjModel.Gen.projections.gridshift.tiles.s04

/-! # `gridshift/tiles`: a located sample is inside the buffer of its chunk, also in a partial last tile or strip -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift.tiles

open LotC

/-- The pixel of a located sample is inside the part of its chunk that is in the image, and its place in the chunk
is counted with rows `tile_w` apart. -/
theorem ConvK2.locate_in_data (g : Geometry) (hg : g.Sane) (hbig : g.tile_w * g.tile_h * g.chunk_spp ≤ 2 ^ 64 - 1)
    (x y s : ℤ) (hx : 0 ≤ x) (hxw : x < g.width) (hy : 0 ≤ y) (hyh : y < g.height) (hs : 0 ≤ s) (r : ℤ × ℤ)
    (h : g.locate (α := ℝ) x y s = some r) :
    g.plane_tile (α := ℝ) r.1 = y / g.tile_h * g.across + x / g.tile_w ∧
    x % g.tile_w < (g.data_dims (α := ℝ) (g.plane_tile (α := ℝ) r.1)).1 ∧
    y % g.tile_h < (g.data_dims (α := ℝ) (g.plane_tile (α := ℝ) r.1)).2 ∧
    r.2 = (match g.storage with
      | .Chunky => (y % g.tile_h * g.tile_w + x % g.tile_w) * g.spp + s
      | .Separate => y % g.tile_h * g.tile_w + x % g.tile_w) := by
  obtain ⟨hs2, e⟩ := locate_eq g hg x y s hx hy r h
  obtain ⟨t1, t2⟩ := hg.tile
  obtain ⟨down, p1, p2⟩ := hg.plane
  have c0 : 0 ≤ x / g.tile_w := Int.ediv_nonneg hx t1.le
  have c1 : x / g.tile_w < g.across := Int.ediv_lt_of_lt_mul t1 (lt_of_lt_of_le hxw hg.across.1)
  have r0 : 0 ≤ y / g.tile_h := Int.ediv_nonneg hy t2.le
  have r1 : y / g.tile_h < down := Int.ediv_lt_of_lt_mul t2 (lt_of_lt_of_le hyh p2)
  have k1 := two_digits c0 c1 r0 r1
  rw [mul_comm down, ← p1] at k1
  have hpt : g.plane_tile (α := ℝ) r.1 = y / g.tile_h * g.across + x / g.tile_w := by
    unfold Geometry.plane_tile
    cases hst : g.storage with
    | Chunky =>
      simp only [hst] at e
      rw [e]
      exact (Int.tmod_eq_emod_of_nonneg k1.1).trans (Int.emod_eq_of_lt k1.1 k1.2)
    | Separate =>
      simp only [hst] at e
      rw [e]
      have q : 0 ≤ s * g.per_plane := mul_nonneg hs (by linarith [k1.1, k1.2])
      simp only []
      rw [Int.tmod_eq_emod_of_nonneg (add_nonneg q k1.1), Int.add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt k1.1 k1.2
  have across0 := hg.across.2
  have em : (y / g.tile_h * g.across + x / g.tile_w).tmod g.across = x / g.tile_w := by
    rw [Int.tmod_eq_emod_of_nonneg k1.1, Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt c0 c1
  have ed : (y / g.tile_h * g.across + x / g.tile_w).tdiv g.across = y / g.tile_h := by
    rw [Int.tdiv_eq_ediv_of_nonneg k1.1, Int.add_comm, Int.add_mul_ediv_right _ _ across0.ne',
      Int.ediv_eq_zero_of_lt c0 c1, zero_add]
  have chs : 0 < g.chunk_spp := by
    rw [hg.chunk]; cases g.storage
    · exact hg.spp
    · exact one_pos
  have big : g.tile_w * g.tile_h ≤ 2 ^ 64 - 1 := by
    nlinarith [mul_pos t1 t2]
  have bw : g.tile_w ≤ 2 ^ 64 - 1 := by nlinarith
  have bh : g.tile_h ≤ 2 ^ 64 - 1 := by nlinarith
  have i1 := Int.emod_lt_of_pos x t1
  have j1 := Int.emod_lt_of_pos y t2
  have ix : x % g.tile_w < g.width - x / g.tile_w * g.tile_w := by
    have := Int.mul_ediv_add_emod x g.tile_w
    rw [mul_comm] at this; omega
  have iy : y % g.tile_h < g.height - y / g.tile_h * g.tile_h := by
    have := Int.mul_ediv_add_emod y g.tile_h
    rw [mul_comm] at this; omega
  have i0 := Int.emod_nonneg x t1.ne'
  have j0 := Int.emod_nonneg y t2.ne'
  refine ⟨hpt, ?_, ?_, ?_⟩
  · rw [hpt]
    simp only [Geometry.data_dims, em, ed, Rs.imin, Rs.imax]
    omega
  · rw [hpt]
    simp only [Geometry.data_dims, em, ed, Rs.imin, Rs.imax]
    omega
  · rw [e]; cases g.storage <;> rfl

/-- The place of a sample is below the length that a read of its chunk must have, so the lookup never misses in a
chunk that was accepted: in tiles, and in strips of the image width, the last partial strip included. -/
theorem ConvK2.locate_lt_expected_len (g : Geometry) (hg : g.Sane)
    (hbig : g.tile_w * g.tile_h * g.chunk_spp ≤ 2 ^ 64 - 1) (hstrip : g.layout = .Strips → g.tile_w = g.width)
    (x y s : ℤ) (hx : 0 ≤ x) (hxw : x < g.width) (hy : 0 ≤ y) (hyh : y < g.height) (hs : 0 ≤ s) (r : ℤ × ℤ)
    (h : g.locate (α := ℝ) x y s = some r) :
    0 ≤ r.2 ∧ r.2 < g.expected_len (α := ℝ) (g.plane_tile (α := ℝ) r.1) := by
  obtain ⟨d0, d1, d2, d3⟩ := ConvK2.locate_in_data g hg hbig x y s hx hxw hy hyh hs r h
  obtain ⟨b1, b2, b3, b4⟩ := locate_bounds g hg x y s hx hxw hy hyh hs r h
  refine ⟨b3, ?_⟩
  unfold Geometry.expected_len
  cases hl : g.layout with
  | Tiles => exact b4
  | Strips =>
    have hw := hstrip hl
    obtain ⟨t1, t2⟩ := hg.tile
    have xw : x / g.tile_w = 0 := Int.ediv_eq_zero_of_lt hx (hw ▸ hxw)
    have xm : x % g.tile_w = x := Int.emod_eq_of_lt hx (hw ▸ hxw)
    have hs2 : s < g.spp := (locate_eq g hg x y s hx hy r h).1
    have dw : (g.data_dims (α := ℝ) (g.plane_tile (α := ℝ) r.1)).1 = g.tile_w := by
      have le : (g.data_dims (α := ℝ) (g.plane_tile (α := ℝ) r.1)).1 ≤ g.tile_w := by
        simp only [Geometry.data_dims, Rs.imin, Rs.imax]; omega
      have big : g.tile_w ≤ 2 ^ 64 - 1 := by
        have chs : 0 < g.chunk_spp := by
          rw [hg.chunk]; cases g.storage
          · exact hg.spp
          · exact one_pos
        have : g.tile_w * g.tile_h ≤ 2 ^ 64 - 1 := by nlinarith [mul_pos t1 t2]
        nlinarith
      have j0 := Int.emod_nonneg y t2.ne'
      have across0 := hg.across.2
      have r0 : 0 ≤ y / g.tile_h := Int.ediv_nonneg hy t2.le
      have em : (y / g.tile_h * g.across + 0).tmod g.across = 0 := by
        rw [add_zero, Int.tmod_eq_emod_of_nonneg (mul_nonneg r0 across0.le), Int.mul_emod_left]
      rw [d0, xw]
      simp only [Geometry.data_dims, em, Rs.imin, Rs.imax]
      omega
    have j0 := Int.emod_nonneg y t2.ne'
    have i0 := Int.emod_nonneg x t1.ne'
    have i1 := Int.emod_lt_of_pos x t1
    simp only []
    rw [dw]
    have hc := hg.chunk
    generalize (g.data_dims (α := ℝ) (g.plane_tile (α := ℝ) r.1)).2 = dh at d2 ⊢
    have key : y % g.tile_h * g.tile_w + x % g.tile_w < g.tile_w * dh := by
      nlinarith [mul_le_mul_of_nonneg_right (show y % g.tile_h + 1 ≤ dh by omega) t1.le]
    rw [d3, hc]
    cases hst : g.storage with
    | Chunky =>
      simp only []
      nlinarith [mul_le_mul_of_nonneg_right (show y % g.tile_h * g.tile_w + x % g.tile_w + 1 ≤ g.tile_w * dh by omega) hg.spp.le]
    | Separate =>
      simp only [mul_one]
      exact key

/-- `new` accepts strips only when they are as wide as the image. -/
theorem ConvK2.new_strips_width (size tile : ℤ × ℤ) (spp : ℤ) (storage : Storage) (g : Geometry) (hspp : 0 ≤ spp)
    (h : Geometry.new (α := ℝ) size tile .Strips spp storage = .ok g) : g.tile_w = g.width := by
  obtain ⟨n1, -, -, -, -, n6, -⟩ := Geometry.new_spec size tile .Strips spp storage g hspp h
  rw [n6, n1]
  by_contra hne
  unfold Geometry.new at h
  obtain ⟨a1, h1, h⟩ := bind_eq_ok h
  obtain ⟨a2, h2, h⟩ := bind_eq_ok h
  obtain ⟨a3, h3, h⟩ := bind_eq_ok h
  obtain ⟨a4, h4, h⟩ := bind_eq_ok h
  have e1 : a1 = size.1 := by
    split_ifs at h1 <;> cases h1; rfl
  have e3 : a3 = tile.1 := by
    split_ifs at h3 <;> cases h3; rfl
  subst e1 e3
  simp only [ne_eq, hne, not_false_eq_true, and_true, if_true] at h
  split_ifs at h <;> cases h

/-- For every geometry that `new` accepts and every sample of the image: the chunk found is one of the
`chunk_count` chunks of the file, and the place found is below the length a read of that chunk must have. -/
theorem ConvK2.sample_in_buffer (size tile : ℤ × ℤ) (layout : Layout) (spp : ℤ) (storage : Storage) (g : Geometry)
    (hspp : 0 ≤ spp) (h : Geometry.new (α := ℝ) size tile layout spp storage = .ok g)
    (n : ℤ) (hn : g.chunk_count (α := ℝ) = .ok n)
    (x y s : ℤ) (hx : 0 ≤ x) (hxw : x < size.1) (hy : 0 ≤ y) (hyh : y < size.2) (hs : 0 ≤ s) (r : ℤ × ℤ)
    (hr : g.locate (α := ℝ) x y s = some r) :
    0 ≤ r.1 ∧ r.1 < n ∧ 0 ≤ r.2 ∧ r.2 < g.expected_len (α := ℝ) (g.plane_tile (α := ℝ) r.1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ :=
    Geometry.new_spec size tile layout spp storage g hspp h
  have sane : g.Sane := ⟨p1, p2, p3, p4, p5, p6, p7⟩
  have hstrip : g.layout = .Strips → g.tile_w = g.width := by
    intro hl
    rw [n5] at hl
    subst hl
    exact ConvK2.new_strips_width size tile spp storage g hspp h
  rw [← n1] at hxw
  rw [← n2] at hyh
  obtain ⟨b1, b2, -, -⟩ := locate_bounds g sane x y s hx hxw hy hyh hs r hr
  obtain ⟨c1, c2⟩ := ConvK2.locate_lt_expected_len g sane p8 hstrip x y s hx hxw hy hyh hs r hr
  have en : n = g.per_plane * (match g.storage with | .Chunky => 1 | .Separate => g.spp) := by
    unfold Geometry.chunk_count Rs.okOr Rs.checkedI at hn
    simp only at hn
    split_ifs at hn with c
    · cases hn; try rfl
  exact ⟨b1, en ▸ b2, c1, c2⟩

/-! ## The lazy image -/

private theorem chop_keeps_spp (image out : ImageTiles) (file_size : Option ℤ)
    (h : chop_single_strip (α := ℝ) image file_size = .ok out) :
    out.spp = image.spp := by
  unfold chop_single_strip at h
  simp only [pure_bind] at h
  split_ifs at h
  all_goals first
    | (cases h; rfl)
    | (obtain ⟨a, h', -⟩ := bind_eq_ok h; cases h')

/-- A chunk accepted by `decode_coded` has exactly the length asked for. -/
theorem ConvK2.decode_coded_length (bytes : Array ℤ) (coded : Coded) (chunk : Chunk) (v : Array ℝ)
    (h : decode_coded (α := ℝ) bytes coded chunk = .ok v) : (v.size : ℤ) = chunk.len := by
  unfold decode_coded at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | skip
  all_goals
    cases h
    simp_all

/-- A successful read, raw or decoded here, returns as many samples as the chunk's place in the image asks for. -/
theorem ConvK2.read_length (l : LazyIfd ℝ) (c : ℤ) (v : Array ℝ)
    (h : l.read_raw c = .ok v ∨ ∃ coded, l.read_coded c coded = .ok v) :
    (v.size : ℤ) = l.geo.expected_len (α := ℝ) (l.geo.plane_tile (α := ℝ) c) := by
  rcases h with h | ⟨coded, h⟩
  · unfold LazyIfd.read_raw at h
    obtain ⟨bytes, -, h⟩ := bind_eq_ok h
    obtain ⟨vals, -, h⟩ := bind_eq_ok h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h with c1
    cases h
    exact not_not.mp c1
  · unfold LazyIfd.read_coded at h
    obtain ⟨bytes, -, h⟩ := bind_eq_ok h
    exact ConvK2.decode_coded_length _ _ _ _ h

/-- On an image that `LazyIfd::new` accepts, the chunk of every sample that `locate` finds has a place in the file and
a slot in `tiles`, and once that chunk is read, raw or by `decode_coded`, the sample is in it. -/
theorem ConvK2.lazy_sample_found (file : Gen.grid_file.GridFile ℝ) (image : ImageTiles) (l : LazyIfd ℝ)
    (hspp : 0 ≤ image.spp) (hnew : LazyIfd.new file image = .ok l)
    (x y s : ℤ) (hx : 0 ≤ x) (hxw : x < l.geo.width) (hy : 0 ≤ y) (hyh : y < l.geo.height) (hs : 0 ≤ s) (r : ℤ × ℤ)
    (hr : l.geo.locate (α := ℝ) x y s = some r) :
    0 ≤ r.1 ∧ r.1 < l.places.size ∧ r.1 < l.tiles.size ∧ 0 ≤ r.2 ∧
      ∀ v, (l.read_raw r.1 = .ok v ∨ ∃ coded, l.read_coded r.1 coded = .ok v) → r.2 < (v.size : ℤ) := by
  unfold LazyIfd.new at hnew
  obtain ⟨img, h1, hnew⟩ := bind_eq_ok hnew
  obtain ⟨geo, h2, hnew⟩ := bind_eq_ok hnew
  obtain ⟨n, h3, hnew⟩ := bind_eq_ok hnew
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hnew
  split_ifs at hnew with c
  cases hnew
  simp only at hxw hyh hr ⊢
  have spp0 : 0 ≤ img.spp := chop_keeps_spp image img _ h1 ▸ hspp
  obtain ⟨n1, n2, -⟩ := Geometry.new_spec img.size img.tile img.layout img.spp img.storage geo spp0 h2
  rw [n1] at hxw
  rw [n2] at hyh
  obtain ⟨b0, b1, b2, b3⟩ := ConvK2.sample_in_buffer img.size img.tile img.layout img.spp img.storage geo spp0 h2 n h3
    x y s hx hxw hy hyh hs r hr
  have cn : (img.places.size : ℤ) = n := not_not.mp c
  have n0 : 0 ≤ n := le_trans b0 b1.le
  refine ⟨b0, by omega, ?_, b2, fun v hv => ?_⟩
  · rw [Array.size_map, rangeI_size]; omega
  · have := ConvK2.read_length _ r.1 v hv
    simp only at this
    omega

end ProjModel.Gen.projections.gridshift.tiles
