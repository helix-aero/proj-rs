import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.s07

/-! # `vgridshift` with a GTX file: from the bytes of the file to the height -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Gtx

open Gen.projections.gridshift LotC

theorem x4_try_new_spec (d : Domain) (w s e n rx ry : ℝ) (ext : Extent ℝ) (h : Extent.try_new d w s e n rx ry = .ok ext) :
    (w < e ∧ s < n ∧ 1.0e-10 < rx ∧ 1.0e-10 < ry) ∧
    (d = .Geographic → |w| ≤ 4 * Real.pi ∧ |e| ≤ 4 * Real.pi ∧ |n| ≤ Real.pi + 1.0e-5 ∧ |s| ≤ Real.pi + 1.0e-5) ∧
    ext.west = w ∧ ext.south = s ∧ ext.east = e ∧ ext.north = n ∧ ext.res_x = rx ∧ ext.res_y = ry ∧
    ext.inv_x * rx = 1 ∧ ext.inv_y * ry = 1 ∧ (ext.geographic = true ↔ d = .Geographic) := by
  unfold Extent.try_new at h
  simp only [except_pure, except_throw, num_lt, num_le, num_gt, num_abs, num_pi, num_add, num_mul, num_div] at h
  split_ifs at h with c <;> cases h
  obtain ⟨⟨⟨⟨a, we⟩, sn⟩, hx⟩, hy⟩ := c
  have px : (0 : ℝ) < rx := lt_trans (by norm_num) hx
  have py : (0 : ℝ) < ry := lt_trans (by norm_num) hy
  refine ⟨⟨we, sn, hx, hy⟩, fun hd => ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, by simp⟩
  · simp [hd, show (4.0 : ℝ) = 4 by norm_num] at a
    exact ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩
  · rw [one_lit]; exact one_div_mul_cancel px.ne'
  · rw [one_lit]; exact one_div_mul_cancel py.ne'

/-- The big-endian double whose eight bytes start at `o`. -/
noncomputable def x4_beD (b : Array Int) (o : Int) : ℝ := Num.ofBits (Rs.leInt (Rs.slice b o (o + 8)).reverse)

/-- The big-endian float whose four bytes start at `o`. -/
noncomputable def x4_beS (b : Array Int) (o : Int) : ℝ := Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)).reverse)

/-- The big-endian signed 32 bit integer at `o`. -/
def x4_beI (b : Array Int) (o : Int) : Int := Rs.wrapI 32 (Rs.leInt (Rs.slice b o (o + 4)).reverse)

theorem x4_be_f64_ok (b : Array Int) (o : Int) (v : ℝ) (h : be_f64 b o = .ok v) :
    o + 8 ≤ (b.size : Int) ∧ v = x4_beD b o := by
  unfold be_f64 Rs.okOr at h
  by_cases c : o ≤ o + 8 ∧ o + 8 ≤ Int.ofNat b.size
  · rw [if_pos c] at h
    injection h with h
    exact ⟨c.2, h.symm⟩
  · rw [if_neg c] at h; cases h

theorem x4_be_f32_ok (b : Array Int) (o : Int) (v : ℝ) (h : be_f32 b o = .ok v) :
    o + 4 ≤ (b.size : Int) ∧ v = x4_beS b o := by
  unfold be_f32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h
    injection h with h
    exact ⟨c.2, h.symm⟩
  · rw [if_neg c] at h; cases h

theorem x4_be_i32_ok (b : Array Int) (o : Int) (v : Int) (h : be_i32 (α := ℝ) b o = .ok v) :
    o + 4 ≤ (b.size : Int) ∧ v = x4_beI b o := by
  unfold be_i32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h
    injection h with h
    exact ⟨c.2, h.symm⟩
  · rw [if_neg c] at h; cases h

theorem x4_wrap32_le (x : Int) : Rs.wrapI 32 x < 2 ^ 31 := by
  unfold Rs.wrapI
  simp only
  have h1 := Int.emod_lt_of_pos x (show (0 : Int) < 2 ^ 32 by norm_num)
  split <;> omega

theorem x4_slice_slice (b : Array Int) (lo hi i j : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j)
    (h : lo + j ≤ hi) : Rs.slice (Rs.slice b lo hi) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1
  · omega
  · omega

/-- A node without name, parent or metadata, put in an empty set, is its only node and its only root. -/
theorem x4_insert_single {α : Type} [Num α] (node : Node α) (hp : node.parent_name = "") (hn : node.grid_name = "")
    (hm : node.meta' = #[]) (hi : node.inherit = none) :
    GridSet.insert (GridSet.fresh (α := α)) node Attach.Extent
      = { nodes := #[node], roots := #[0], first_root := some 0, null := false } := by
  cases node
  simp only at hp hn hm hi
  subst hp hn hm hi
  unfold GridSet.insert GridSet.fresh GridSet.note_root Node.own_meta
  simp [Rs.mapGet, Id.run, pure, bind]

/-- What the header of an accepted GTX file satisfies. Latitude, longitude, latitude step, longitude step, then the
number of rows and of columns. -/
structure X4Header (b : Array Int) : Prop where
  cols : 2 ≤ x4_beI b 36
  rows : 2 ≤ x4_beI b 32
  lon : -360 ≤ x4_beD b 8 ∧ x4_beD b 8 ≤ 360
  lat : -90 ≤ x4_beD b 0 ∧ x4_beD b 0 ≤ 90
  steps : 0 < x4_beD b 24 ∧ 0 < x4_beD b 16
  length : 40 + x4_beI b 36 * x4_beI b 32 * 4 ≤ (b.size : Int)

/-- West edge in degrees: longitudes of 180 and more are brought back by one turn. -/
noncomputable def x4_west (b : Array Int) : ℝ := if 180 ≤ x4_beD b 8 then x4_beD b 8 - 360 else x4_beD b 8

/-- Sample `i`: the float at byte `40 + 4 i`, the official nodata value replaced by the model's NaN. -/
noncomputable def x4_sample (b : Array Int) (i : Int) : ℝ :=
  if |x4_beS b (40 + i * 4) + 88.8888| < 1.0e-3 then Num.nan else x4_beS b (40 + i * 4)

/-- The one node of an accepted GTX file. -/
structure X4Node (b : Array Int) (node : Node ℝ) : Prop where
  width : node.width = x4_beI b 36
  height : node.height = x4_beI b 32
  west : node.extent.west = x4_west b * (Real.pi / 180)
  south : node.extent.south = x4_beD b 0 * (Real.pi / 180)
  east : node.extent.east = node.extent.west + x4_beD b 24 * (Real.pi / 180) * ((x4_beI b 36 : ℝ) - 1)
  north : node.extent.north = node.extent.south + x4_beD b 16 * (Real.pi / 180) * ((x4_beI b 32 : ℝ) - 1)
  res : node.extent.res_x = x4_beD b 24 * (Real.pi / 180) ∧ node.extent.res_y = x4_beD b 16 * (Real.pi / 180)
  inv : node.extent.inv_x * node.extent.res_x = 1 ∧ node.extent.inv_y * node.extent.res_y = 1
  south_up : node.bottom_up = true
  alone : node.children = #[] ∧ node.nodata = some Num.nan
  geo : node.extent.geographic = true
  one_band : node.spp = 1 ∧ node.vertical = some 0 ∧ node.horizontal = none ∧ node.scale = #[] ∧ node.offset = #[]
  samples : ∃ v : Array ℝ, node.samples = .Flat v ∧ (v.size : Int) = x4_beI b 36 * x4_beI b 32 ∧
    ∀ i : ℕ, (i : Int) < x4_beI b 36 * x4_beI b 32 → v[i]? = some (x4_sample b i)

/-- **An accepted GTX file**: the header is in range, the file holds `40 + 4 * columns * rows` bytes at least, and the
set is one south-up node whose extent and samples are the big-endian values of the file at those offsets. -/
theorem x4_from_gtx_reads (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_gtx b = .ok set) :
    X4Header b ∧ ∃ node : Node ℝ, set = { nodes := #[node], roots := #[0], first_root := some 0, null := false } ∧
      X4Node b node := by
  unfold GridSet.from_gtx at h
  simp only [except_pure, except_throw, except_bind_ok, except_bind_error] at h
  split at h
  · cases h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  obtain ⟨dy, hdy, h⟩ := bind_eq_ok h
  obtain ⟨dx, hdx, h⟩ := bind_eq_ok h
  obtain ⟨rows, hr, h⟩ := bind_eq_ok h
  obtain ⟨cols, hc, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := x4_be_f64_ok _ _ _ hy
  obtain ⟨-, rfl⟩ := x4_be_f64_ok _ _ _ hx
  obtain ⟨-, rfl⟩ := x4_be_f64_ok _ _ _ hdy
  obtain ⟨-, rfl⟩ := x4_be_f64_ok _ _ _ hdx
  obtain ⟨-, rfl⟩ := x4_be_i32_ok _ _ _ hr
  obtain ⟨-, rfl⟩ := x4_be_i32_ok _ _ _ hc
  split at h
  · cases h
  rename_i hdom
  simp only [not_or, not_le, Bool.and_eq_true, decide_eq_true_eq, not_not, num_le] at hdom
  obtain ⟨⟨⟨⟨⟨hcp, hrp⟩, hlon⟩, hlat⟩, hxs⟩, hys⟩ := hdom
  have l360 : (360.0 : ℝ) = 360 := by norm_num
  have l90 : (90.0 : ℝ) = 90 := by norm_num
  have l180 : (180.0 : ℝ) = 180 := by norm_num
  rw [l360] at hlon
  rw [l90] at hlat
  have hxs' : 0 < x4_beD b 24 := by rw [zero_lit] at hxs; exact hxs
  have hys' : 0 < x4_beD b 16 := by rw [zero_lit] at hys; exact hys
  split at h <;> rename_i c
  all_goals
    have hwu : x4_beI b 36 < 2 ^ 31 := x4_wrap32_le _
    have hhu : x4_beI b 32 < 2 ^ 31 := x4_wrap32_le _
    obtain ⟨wu, hwu', h⟩ := bind_eq_ok h
    rw [if_pos ⟨le_of_lt hcp, by omega⟩] at hwu'
    obtain rfl : x4_beI b 36 = wu := by injection hwu'
    obtain ⟨hu, hhu', h⟩ := bind_eq_ok h
    rw [if_pos ⟨le_of_lt hrp, by omega⟩] at hhu'
    obtain rfl : x4_beI b 32 = hu := by injection hhu'
    have hmul : 0 ≤ x4_beI b 36 * x4_beI b 32 := mul_nonneg (le_of_lt hcp) (le_of_lt hrp)
    have hmul' : x4_beI b 36 * x4_beI b 32 ≤ 2 ^ 31 * 2 ^ 31 :=
      mul_le_mul (le_of_lt hwu) (le_of_lt hhu) (le_of_lt hrp) (by norm_num)
    obtain ⟨count, hcount, h⟩ := bind_eq_ok h
    have ec : count = x4_beI b 36 * x4_beI b 32 := by
      unfold Rs.checkedI Rs.okOr at hcount
      rw [if_pos ⟨hmul, by omega⟩] at hcount
      injection hcount with e; exact e.symm
    obtain ⟨fin, hfin, h⟩ := bind_eq_ok h
    obtain rfl : fin = 40 + count * 4 := by
      have small : x4_beI b 36 * x4_beI b 32 ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) :=
        mul_le_mul (by omega) (by omega) (le_of_lt hrp) (by norm_num)
      unfold Rs.checkedI Rs.okOr at hfin
      rw [if_pos ⟨by omega, by omega⟩] at hfin
      simp only [Option.bind_some] at hfin
      rw [if_pos ⟨by omega, by omega⟩] at hfin
      injection hfin with e
      omega
    obtain ⟨data, hdata, h⟩ := bind_eq_ok h
    have hd : 40 + count * 4 ≤ (b.size : Int) ∧ data = Rs.slice b 40 (40 + count * 4) := by
      unfold Rs.okOr at hdata
      by_cases c : (40 : Int) ≤ 40 + count * 4 ∧ 40 + count * 4 ≤ Int.ofNat b.size
      · rw [if_pos c] at hdata
        injection hdata with e; exact ⟨c.2, e.symm⟩
      · rw [if_neg c] at hdata; cases hdata
    obtain ⟨hlen, rfl⟩ := hd
    obtain ⟨samples, hs, h⟩ := bind_eq_ok h
    have hcount0 : 0 ≤ count := by omega
    have hsm : (samples.size : Int) = count ∧ ∀ i : ℕ, (i : Int) < count → samples[i]? = some (x4_sample b i) := by
      refine range_inv_e 0 count hcount0 _ samples _
        (fun k (v : Array ℝ) => (v.size : Int) = k ∧ ∀ i : ℕ, (i : Int) < k → v[i]? = some (x4_sample b i))
        _ ⟨by simp, fun i hi => by omega⟩ (fun _ x => x) ?_ hs
      intro k v t hk0 hk1 ⟨hsize, hall⟩ hf
      obtain ⟨value, hv, hf⟩ := bind_eq_ok hf
      obtain ⟨hbound, rfl⟩ := x4_be_f32_ok _ _ _ hv
      have es : x4_beS (Rs.slice b 40 (40 + count * 4)) (k * 4) = x4_beS b (40 + k * 4) := by
        unfold x4_beS
        rw [x4_slice_slice b 40 (40 + count * 4) (k * 4) (k * 4 + 4) (by omega) (by omega) (by omega) (by omega),
          show (40 : Int) + (k * 4 + 4) = 40 + k * 4 + 4 by omega]
      have key : ∀ w : ℝ, w = x4_sample b k →
          ((v.push w).size : Int) = k + 1 ∧ ∀ i : ℕ, (i : Int) < k + 1 → (v.push w)[i]? = some (x4_sample b i) := by
        intro w hw
        refine ⟨by simp [hsize], fun i hi => ?_⟩
        rw [Array.getElem?_push]
        split
        · rename_i e
          rw [hw, show (i : Int) = k by omega]
        · exact hall i (by omega)
      split at hf <;> rename_i c <;> injection hf with hf <;> subst hf <;> refine key _ ?_ <;>
        unfold x4_sample <;> rw [← es]
      · rw [if_pos (by simpa only [num_lt, num_abs, num_add] using c)]
      · rw [if_neg (by simpa only [num_lt, num_abs, num_add] using c)]
    obtain ⟨extent, he, h⟩ := bind_eq_ok h
    rw [x4_insert_single _ rfl rfl rfl rfl] at h
    rw [if_neg (by simp)] at h
    injection h with h
    have hme : ∀ (r : Except Unit (Extent ℝ)) (x : Extent ℝ),
        Except.mapError (fun _ => Fail.Invalid) r = .ok x → r = .ok x := by
      intro r x hx
      cases r with
      | error e => cases hx
      | ok a => injection hx with hx; rw [hx]
    have spec := x4_try_new_spec _ _ _ _ _ _ _ _ (hme _ _ he)
    obtain ⟨⟨hwe, hsn, -, -⟩, -, w0, s0, e0, n0, rx0, ry0, ix, iy, gq⟩ := spec
    have hg : x4_west b * (Real.pi / 180) = extent.west := by
      rw [w0]
      unfold x4_west
      first
        | rw [if_pos (show (180 : ℝ) ≤ x4_beD b 8 by rw [← l180]; exact c)]
        | rw [if_neg (show ¬(180 : ℝ) ≤ x4_beD b 8 by rw [← l180]; exact c)]
      norm_num [num_pi, num_mul, num_sub, num_div]
    have w1 : extent.west = x4_west b * (Real.pi / 180) := hg.symm
    have s1 : extent.south = x4_beD b 0 * (Real.pi / 180) := by rw [s0]; norm_num [num_pi, num_mul, num_div]
    have rx : extent.res_x = x4_beD b 24 * (Real.pi / 180) := by rw [rx0]; norm_num [num_pi, num_mul, num_div]
    have ry : extent.res_y = x4_beD b 16 * (Real.pi / 180) := by rw [ry0]; norm_num [num_pi, num_mul, num_div]
    have e1 : extent.east = extent.west + x4_beD b 24 * (Real.pi / 180) * ((x4_beI b 36 : ℝ) - 1) := by
      rw [e0, w0]; norm_num [num_pi, num_mul, num_add, num_sub, num_div, show ∀ n : ℤ, (Num.ofInt n : ℝ) = n from fun _ => rfl]
    have n1 : extent.north = extent.south + x4_beD b 16 * (Real.pi / 180) * ((x4_beI b 32 : ℝ) - 1) := by
      rw [n0, s0]; norm_num [num_pi, num_mul, num_add, num_sub, num_div, show ∀ n : ℤ, (Num.ofInt n : ℝ) = n from fun _ => rfl]
    have hwe' : extent.west < extent.east := by rw [w0, e0]; exact hwe
    have hsn' : extent.south < extent.north := by rw [s0, n0]; exact hsn
    have two : ∀ (n : Int) (s : ℝ), 0 < n → 0 < s * ((n : ℝ) - 1) → 2 ≤ n := by
      intro n s hn hp
      by_contra hc
      have : n = 1 := by omega
      subst this
      simp at hp
    have c2 : 2 ≤ x4_beI b 36 := two _ _ hcp (show 0 < x4_beD b 24 * (Real.pi / 180) * ((x4_beI b 36 : ℝ) - 1) by linarith [e1, hwe'])
    have r2 : 2 ≤ x4_beI b 32 := two _ _ hrp (show 0 < x4_beD b 16 * (Real.pi / 180) * ((x4_beI b 32 : ℝ) - 1) by linarith [n1, hsn'])
    refine ⟨⟨c2, r2, hlon, hlat, ⟨hxs', hys'⟩, by rw [← ec]; exact hlen⟩, _, h.symm, ?_⟩
    refine ⟨rfl, rfl, w1, s1, e1, n1, ⟨rx, ry⟩, ⟨?_, ?_⟩, rfl, ⟨rfl, rfl⟩, gq.mpr rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      samples, rfl, by rw [← ec]; exact hsm.1, by rw [← ec]; exact hsm.2⟩
    · show extent.inv_x * extent.res_x = 1
      exact (congrArg (extent.inv_x * ·) rx0).trans ix
    · show extent.inv_y * extent.res_y = 1
      exact (congrArg (extent.inv_y * ·) ry0).trans iy

/-- A GTX file shorter than what its header announces is refused, whatever the rest says. -/
theorem x4_from_gtx_truncated (b : Array Int) (h : (b.size : Int) < 40 + x4_beI b 36 * x4_beI b 32 * 4) (set : GridSet ℝ) :
    GridSet.from_gtx b ≠ .ok set := by
  intro ok
  have := (x4_from_gtx_reads b set ok).1.length
  omega

/-- **A GTX pixel read back**: after an accepted file is loaded, the value of pixel `(x, y)`, `y` counted from the
south, is the big-endian float at byte `40 + 4 (y * columns + x)` of the file, or the NaN of the model for nodata. -/
theorem x4_gtx_value (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_gtx b = .ok set) (x y : Int)
    (hx : 0 ≤ x) (hxw : x < x4_beI b 36) (hy : 0 ≤ y) (hyh : y < x4_beI b 32) :
    ∃ node : Node ℝ, set.nodes = #[node] ∧ node.value 0 x y = some (x4_sample b (y * x4_beI b 36 + x)) := by
  obtain ⟨-, node, rfl, n⟩ := x4_from_gtx_reads b set h
  refine ⟨node, rfl, ?_⟩
  obtain ⟨v, hv, hsize, hall⟩ := n.samples
  have wu : x4_beI b 36 < 2 ^ 31 := x4_wrap32_le _
  have hu : x4_beI b 32 < 2 ^ 31 := x4_wrap32_le _
  have k0 : 0 ≤ y * x4_beI b 36 + x := by
    have := mul_nonneg hy (show 0 ≤ x4_beI b 36 by omega); omega
  have k1 : y * x4_beI b 36 + x < x4_beI b 36 * x4_beI b 32 := by
    have := mul_le_mul_of_nonneg_right (show y + 1 ≤ x4_beI b 32 by omega) (show 0 ≤ x4_beI b 36 by omega)
    rw [add_mul, one_mul, mul_comm (x4_beI b 32)] at this
    omega
  have get := hall (y * x4_beI b 36 + x).toNat (by omega)
  rw [Int.toNat_of_nonneg k0] at get
  have g : tiles.Samples.get node.samples x y 0 (x4_beI b 36) 1 = some (x4_sample b (y * x4_beI b 36 + x)) := by
    rw [hv]
    unfold tiles.Samples.get
    simp only [Rs.getO, mul_one, add_zero]
    exact get
  have sp : node.spp = 1 := n.one_band.1
  have sc : node.scale = #[] := n.one_band.2.2.2.1
  unfold Node.value
  rw [n.width, n.height, sp, if_neg (by omega), if_pos n.south_up]
  simp only [if_pos (show 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 by omega), if_pos (show 0 ≤ y ∧ y ≤ 2 ^ 64 - 1 by omega),
    if_pos (show 0 ≤ x4_beI b 36 ∧ x4_beI b 36 ≤ 2 ^ 64 - 1 by omega), Except.toOption, g, bind, Option.bind, pure, sc,
    Rs.getO]
  split <;> simp

/-- The broken line through the values `v`, one at each whole number. -/
noncomputable def x4_line (v : ℤ → ℝ) (X : ℝ) : ℝ := (1 - Int.fract X) * v ⌊X⌋ + Int.fract X * v (⌊X⌋ + 1)

/-- The sheet through the values `v` of the nodes of a grid: a broken line along each axis. -/
noncomputable def x4_sheet (v : ℤ → ℤ → ℝ) (X Y : ℝ) : ℝ := x4_line (fun j => x4_line (fun i => v i j) X) Y

theorem x4_sheet_rows (v : ℤ → ℤ → ℝ) (X Y : ℝ) :
    x4_sheet v X Y = (1 - Int.fract Y) * x4_line (fun i => v i ⌊Y⌋) X + Int.fract Y * x4_line (fun i => v i (⌊Y⌋ + 1)) X := rfl

theorem x4_line_steps (v : ℤ → ℝ) (L : ℝ) (h : ∀ i, |v (i + 1) - v i| ≤ L) (i : ℤ) (n : ℕ) : |v (i + n) - v i| ≤ L * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h (i + n)
    rw [abs_le] at a ih ⊢
    push_cast
    rw [← add_assoc]
    constructor <;> nlinarith [a.1, a.2, ih.1, ih.2]

/-- The broken line goes up or down no faster than from one value to the next. -/
theorem x4_line_lip (v : ℤ → ℝ) (L : ℝ) (h : ∀ i, |v (i + 1) - v i| ≤ L) (X X' : ℝ) : |x4_line v X - x4_line v X'| ≤ L * |X - X'| := by
  have L0 : 0 ≤ L := le_trans (abs_nonneg _) (h 0)
  have le : ∀ X X' : ℝ, X ≤ X' → |x4_line v X - x4_line v X'| ≤ L * (X' - X) := by
    intro X X' hx
    have f0 := Int.fract_nonneg X
    have f1 := (Int.fract_lt_one X).le
    have g0 := Int.fract_nonneg X'
    have g1 := (Int.fract_lt_one X').le
    have e : (⌊X⌋ : ℝ) + Int.fract X = X := Int.floor_add_fract X
    have e' : (⌊X'⌋ : ℝ) + Int.fract X' = X' := Int.floor_add_fract X'
    have d := h ⌊X⌋
    have d' := h ⌊X'⌋
    have m := Int.floor_mono hx
    unfold x4_line
    generalize Int.fract X = f at *
    generalize Int.fract X' = g at *
    rcases eq_or_lt_of_le m with c | c
    · rw [← c] at e' ⊢
      have k : (1 - f) * v ⌊X⌋ + f * v (⌊X⌋ + 1) - ((1 - g) * v ⌊X⌋ + g * v (⌊X⌋ + 1)) = (f - g) * (v (⌊X⌋ + 1) - v ⌊X⌋) := by ring
      rw [k, abs_mul, show X' - X = g - f by linarith, abs_of_nonpos (by linarith : f - g ≤ 0), show -(f - g) = g - f by ring, mul_comm]
      exact mul_le_mul_of_nonneg_right d (by linarith)
    · obtain ⟨n, hn⟩ := Int.le.dest (show ⌊X⌋ + 1 ≤ ⌊X'⌋ by omega)
      have s := x4_line_steps v L h (⌊X⌋ + 1) n
      rw [hn] at s
      have cn : (⌊X⌋ : ℝ) + 1 + n = ⌊X'⌋ := by exact_mod_cast hn
      have k : (1 - f) * v ⌊X⌋ + f * v (⌊X⌋ + 1) - ((1 - g) * v ⌊X'⌋ + g * v (⌊X'⌋ + 1)) =
          -((1 - f) * (v (⌊X⌋ + 1) - v ⌊X⌋)) - (v ⌊X'⌋ - v (⌊X⌋ + 1)) - g * (v (⌊X'⌋ + 1) - v ⌊X'⌋) := by ring
      rw [k]
      have a1 : |(1 - f) * (v (⌊X⌋ + 1) - v ⌊X⌋)| ≤ (1 - f) * L := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f)]; exact mul_le_mul_of_nonneg_left d (by linarith)
      have a2 : |g * (v (⌊X'⌋ + 1) - v ⌊X'⌋)| ≤ g * L := by rw [abs_mul, abs_of_nonneg g0]; exact mul_le_mul_of_nonneg_left d' g0
      have t : X' - X = (1 - f) + n + g := by linarith
      rw [t]
      rw [abs_le] at a1 a2 s ⊢
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, s.1, s.2]
  rcases le_total X X' with c | c
  · rw [abs_of_nonpos (by linarith : X - X' ≤ 0), show -(X - X') = X' - X by ring]; exact le X X' c
  · rw [abs_of_nonneg (by linarith : 0 ≤ X - X'), abs_sub_comm]; exact le X' X c

/-- A mean of two numbers no greater than `B` is no greater than `B`. -/
theorem x4_mean (f a b B : ℝ) (f0 : 0 ≤ f) (f1 : f ≤ 1) (ha : |a| ≤ B) (hb : |b| ≤ B) : |(1 - f) * a + f * b| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith [mul_nonneg f0 (sub_nonneg.mpr hb.2), mul_nonneg f0 (by linarith [hb.1] : 0 ≤ B + b), mul_nonneg (sub_nonneg.mpr f1) (sub_nonneg.mpr ha.2),
    mul_nonneg (sub_nonneg.mpr f1) (by linarith [ha.1] : 0 ≤ B + a)]

theorem x4_line_node (v : ℤ → ℝ) (i : ℤ) : x4_line v i = v i := by simp [x4_line]

theorem x4_sheet_turn (v : ℤ → ℤ → ℝ) (w : ℤ) (hv : ∀ i j, v (i + w) j = v i j) (X Y : ℝ) (k : ℤ) : x4_sheet v (X + w * k) Y = x4_sheet v X Y := by
  have hk : ∀ (k i j : ℤ), v (i + w * k) j = v i j := by
    intro k
    induction k using Int.induction_on with
    | zero => intro i j; simp
    | succ k ih => intro i j; rw [show i + w * ((k : ℤ) + 1) = (i + w * k) + w by ring, hv, ih]
    | pred k ih => intro i j; rw [← hv, show i + w * (-(k : ℤ) - 1) + w = i + w * (-(k : ℤ)) by ring, ih]
  have e : X + (w : ℝ) * k = X + ((w * k : ℤ) : ℝ) := by push_cast; ring
  have a : ∀ j, x4_line (fun i => v i j) (X + w * k) = x4_line (fun i => v i j) X := by
    intro j
    rw [e, x4_line, x4_line, Int.floor_add_intCast, Int.fract_add_intCast, show ⌊X⌋ + w * k + 1 = (⌊X⌋ + 1) + w * k by ring, hk, hk]
  unfold x4_sheet
  simp only [a]

/-! ## The code reads that sheet -/

/-- `floor_i32` is the floor on the whole `i32` range, negative values included. -/
theorem x4_floor (v : ℝ) (h0 : -2147483648 ≤ v) (h1 : v < 2147483647) : floor_i32 v = ⌊v⌋ := by
  by_cases hv : 0 ≤ v
  · have hf0 : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr hv
    have hf1 : ⌊v⌋ < 2147483647 := by rw [Int.floor_lt]; exact_mod_cast h1
    have r0 : (0 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
    have r1 : (⌊v⌋ : ℝ) < 2147483647 := by exact_mod_cast hf1
    unfold floor_i32
    simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
      show (2147483647.0 : ℝ) = 2147483647 by norm_num]
    rw [if_neg (by simp [r0, r1]), if_neg]
    · exact satInt_int _ _ _ (by omega) (by omega)
    · push Not
      constructor
      · push_cast; linarith
      · push_cast; linarith
  have hf0 : (-2147483648 : ℤ) ≤ ⌊v⌋ := by rw [Int.le_floor]; exact_mod_cast h0
  have hf1 : ⌊v⌋ < 0 := by rw [Int.floor_lt]; push_cast; linarith
  have r0 : (-2147483648 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
  have r1 : (⌊v⌋ : ℝ) < 0 := by exact_mod_cast hf1
  unfold floor_i32
  simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
    show (2147483647.0 : ℝ) = 2147483647 by norm_num]
  rw [if_neg (fun h => by linarith [h.2]), if_neg]
  · exact satInt_int _ _ _ (by omega) (by omega)
  · push Not
    constructor
    · push_cast; linarith
    · push_cast; linarith

/-- `wrap_mod` is the remainder in `[0, width)`, by a whole number of widths. -/
theorem x4_wrap (v w : ℝ) (hw : 0 < w) : 0 ≤ wrap_mod v w ∧ wrap_mod v w < w ∧ ∃ k : ℤ, wrap_mod v w = v + w * k := by
  obtain ⟨⟨k1, e1⟩, b1, -⟩ := rem_spec (v + w) w hw
  obtain ⟨⟨k2, e2⟩, b2, p2, -⟩ := rem_spec (Num.rem (v + w) w + w) w hw
  have e : wrap_mod v w = Num.rem (Num.rem (v + w) w + w) w := rfl
  rw [e]
  refine ⟨p2 (by linarith [(abs_lt.mp b1).1]), (abs_lt.mp b2).2, 2 - k1 - k2, ?_⟩
  rw [e2, e1]; push_cast; ring

/-- The column the code reads at, before the floor: the longitude moved by a turn, or wrapped on a whole-world grid. -/
noncomputable def x4_gridX (node : Node ℝ) (lon : ℝ) : ℝ :=
  if lon < node.extent.west then
    (if node.extent.full_world = true then wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width
     else (lon + 2 * Real.pi - node.extent.west) * node.extent.inv_x)
  else if node.extent.east < lon then
    (if node.extent.full_world = true then wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width
     else (lon - 2 * Real.pi - node.extent.west) * node.extent.inv_x)
  else (lon - node.extent.west) * node.extent.inv_x

noncomputable def x4_gridY (node : Node ℝ) (lat : ℝ) : ℝ := (lat - node.extent.south) * node.extent.inv_y

/-- The part of `bilinear_sample` that follows the grid coordinates: a helper, tied to the code by
`x4_sample_tail`. -/
noncomputable def x4_tail (node : Node ℝ) (sample : ℤ) (grid_x grid_y : ℝ) : Except Gen.engine.TransformError ℝ := do
  let extent := node.extent
  let ix := (Gen.projections.gridshift.floor_i32 (α := ℝ)) grid_x
  let iy := (Gen.projections.gridshift.floor_i32 (α := ℝ)) grid_y
  if (((ix < (0 : Int)) ∨ (ix ≥ node.width)) ∨ (iy < (0 : Int))) ∨ (iy ≥ node.height) then
    throw Gen.engine.TransformError.OutsideGrid
  let fx := grid_x - (Num.ofInt ix : ℝ)
  let fy := grid_y - (Num.ofInt iy : ℝ)
  let ix2 := if (ix + (1 : Int)) ≥ node.width then (if (Gen.projections.gridshift.Extent.full_world (α := ℝ) extent) = true then (0 : Int) else (node.width - (1 : Int))) else (ix + (1 : Int))
  let iy2 := if (iy + (1 : Int)) ≥ node.height then (node.height - (1 : Int)) else (iy + (1 : Int))
  let read := fun x y => Rs.okOr (Gen.projections.gridshift.Node.value (α := ℝ) node sample x y) Gen.engine.TransformError.OutsideGrid
  let t'1 ← read ix iy
  let a := t'1
  let t'2 ← read ix2 iy
  let b := t'2
  let t'3 ← read ix iy2
  let c := t'3
  let t'4 ← read ix2 iy2
  let d := t'4
  let valid := fun (value : ℝ) => !(Gen.projections.gridshift.Node.nodata_value (α := ℝ) node value)
  let corners := #[(a, valid a), (b, valid b), (c, valid c), (d, valid d)]
  let count := Int.ofNat (corners.filter (fun ((_, ok) : (ℝ × Bool)) => ok)).size
  if count = (0 : Int) then
    throw Gen.engine.TransformError.OutsideGrid
  let xy := fx * fy
  let weights := #[(((1.0 : ℝ) - fx) - fy) + xy, fx - xy, fy - xy, xy]
  let values := #[a, b, c, d]
  if count = (4 : Int) then
    let mut sum := (0.0 : ℝ)
    for index in Rs.rangeI (0 : Int) (4 : Int) do
      sum := sum + ((Rs.idx values index) * (Rs.idx weights index))
    return sum
  let mut sum := (0.0 : ℝ)
  let mut weight := (0.0 : ℝ)
  for index in Rs.rangeI (0 : Int) (4 : Int) do
    if (Rs.idx corners index).2 = true then
      sum := sum + ((Rs.idx values index) * (Rs.idx weights index))
      weight := weight + (Rs.idx weights index)
  if Num.eq weight (0.0 : ℝ) then
    throw Gen.engine.TransformError.OutsideGrid
  return sum / weight

theorem x4_sample_tail (node : Node ℝ) (sample : ℤ) (lon lat : ℝ) (hg : node.extent.geographic = true) :
    bilinear_sample node sample lon lat = x4_tail node sample (x4_gridX node lon) (x4_gridY node lat) := by
  unfold bilinear_sample x4_gridX x4_gridY x4_tail
  rw [if_neg (not_not.mpr hg)]
  by_cases c1 : lon < node.extent.west <;> by_cases c2 : node.extent.east < lon <;>
    by_cases c3 : node.extent.full_world = true <;>
    simp only [num_lt, num_gt, num_sub, num_mul, num_add, tau_real, c1, c2, c3, Bool.false_eq_true, if_true, if_false] <;> rfl


/-- The column of the grid at the whole number `i`: the grid goes on around the world, or its last column stands for all that follow. -/
noncomputable def x4_col (node : Node ℝ) (i : ℤ) : ℤ := if node.extent.full_world = true then i % node.width else max 0 (min i (node.width - 1))

noncomputable def x4_row (node : Node ℝ) (j : ℤ) : ℤ := max 0 (min j (node.height - 1))

theorem x4_tail_sheet (node : Node ℝ) (sample : ℤ) (V : ℤ → ℤ → ℝ) (X Y : ℝ) (hw : node.width ≤ 2147483647) (hh : node.height ≤ 2147483647)
    (nodes : ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → node.value sample i j = some (V i j) ∧ node.nodata_value (V i j) = false)
    (X0 : 0 ≤ X) (X1 : X < node.width) (Y0 : 0 ≤ Y) (Y1 : Y < node.height) :
    x4_tail node sample X Y = .ok (x4_sheet (fun i j => V (x4_col node i) (x4_row node j)) X Y) := by
  have wR : (node.width : ℝ) ≤ 2147483647 := by exact_mod_cast hw
  have hR : (node.height : ℝ) ≤ 2147483647 := by exact_mod_cast hh
  have i0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
  have j0 : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr Y0
  have i1 : ⌊X⌋ < node.width := Int.floor_lt.mpr X1
  have j1 : ⌊Y⌋ < node.height := Int.floor_lt.mpr Y1
  have c1 : x4_col node ⌊X⌋ = ⌊X⌋ := by unfold x4_col; split_ifs; exact Int.emod_eq_of_lt i0 i1; omega
  have r1 : x4_row node ⌊Y⌋ = ⌊Y⌋ := by unfold x4_row; omega
  have c2 : (if ⌊X⌋ + 1 ≥ node.width then (if node.extent.full_world = true then (0 : ℤ) else node.width - 1) else ⌊X⌋ + 1) = x4_col node (⌊X⌋ + 1) := by
    unfold x4_col
    split_ifs with a b b
    · rw [show ⌊X⌋ + 1 = node.width by omega, Int.emod_self]
    · omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · omega
  have r2 : (if ⌊Y⌋ + 1 ≥ node.height then node.height - 1 else ⌊Y⌋ + 1) = x4_row node (⌊Y⌋ + 1) := by unfold x4_row; split_ifs <;> omega
  have c3 : 0 ≤ x4_col node (⌊X⌋ + 1) ∧ x4_col node (⌊X⌋ + 1) < node.width := by rw [← c2]; split_ifs <;> omega
  have r3 : 0 ≤ x4_row node (⌊Y⌋ + 1) ∧ x4_row node (⌊Y⌋ + 1) < node.height := by rw [← r2]; split_ifs <;> omega
  unfold x4_tail
  simp only [except_pure, except_throw, num_ofInt, num_sub, num_mul, num_add, num_lt, num_gt]
  rw [x4_floor _ (by linarith) (by linarith), x4_floor _ (by linarith) (by linarith), if_neg (by omega), c2, r2]
  obtain ⟨n1, v1⟩ := nodes ⌊X⌋ ⌊Y⌋ i0 i1 j0 j1
  obtain ⟨n2, v2⟩ := nodes _ ⌊Y⌋ c3.1 c3.2 j0 j1
  obtain ⟨n3, v3⟩ := nodes ⌊X⌋ _ i0 i1 r3.1 r3.2
  obtain ⟨n4, v4⟩ := nodes _ _ c3.1 c3.2 r3.1 r3.2
  simp only [n1, n2, n3, n4, Rs.okOr, except_bind_ok, v1, v2, v3, v4]
  simp [← Array.forIn_toList, range4, except_bind_ok, one_lit, zero_lit, x4_sheet, x4_line, c1, r1, ← Int.self_sub_floor]
  ring

/-- The shift at a longitude and a latitude: the sheet through the nodes of the grid, laid over the whole plane. -/
noncomputable def x4_field (node : Node ℝ) (V : ℤ → ℤ → ℝ) (lon lat : ℝ) : ℝ :=
  x4_sheet (fun i j => V (x4_col node i) (x4_row node j)) ((lon - node.extent.west) * node.extent.inv_x) ((lat - node.extent.south) * node.extent.inv_y)

/-- A geographic grid whose nodes all hold data, with the values `V`, and whose edges are at its first and last nodes. -/
structure X4Full (node : Node ℝ) (sample : ℤ) (V : ℤ → ℤ → ℝ) : Prop where
  geo : node.extent.geographic = true
  wide : 0 < node.width ∧ node.width ≤ 2147483647
  high : 0 < node.height ∧ node.height ≤ 2147483647
  stepx : 0 < node.extent.inv_x
  stepy : 0 < node.extent.inv_y
  east : (node.extent.east - node.extent.west) * node.extent.inv_x = node.width - 1
  north : (node.extent.north - node.extent.south) * node.extent.inv_y = node.height - 1
  data : ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → node.value sample i j = some (V i j) ∧ node.nodata_value (V i j) = false

/-- On its whole rectangle, edges included, `bilinear_sample` is one field: the sheet through the nodes. On a grid that goes
around the world it is so at every longitude, however many turns away. -/
theorem x4_sample_field (node : Node ℝ) (sample : ℤ) (V : ℤ → ℤ → ℝ) (full : X4Full node sample V) (lon lat : ℝ)
    (hx : (node.extent.west ≤ lon ∧ lon ≤ node.extent.east) ∨ node.extent.full_world = true) (hy : node.extent.south ≤ lat ∧ lat ≤ node.extent.north) :
    bilinear_sample node sample lon lat = .ok (x4_field node V lon lat) := by
  obtain ⟨geo, wide, high, stepx, stepy, east, north, data⟩ := full
  have y0 : 0 ≤ x4_gridY node lat := mul_nonneg (by linarith [hy.1]) stepy.le
  have y1 : x4_gridY node lat < node.height := by
    have : x4_gridY node lat ≤ (node.extent.north - node.extent.south) * node.extent.inv_y := mul_le_mul_of_nonneg_right (by linarith [hy.2]) stepy.le
    linarith
  rw [x4_sample_tail _ _ _ _ geo]
  by_cases c : node.extent.west ≤ lon ∧ lon ≤ node.extent.east
  · have e : x4_gridX node lon = (lon - node.extent.west) * node.extent.inv_x := by
      unfold x4_gridX; rw [if_neg (not_lt.mpr c.1), if_neg (not_lt.mpr c.2)]
    have x1 : (lon - node.extent.west) * node.extent.inv_x ≤ (node.extent.east - node.extent.west) * node.extent.inv_x := mul_le_mul_of_nonneg_right (by linarith [c.2]) stepx.le
    rw [e]
    exact x4_tail_sheet node sample V _ _ wide.2 high.2 data (mul_nonneg (by linarith [c.1]) stepx.le) (by linarith) y0 y1
  · have fw := hx.resolve_left c
    have e : x4_gridX node lon = wrap_mod ((lon - node.extent.west) * node.extent.inv_x) node.width := by
      unfold x4_gridX
      rw [if_pos fw, if_pos fw]
      by_cases a : lon < node.extent.west
      · rw [if_pos a]
      · rw [if_neg a, if_pos (not_le.mp fun b => c ⟨not_lt.mp a, b⟩)]
    obtain ⟨a0, a1, k, hk⟩ := x4_wrap ((lon - node.extent.west) * node.extent.inv_x) node.width (by exact_mod_cast wide.1)
    rw [e, x4_tail_sheet node sample V _ _ wide.2 high.2 data a0 a1 y0 y1, hk, x4_sheet_turn _ node.width]
    · rfl
    · intro i j
      simp only [x4_col, fw, if_true, Int.add_emod_right]


theorem x4_located (set : GridSet ℝ) (r : ℤ) (x y : ℝ) (hn : set.null = false) (hr : set.roots = #[r]) (hc : (Rs.idx set.nodes r).children = #[])
    (hx : ((Rs.idx set.nodes r).extent.west ≤ x ∧ x ≤ (Rs.idx set.nodes r).extent.east) ∨ (Rs.idx set.nodes r).extent.full_world = true) (hy : (Rs.idx set.nodes r).extent.south ≤ y ∧ y ≤ (Rs.idx set.nodes r).extent.north) :
    find_vertical #[set] x y = some (.At set r) := by
  have inside : point_in (Rs.idx set.nodes r).extent x y 0.0 = true := by
    generalize (Rs.idx set.nodes r).extent = e at *
    unfold point_in
    simp only [num_add, num_sub, num_ge, num_le, num_lt, num_gt, id_run, id_pure, zero_lit, add_zero, sub_zero]
    rw [if_neg (not_not.mpr hy)]
    by_cases w : e.full_world = true
    · rw [if_pos w]
    · rw [if_neg w]
      have h := hx.resolve_right w
      rw [if_neg (not_lt.mpr h.1), if_neg (not_lt.mpr h.2)]
      have : (decide (e.west ≤ x) && decide (x ≤ e.east)) = true := by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h
      split_ifs <;> exact this
  have deep : GridSet.deepest set r x y .Strict = r := by
    have leaf : GridSet.child_at set r x y .Strict = none := by
      unfold GridSet.child_at
      rw [hc]; rfl
    unfold GridSet.deepest
    refine LotC.while_inv Rs.loopFuel r _ (· = r) (· = r) (fun _ => 0) rfl (by simp [Rs.loopFuel]) ?_
    rintro _ s rfl
    exact .inl ⟨s, by simp only [leaf]; rfl, rfl⟩
  have loc : GridSet.locate set x y .Strict = some (.Grid r) := by
    unfold GridSet.locate
    simp only [hn, hr, ← Array.forIn_toList, List.forIn_cons, inside, deep, Bool.false_eq_true, if_false, if_true]
    rfl
  unfold find_vertical
  simp only [← Array.forIn_toList, List.forIn_cons, loc]
  rfl

/-- `vgridshift` with a GTX file, from its bytes to the height: the height gains the multiplier times the bilinear sheet through the numbers of the file, column `i` and row `j` being `i` steps east and `j` steps
north of the corner of the header, in degrees. A file that goes around the world (`cols` steps make 360 degrees) answers at every longitude, however many turns away, and its last column is next to the first
one; another one answers on its rectangle, edges included. -/
theorem x4_step (self : Vertical ℝ) (b : Array ℤ) (set : GridSet ℝ) (ok : GridSet.from_gtx b = .ok set) (c : Gen.engine.Coord ℝ) (time : in_window self.t_final self.t_epoch c.t = true) (ent : enter self.prepare .Forward c = .ok c)
    (W S dx dy lon lat : ℝ) (cols rows : ℤ) (hW : W = if 180 ≤ x4_beD b 8 then x4_beD b 8 - 360 else x4_beD b 8) (hS : S = x4_beD b 0) (hdx : dx = x4_beD b 24) (hdy : dy = x4_beD b 16) (hc : cols = x4_beI b 36) (hr : rows = x4_beI b 32)
    (hlon : c.x = lon * (Real.pi / 180)) (hlat : c.y = lat * (Real.pi / 180)) (y0 : S ≤ lat) (y1 : lat ≤ S + (rows - 1) * dy) (world : Bool)
    (around : (world = true ∧ cols * dx = 360) ∨ (world = false ∧ cols * dx ≤ 359 ∧ W ≤ lon ∧ lon ≤ W + (cols - 1) * dx))
    (data : ∀ i : ℤ, 0 ≤ i → i < cols * rows → 1 / 1000 ≤ |x4_beS b (40 + i * 4) + 88.8888| ∧ x4_beS b (40 + i * 4) ≠ Num.nan) :
    self.shift #[set] c .Forward = .ok
      ⟨c.x, c.y, c.z + x4_sheet (fun i j => x4_beS b (40 + ((max 0 (min j (rows - 1))) * cols + (if world = true then i % cols else max 0 (min i (cols - 1)))) * 4)) ((lon - W) / dx) ((lat - S) / dy) * self.multiplier, c.t⟩ := by
  obtain ⟨H, node, hset, n⟩ := x4_from_gtx_reads b set ok
  have nodes : Rs.idx set.nodes 0 = node := by rw [hset]; rfl
  have w32 : x4_beI b 36 < 2 ^ 31 := x4_wrap32_le _
  have h32 : x4_beI b 32 < 2 ^ 31 := x4_wrap32_le _
  have c2 := H.cols
  have r2 := H.rows
  have pi := Real.pi_gt_three
  have k0 : 0 < Real.pi / 180 := by positivity
  have dx0 : 0 < dx := by rw [hdx]; exact H.steps.1
  have dy0 : 0 < dy := by rw [hdy]; exact H.steps.2
  have nw : node.width = cols := by rw [n.width, hc]
  have nh : node.height = rows := by rw [n.height, hr]
  have rx : node.extent.res_x = dx * (Real.pi / 180) := by rw [n.res.1, hdx]
  have ry : node.extent.res_y = dy * (Real.pi / 180) := by rw [n.res.2, hdy]
  have ix : node.extent.inv_x = 1 / (dx * (Real.pi / 180)) := by rw [← rx, eq_div_iff (by rw [rx]; positivity)]; exact n.inv.1
  have iy : node.extent.inv_y = 1 / (dy * (Real.pi / 180)) := by rw [← ry, eq_div_iff (by rw [ry]; positivity)]; exact n.inv.2
  have ew : node.extent.west = W * (Real.pi / 180) := by rw [n.west, hW]; rfl
  have es : node.extent.south = S * (Real.pi / 180) := by rw [n.south, hS]
  have ee : node.extent.east = (W + (cols - 1) * dx) * (Real.pi / 180) := by rw [n.east, ew, ← hdx, ← hc]; ring
  have en : node.extent.north = (S + (rows - 1) * dy) * (Real.pi / 180) := by rw [n.north, es, ← hdy, ← hr]; ring
  have fw : node.extent.full_world = world := by
    unfold Extent.full_world
    rw [n.geo, Bool.true_and]
    simp only [num_ge, num_add, num_sub, tau_real, ew, ee, rx]
    have e : (W + (cols - 1) * dx) * (Real.pi / 180) - W * (Real.pi / 180) + dx * (Real.pi / 180) = cols * dx * (Real.pi / 180) := by ring
    rw [e]
    rcases around with ⟨rfl, a⟩ | ⟨rfl, a, -⟩
    · rw [a, decide_eq_true_eq]; norm_num; linarith
    · rw [decide_eq_false_iff_not, not_le]
      have := mul_le_mul_of_nonneg_right a k0.le
      norm_num at this ⊢
      linarith
  have full : X4Full node 0 (fun i j => x4_beS b (40 + (j * cols + i) * 4)) := by
    refine ⟨n.geo, by rw [nw, hc]; omega, by rw [nh, hr]; omega, by rw [ix]; positivity, by rw [iy]; positivity, by rw [ee, ew, ix, nw]; field_simp; ring, by rw [en, es, iy, nh]; field_simp; ring, fun i j i0 i1 j0 j1 => ?_⟩
    rw [nw, hc] at i1
    rw [nh, hr] at j1
    obtain ⟨node', e, v⟩ := x4_gtx_value b set ok i j i0 i1 j0 j1
    obtain rfl : node = node' := by rw [hset] at e; simpa using e
    have p0 : 0 ≤ j * cols := mul_nonneg j0 (by omega)
    have p1 : j * cols + cols ≤ cols * rows := by
      have := mul_le_mul_of_nonneg_right (show j + 1 ≤ rows by omega) (show 0 ≤ cols by omega)
      rw [add_mul, one_mul, mul_comm rows] at this; exact this
    obtain ⟨d1, d2⟩ := data (j * cols + i) (by omega) (by omega)
    rw [← hc] at v
    unfold x4_sample at v
    rw [if_neg (by rw [not_lt]; norm_num at d1 ⊢; exact d1)] at v
    refine ⟨v, ?_⟩
    unfold Node.nodata_value
    rw [n.alone.2]
    simp [num_eq, num_isNan, d2]
  have hx : (node.extent.west ≤ c.x ∧ c.x ≤ node.extent.east) ∨ node.extent.full_world = true := by
    rcases around with ⟨rfl, -⟩ | ⟨-, -, a, a'⟩
    · exact .inr fw
    · exact .inl ⟨by rw [ew, hlon]; exact mul_le_mul_of_nonneg_right a k0.le, by rw [ee, hlon]; exact mul_le_mul_of_nonneg_right a' k0.le⟩
  have hy : node.extent.south ≤ c.y ∧ c.y ≤ node.extent.north := ⟨by rw [es, hlat]; exact mul_le_mul_of_nonneg_right y0 k0.le, by rw [en, hlat]; exact mul_le_mul_of_nonneg_right y1 k0.le⟩
  have found := x4_located set 0 c.x c.y (by rw [hset]) (by rw [hset]) (by rw [nodes]; exact n.alone.1) (by rw [nodes]; exact hx) (by rw [nodes]; exact hy)
  have sample : v_sample node c.x c.y = .ok (x4_field node (fun i j => x4_beS b (40 + (j * cols + i) * 4)) c.x c.y) := by
    unfold v_sample
    rw [n.one_band.2.1]
    exact x4_sample_field node 0 _ full c.x c.y hx hy
  have field : x4_field node (fun i j => x4_beS b (40 + (j * cols + i) * 4)) c.x c.y =
      x4_sheet (fun i j => x4_beS b (40 + ((max 0 (min j (rows - 1))) * cols + (if world = true then i % cols else max 0 (min i (cols - 1)))) * 4)) ((lon - W) / dx) ((lat - S) / dy) := by
    unfold x4_field x4_col x4_row
    rw [fw, nw, nh, ew, es, ix, iy, hlon, hlat]
    congr 1 <;> field_simp
  unfold Vertical.shift
  dsimp only
  rw [if_neg (not_not.mpr time), ent]
  simp only [except_bind_ok, show (#[set] : Array (GridSet ℝ)).isEmpty = false from rfl, Bool.false_eq_true, if_false, found, nodes, sample, field]
  simp only [num_add, num_mul]
  rfl

end ProjModel.X4Gtx
