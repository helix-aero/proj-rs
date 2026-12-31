import ProjProofs.LemmasC
import ProjProofs.Projections.GridLocate
import ProjModel.Gen.projections.gridshift.s06

/-! # GTX vertical grids: what an accepted file is turned into -/

namespace ProjModel.Gen.projections.gridshift.ReadJ4

open ProjModel.LotC ProjModel.Gen.projections.gridshift

/-- The big-endian double whose eight bytes start at `o`. -/
noncomputable def beD (b : Array Int) (o : Int) : ℝ := Num.ofBits (Rs.leInt (Rs.slice b o (o + 8)).reverse)

/-- The big-endian float whose four bytes start at `o`. -/
noncomputable def beS (b : Array Int) (o : Int) : ℝ := Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)).reverse)

/-- The big-endian signed 32 bit integer at `o`. -/
def beI (b : Array Int) (o : Int) : Int := Rs.wrapI 32 (Rs.leInt (Rs.slice b o (o + 4)).reverse)

private theorem be_f64_ok (b : Array Int) (o : Int) (v : ℝ) (h : be_f64 b o = .ok v) :
    o + 8 ≤ (b.size : Int) ∧ v = beD b o := by
  unfold be_f64 Rs.okOr at h
  by_cases c : o ≤ o + 8 ∧ o + 8 ≤ Int.ofNat b.size
  · rw [if_pos c] at h
    injection h with h
    exact ⟨c.2, h.symm⟩
  · rw [if_neg c] at h; cases h

private theorem be_f32_ok (b : Array Int) (o : Int) (v : ℝ) (h : be_f32 b o = .ok v) :
    o + 4 ≤ (b.size : Int) ∧ v = beS b o := by
  unfold be_f32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h
    injection h with h
    exact ⟨c.2, h.symm⟩
  · rw [if_neg c] at h; cases h

private theorem be_i32_ok (b : Array Int) (o : Int) (v : Int) (h : be_i32 (α := ℝ) b o = .ok v) :
    o + 4 ≤ (b.size : Int) ∧ v = beI b o := by
  unfold be_i32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h
    injection h with h
    exact ⟨c.2, h.symm⟩
  · rw [if_neg c] at h; cases h

private theorem wrap32_le (x : Int) : Rs.wrapI 32 x < 2 ^ 31 := by
  unfold Rs.wrapI
  simp only
  have h1 := Int.emod_lt_of_pos x (show (0 : Int) < 2 ^ 32 by norm_num)
  split <;> omega

private theorem slice_slice (b : Array Int) (lo hi i j : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j)
    (h : lo + j ≤ hi) : Rs.slice (Rs.slice b lo hi) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1
  · omega
  · omega

/-- A node without name, parent or metadata, put in an empty set, is its only node and its only root. -/
theorem insert_single {α : Type} [Num α] (node : Node α) (hp : node.parent_name = "") (hn : node.grid_name = "")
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
structure GtxHeader (b : Array Int) : Prop where
  cols : 2 ≤ beI b 36
  rows : 2 ≤ beI b 32
  lon : -360 ≤ beD b 8 ∧ beD b 8 ≤ 360
  lat : -90 ≤ beD b 0 ∧ beD b 0 ≤ 90
  steps : 0 < beD b 24 ∧ 0 < beD b 16
  length : 40 + beI b 36 * beI b 32 * 4 ≤ (b.size : Int)

/-- West edge in degrees: longitudes of 180 and more are brought back by one turn. -/
noncomputable def gtxWest (b : Array Int) : ℝ := if 180 ≤ beD b 8 then beD b 8 - 360 else beD b 8

/-- Sample `i`: the float at byte `40 + 4 i`, the official nodata value replaced by the model's NaN. -/
noncomputable def gtxSample (b : Array Int) (i : Int) : ℝ :=
  if |beS b (40 + i * 4) + 88.8888| < 1.0e-3 then Num.nan else beS b (40 + i * 4)

/-- The one node of an accepted GTX file. -/
structure GtxNode (b : Array Int) (node : Node ℝ) : Prop where
  width : node.width = beI b 36
  height : node.height = beI b 32
  west : node.extent.west = gtxWest b * (Real.pi / 180)
  south : node.extent.south = beD b 0 * (Real.pi / 180)
  east : node.extent.east = node.extent.west + beD b 24 * (Real.pi / 180) * ((beI b 36 : ℝ) - 1)
  north : node.extent.north = node.extent.south + beD b 16 * (Real.pi / 180) * ((beI b 32 : ℝ) - 1)
  res : node.extent.res_x = beD b 24 * (Real.pi / 180) ∧ node.extent.res_y = beD b 16 * (Real.pi / 180)
  inv : node.extent.inv_x * node.extent.res_x = 1 ∧ node.extent.inv_y * node.extent.res_y = 1
  south_up : node.bottom_up = true
  one_band : node.spp = 1 ∧ node.vertical = some 0 ∧ node.horizontal = none ∧ node.scale = #[] ∧ node.offset = #[]
  samples : ∃ v : Array ℝ, node.samples = .Flat v ∧ (v.size : Int) = beI b 36 * beI b 32 ∧
    ∀ i : ℕ, (i : Int) < beI b 36 * beI b 32 → v[i]? = some (gtxSample b i)

/-- **An accepted GTX file**: the header is in range, the file holds `40 + 4 * columns * rows` bytes at least, and the
set is one south-up node whose extent and samples are the big-endian values of the file at those offsets. -/
theorem from_gtx_reads (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_gtx b = .ok set) :
    GtxHeader b ∧ ∃ node : Node ℝ, set = { nodes := #[node], roots := #[0], first_root := some 0, null := false } ∧
      GtxNode b node := by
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
  obtain ⟨-, rfl⟩ := be_f64_ok _ _ _ hy
  obtain ⟨-, rfl⟩ := be_f64_ok _ _ _ hx
  obtain ⟨-, rfl⟩ := be_f64_ok _ _ _ hdy
  obtain ⟨-, rfl⟩ := be_f64_ok _ _ _ hdx
  obtain ⟨-, rfl⟩ := be_i32_ok _ _ _ hr
  obtain ⟨-, rfl⟩ := be_i32_ok _ _ _ hc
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
  have hxs' : 0 < beD b 24 := by rw [zero_lit] at hxs; exact hxs
  have hys' : 0 < beD b 16 := by rw [zero_lit] at hys; exact hys
  split at h <;> rename_i c
  all_goals
    have hwu : beI b 36 < 2 ^ 31 := wrap32_le _
    have hhu : beI b 32 < 2 ^ 31 := wrap32_le _
    obtain ⟨wu, hwu', h⟩ := bind_eq_ok h
    rw [if_pos ⟨le_of_lt hcp, by omega⟩] at hwu'
    obtain rfl : beI b 36 = wu := by injection hwu'
    obtain ⟨hu, hhu', h⟩ := bind_eq_ok h
    rw [if_pos ⟨le_of_lt hrp, by omega⟩] at hhu'
    obtain rfl : beI b 32 = hu := by injection hhu'
    have hmul : 0 ≤ beI b 36 * beI b 32 := mul_nonneg (le_of_lt hcp) (le_of_lt hrp)
    have hmul' : beI b 36 * beI b 32 ≤ 2 ^ 31 * 2 ^ 31 :=
      mul_le_mul (le_of_lt hwu) (le_of_lt hhu) (le_of_lt hrp) (by norm_num)
    obtain ⟨count, hcount, h⟩ := bind_eq_ok h
    have ec : count = beI b 36 * beI b 32 := by
      unfold Rs.checkedI Rs.okOr at hcount
      rw [if_pos ⟨hmul, by omega⟩] at hcount
      injection hcount with e; exact e.symm
    obtain ⟨fin, hfin, h⟩ := bind_eq_ok h
    obtain rfl : fin = 40 + count * 4 := by
      have small : beI b 36 * beI b 32 ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) :=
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
    have hsm : (samples.size : Int) = count ∧ ∀ i : ℕ, (i : Int) < count → samples[i]? = some (gtxSample b i) := by
      refine range_inv_e 0 count hcount0 _ samples _
        (fun k (v : Array ℝ) => (v.size : Int) = k ∧ ∀ i : ℕ, (i : Int) < k → v[i]? = some (gtxSample b i))
        _ ⟨by simp, fun i hi => by omega⟩ (fun _ x => x) ?_ hs
      intro k v t hk0 hk1 ⟨hsize, hall⟩ hf
      obtain ⟨value, hv, hf⟩ := bind_eq_ok hf
      obtain ⟨hbound, rfl⟩ := be_f32_ok _ _ _ hv
      have es : beS (Rs.slice b 40 (40 + count * 4)) (k * 4) = beS b (40 + k * 4) := by
        unfold beS
        rw [slice_slice b 40 (40 + count * 4) (k * 4) (k * 4 + 4) (by omega) (by omega) (by omega) (by omega),
          show (40 : Int) + (k * 4 + 4) = 40 + k * 4 + 4 by omega]
      have key : ∀ w : ℝ, w = gtxSample b k →
          ((v.push w).size : Int) = k + 1 ∧ ∀ i : ℕ, (i : Int) < k + 1 → (v.push w)[i]? = some (gtxSample b i) := by
        intro w hw
        refine ⟨by simp [hsize], fun i hi => ?_⟩
        rw [Array.getElem?_push]
        split
        · rename_i e
          rw [hw, show (i : Int) = k by omega]
        · exact hall i (by omega)
      split at hf <;> rename_i c <;> injection hf with hf <;> subst hf <;> refine key _ ?_ <;>
        unfold gtxSample <;> rw [← es]
      · rw [if_pos (by simpa only [num_lt, num_abs, num_add] using c)]
      · rw [if_neg (by simpa only [num_lt, num_abs, num_add] using c)]
    obtain ⟨extent, he, h⟩ := bind_eq_ok h
    rw [insert_single _ rfl rfl rfl rfl] at h
    rw [if_neg (by simp)] at h
    injection h with h
    have hme : ∀ (r : Except Unit (Extent ℝ)) (x : Extent ℝ),
        Except.mapError (fun _ => Fail.Invalid) r = .ok x → r = .ok x := by
      intro r x hx
      cases r with
      | error e => cases hx
      | ok a => injection hx with hx; rw [hx]
    have spec := Extent.try_new_spec _ _ _ _ _ _ _ _ (hme _ _ he)
    obtain ⟨⟨hwe, hsn, -, -⟩, -, w0, s0, e0, n0, rx0, ry0, ix, iy, -⟩ := spec
    have hg : gtxWest b * (Real.pi / 180) = extent.west := by
      rw [w0]
      unfold gtxWest
      first
        | rw [if_pos (show (180 : ℝ) ≤ beD b 8 by rw [← l180]; exact c)]
        | rw [if_neg (show ¬(180 : ℝ) ≤ beD b 8 by rw [← l180]; exact c)]
      norm_num [num_pi, num_mul, num_sub, num_div]
    have w1 : extent.west = gtxWest b * (Real.pi / 180) := hg.symm
    have s1 : extent.south = beD b 0 * (Real.pi / 180) := by rw [s0]; norm_num [num_pi, num_mul, num_div]
    have rx : extent.res_x = beD b 24 * (Real.pi / 180) := by rw [rx0]; norm_num [num_pi, num_mul, num_div]
    have ry : extent.res_y = beD b 16 * (Real.pi / 180) := by rw [ry0]; norm_num [num_pi, num_mul, num_div]
    have e1 : extent.east = extent.west + beD b 24 * (Real.pi / 180) * ((beI b 36 : ℝ) - 1) := by
      rw [e0, w0]; norm_num [num_pi, num_mul, num_add, num_sub, num_div, show ∀ n : ℤ, (Num.ofInt n : ℝ) = n from fun _ => rfl]
    have n1 : extent.north = extent.south + beD b 16 * (Real.pi / 180) * ((beI b 32 : ℝ) - 1) := by
      rw [n0, s0]; norm_num [num_pi, num_mul, num_add, num_sub, num_div, show ∀ n : ℤ, (Num.ofInt n : ℝ) = n from fun _ => rfl]
    have hwe' : extent.west < extent.east := by rw [w0, e0]; exact hwe
    have hsn' : extent.south < extent.north := by rw [s0, n0]; exact hsn
    have two : ∀ (n : Int) (s : ℝ), 0 < n → 0 < s * ((n : ℝ) - 1) → 2 ≤ n := by
      intro n s hn hp
      by_contra hc
      have : n = 1 := by omega
      subst this
      simp at hp
    have c2 : 2 ≤ beI b 36 := two _ _ hcp (show 0 < beD b 24 * (Real.pi / 180) * ((beI b 36 : ℝ) - 1) by linarith [e1, hwe'])
    have r2 : 2 ≤ beI b 32 := two _ _ hrp (show 0 < beD b 16 * (Real.pi / 180) * ((beI b 32 : ℝ) - 1) by linarith [n1, hsn'])
    refine ⟨⟨c2, r2, hlon, hlat, ⟨hxs', hys'⟩, by rw [← ec]; exact hlen⟩, _, h.symm, ?_⟩
    refine ⟨rfl, rfl, w1, s1, e1, n1, ⟨rx, ry⟩, ⟨?_, ?_⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      samples, rfl, by rw [← ec]; exact hsm.1, by rw [← ec]; exact hsm.2⟩
    · show extent.inv_x * extent.res_x = 1
      exact (congrArg (extent.inv_x * ·) rx0).trans ix
    · show extent.inv_y * extent.res_y = 1
      exact (congrArg (extent.inv_y * ·) ry0).trans iy

/-- A GTX file shorter than what its header announces is refused, whatever the rest says. -/
theorem from_gtx_truncated (b : Array Int) (h : (b.size : Int) < 40 + beI b 36 * beI b 32 * 4) (set : GridSet ℝ) :
    GridSet.from_gtx b ≠ .ok set := by
  intro ok
  have := (from_gtx_reads b set ok).1.length
  omega

/-- **A GTX pixel read back**: after an accepted file is loaded, the value of pixel `(x, y)`, `y` counted from the
south, is the big-endian float at byte `40 + 4 (y * columns + x)` of the file, or the NaN of the model for nodata. -/
theorem gtx_value (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_gtx b = .ok set) (x y : Int)
    (hx : 0 ≤ x) (hxw : x < beI b 36) (hy : 0 ≤ y) (hyh : y < beI b 32) :
    ∃ node : Node ℝ, set.nodes = #[node] ∧ node.value 0 x y = some (gtxSample b (y * beI b 36 + x)) := by
  obtain ⟨-, node, rfl, n⟩ := from_gtx_reads b set h
  refine ⟨node, rfl, ?_⟩
  obtain ⟨v, hv, hsize, hall⟩ := n.samples
  have wu : beI b 36 < 2 ^ 31 := wrap32_le _
  have hu : beI b 32 < 2 ^ 31 := wrap32_le _
  have k0 : 0 ≤ y * beI b 36 + x := by
    have := mul_nonneg hy (show 0 ≤ beI b 36 by omega); omega
  have k1 : y * beI b 36 + x < beI b 36 * beI b 32 := by
    have := mul_le_mul_of_nonneg_right (show y + 1 ≤ beI b 32 by omega) (show 0 ≤ beI b 36 by omega)
    rw [add_mul, one_mul, mul_comm (beI b 32)] at this
    omega
  have get := hall (y * beI b 36 + x).toNat (by omega)
  rw [Int.toNat_of_nonneg k0] at get
  have g : tiles.Samples.get node.samples x y 0 (beI b 36) 1 = some (gtxSample b (y * beI b 36 + x)) := by
    rw [hv]
    unfold tiles.Samples.get
    simp only [Rs.getO, mul_one, add_zero]
    exact get
  have sp : node.spp = 1 := n.one_band.1
  have sc : node.scale = #[] := n.one_band.2.2.2.1
  unfold Node.value
  rw [n.width, n.height, sp, if_neg (by omega), if_pos n.south_up]
  simp only [if_pos (show 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 by omega), if_pos (show 0 ≤ y ∧ y ≤ 2 ^ 64 - 1 by omega),
    if_pos (show 0 ≤ beI b 36 ∧ beI b 36 ≤ 2 ^ 64 - 1 by omega), Except.toOption, g, bind, Option.bind, pure, sc,
    Rs.getO]
  split <;> simp

end ProjModel.Gen.projections.gridshift.ReadJ4
